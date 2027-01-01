import Submission.Compressor.Dual.ScaleIsqrtCore

/-!
# Verified Relocatable Diagonal Scale Preparation (`Compressor.Dual.ScaleIsqrt`)

Proves the loop body (`dualScale_select_step`, `dualScale_divIsqrt_step`,
`dualScale_mulStore_step`) and master relocatable specification `dualScalePrep_spec`
for `dualScalePrepCode` (366 instrs), bridging directly to `Compressor.Primal.CompRound`
for BOTH Mode A (`modeB = 0`, `N_i = D_cap[i], M_i = D_max`) and Mode B (`modeB = 1`,
`N_i = D_min, M_i = D_cap[k - 1 - i]`) with exact unconditional relative diagonal error!
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem sci_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem sci_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem sci_slli4_eq_mul16 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< (4#6).toNat = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

private theorem sci_sub_bv {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem sci_addi_neg1_bv {a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (a - 1) := by
  have hneg : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hneg]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem hret_of_hbase {base k : Nat} (hb : 0x1000 + 4 * (base + 366) < 2 ^ 64)
    (hk : k ≤ 366) : 0x1000 + 4 * (base + k) < 2 ^ 64 := by omega

private theorem scr_lt_pow64 {regions : MemoryRegions} {image : Image} {c : ScaleCfg} {m : ScaleMem}
    (hm : m.Ok regions image c) : m.scratch_ptr + 8 * c.scratchWords ≤ 2 ^ 64 :=
  hm.hscr.lt_pow64

/-- Exact cycle budget for one iteration of `dualScalePrepCode`. -/
def scaleIterCyc (c : ScaleCfg) : Nat :=
  (11) +
  (120 + 6 * (2 * c.w_sqrt) + 8 * c.L_D +
    (14 + 6 * c.L_n + 6 * c.L_D + 64 * c.L_n * (51 + 36 * c.L_D)) +
    8 * (2 * c.w_sqrt + 1) +
    (6 + 12 * c.L_sq + 64 * c.L_sq * (31 + 70 * c.L_sq))) +
  (60 + 6 * c.L_mul + 8 * c.L_sq +
    (6 + 12 * c.L_mul + c.L_mul * (13 + 21 * c.L_mul)) +
    6 * (c.L_res - c.w_sqrt) + 8 * (c.L_Z + c.w_sqrt))

/-- Total cycle budget for `dualScalePrepCode`. -/
def scaleTotalCyc (c : ScaleCfg) : Nat :=
  (62 + 6 * c.L_mul + 8 * c.L_Z) + c.k * scaleIterCyc c + 15

/-- Exact unsigned integer output value computed for index `i < c.k`. -/
def scaleEntryVal (c : ScaleCfg) (m : ScaleMem) (s0 : State) (i : Nat) : Nat :=
  let N := if c.modeB = 0 then getU s0 (m.dEntry c i) c.L_D else getU s0 m.d_ref_ptr c.L_D
  let M := if c.modeB = 0 then getU s0 m.d_ref_ptr c.L_D else getU s0 (m.dEntry c (c.k - 1 - i)) c.L_D
  let a := Nat.sqrt ((2 ^ (128 * c.w_sqrt) * N) / M)
  getU s0 m.H_ptr c.L_Z * a * 2 ^ (64 * (c.L_res - c.w_sqrt))

-- =====================================================================
-- Section 1: Stage 1 — Mode A / Mode B Pointer Selection (`56..71 -> 72`)
-- =====================================================================

private theorem dualScale_select_step {regions : MemoryRegions} {image : Image}
    {base i : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 56))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i) :
    let numSrc := if c.modeB = 0 then m.dEntry c i else m.d_ref_ptr
    let denSrc := if c.modeB = 0 then m.d_ref_ptr else m.dEntry c (c.k - 1 - i)
    ∃ st' : State, GuardedRunsLe regions image st st' 11 11 ∧
      st'.pc = pcAt (base + 72) ∧ st'.mem = st.mem ∧ ScaleInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧
      st'.getReg .x25 = BitVec.ofNat 64 numSrc ∧
      st'.getReg .x26 = BitVec.ofNat 64 denSrc := by
  dsimp only
  have hsl := ctx.sl_sel
  have hk_b := ctx.hc.hk_bound; have hLD_b := ctx.hc.hLD_b
  have hkLD : c.k * c.L_D < 2 ^ 30 := by
    have : c.k * c.L_D < 2 ^ 15 * 2 ^ 12 := Nat.mul_lt_mul_of_le_of_lt hk_b hLD_b (by positivity)
    omega
  have hlt_ik : (st.getReg .x24).toNat < (st.getReg .x18).toNat := by
    rw [hx24, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  have hpc0 : st.pc = pcAt (base + 56 + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hlt_ik
  have had40 : t1.getReg .x8 + signExtend12 (BitVec.ofNat 12 40) = BitVec.ofNat 64 (m.desc_ptr + 8 * 5) := by
    rw [hr1 .x8, inv.hs0, show signExtend12 (BitVec.ofNat 12 40) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨t2, r2, hp2, hm2, hx5_2, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hm.hdesc (by decide) had40 (by decide)
  have hx5_m : t2.getReg .x5 = BitVec.ofNat 64 c.modeB :=
    hx5_2.trans ((by unfold rdW MachineState.getMem; rw [hm1] : rdW t1 _ = rdW st _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.1))
  have hm2_st : t2.mem = st.mem := hm2.trans hm1
  have hkeep2 : ∀ r, r ≠ .x5 → t2.getReg r = st.getReg r := fun r h5 => (hr2 r h5).trans (hr1 r)
  rcases ctx.hc.hmode with hm0 | hm1'
  · simp only [hm0, ↓reduceIte]
    have hx5_0 : t2.getReg .x5 = t2.getReg .x0 := by rw [hx5_m, hm0, getReg_x0]
    obtain ⟨t3, r3, hp3, hm3, hr3⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hx5_0
    obtain ⟨t4, r4, hp4, hm4, hx6_4, hr4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
    obtain ⟨t5, r5, hp5, hm5, hx6_5, hr5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
    have had48 : t5.getReg .x8 + signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 (m.desc_ptr + 8 * 6) := by
      rw [hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8, hkeep2 .x8 (by decide), inv.hs0,
          show signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 48 by decide, bv64_add]
    obtain ⟨t6, r6, hp6, hm6, hx7_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 ctx.hm.hdesc (by decide) had48 (by decide)
    obtain ⟨t7, r7, hp7, hm7, hx25_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (by decide)
    have had56 : t7.getReg .x8 + signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 (m.desc_ptr + 8 * 7) := by
      rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8, hkeep2 .x8 (by decide), inv.hs0,
          show signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 56 by decide, bv64_add]
    obtain ⟨t8, r8, hp8, hm8, hx26_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 ctx.hm.hdesc (by decide) had56 (by decide)
    obtain ⟨t9, r9, hp9, hm9, hr9⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (sci_pcAt_jl base (by omega) (by decide) (by decide))
    have hm9_st : t9.mem = st.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2_st))))))
    have hkeep9 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x25 → r ≠ .x26 → t9.getReg r = st.getReg r := fun r h5 h6 h7 h25 h26 =>
      (hr9 r).trans ((hr8 r h26).trans ((hr7 r h25).trans ((hr6 r h7).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r).trans (hkeep2 r h5)))))))
    have hiLD : i * c.L_D < 2 ^ 30 := by have := Nat.mul_le_mul_right c.L_D hi.le; omega
    have hx25_9 : t9.getReg .x25 = BitVec.ofNat 64 (m.dEntry c i) := by
      rw [hr9 .x25, hr8 .x25 (by decide), hx25_7, hx7_6, hr6 .x6 (by decide), hx6_5, hx6_4,
          hr3 .x24, hkeep2 .x24 (by decide), hx24, hr3 .x19, hkeep2 .x19 (by decide), inv.hs3,
          ← BitVec.ofNat_mul, slli3_eq_mul8' (by omega)]
      have hD : rdW t5 (m.desc_ptr + 8 * 6) = BitVec.ofNat 64 m.D_ptr :=
        (by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1] : rdW t5 _ = rdW st _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1)
      rw [hD, bv64_add]; rfl
    have hx26_9 : t9.getReg .x26 = BitVec.ofNat 64 m.d_ref_ptr := by
      rw [hr9 .x26, hx26_8]
      exact (by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t7 _ = rdW st _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1)
    have hrun := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
    refine ⟨t9, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hp9, hm9_st,
      inv.preserve (scr_lt_pow64 ctx.hm) (MemExcept.of_mem_eq hm9_st _) (fun _ h => False.elim h) (fun _ _ h => h) (fun _ _ h => h)
        (fun r hr => hkeep9 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
      (hkeep9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24, hx25_9, hx26_9⟩
  · simp only [hm1', show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hx5_1 : t2.getReg .x5 ≠ t2.getReg .x0 := by rw [hx5_m, hm1', getReg_x0]; decide
    obtain ⟨t3, r3, hp3, hm3, hr3⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hx5_1 (sci_pcAt_br base (by omega) (by decide) (by decide))
    have hp3' : t3.pc = pcAt (base + 56 + 9) := by rw [hp3]
    obtain ⟨t4, r4, hp4, hm4, hx6_4, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp3') hp3' (by decide)
    obtain ⟨t5, r5, hp5, hm5, hx6_5, hr5⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp4) hp4 (by decide)
    obtain ⟨t6, r6, hp6, hm6, hx6_6, hr6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp5) hp5 (by decide)
    obtain ⟨t7, r7, hp7, hm7, hx6_7, hr7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp6) hp6 (by decide)
    have had48 : t7.getReg .x8 + signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 (m.desc_ptr + 8 * 6) := by
      rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8, hkeep2 .x8 (by decide), inv.hs0,
          show signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 48 by decide, bv64_add]
    obtain ⟨t8, r8, hp8, hm8, hx7_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp7) hp7 ctx.hm.hdesc (by decide) had48 (by decide)
    obtain ⟨t9, r9, hp9, hm9, hx26_9, hr9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp8) hp8 (by decide)
    have had56 : t9.getReg .x8 + signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 (m.desc_ptr + 8 * 7) := by
      rw [hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8, hkeep2 .x8 (by decide), inv.hs0,
          show signExtend12 (BitVec.ofNat 12 56) = BitVec.ofNat 64 56 by decide, bv64_add]
    obtain ⟨t10, r10, hp10, hm10, hx25_10, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp9) hp9 ctx.hm.hdesc (by decide) had56 (by decide)
    have hm10_st : t10.mem = st.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2_st)))))))
    have hkeep10 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x25 → r ≠ .x26 → t10.getReg r = st.getReg r := fun r h5 h6 h7 h25 h26 =>
      (hr10 r h25).trans ((hr9 r h26).trans ((hr8 r h7).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r).trans (hkeep2 r h5))))))))
    have hriLD : (c.k - 1 - i) * c.L_D < 2 ^ 30 := by have := Nat.mul_le_mul_right c.L_D (show c.k - 1 - i ≤ c.k by omega); omega
    have hx26_10 : t10.getReg .x26 = BitVec.ofNat 64 (m.dEntry c (c.k - 1 - i)) := by
      rw [hr10 .x26 (by decide), hx26_9, hx7_8, hr8 .x6 (by decide), hx6_7, hx6_6, hx6_5, hx6_4,
          hr3 .x18, hkeep2 .x18 (by decide), inv.hs2, hr4 .x24 (by decide), hr3 .x24, hkeep2 .x24 (by decide), hx24,
          hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19, hkeep2 .x19 (by decide), inv.hs3,
          sci_addi_neg1_bv (by omega) (by omega), sci_sub_bv (by omega) (by omega),
          ← BitVec.ofNat_mul, slli3_eq_mul8' (by omega)]
      have hD : rdW t7 (m.desc_ptr + 8 * 6) = BitVec.ofNat 64 m.D_ptr :=
        (by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t7 _ = rdW st _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1)
      rw [hD, bv64_add]; rfl
    have hx25_10' : t10.getReg .x25 = BitVec.ofNat 64 m.d_ref_ptr := by
      rw [hx25_10]
      exact (by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1] : rdW t9 _ = rdW st _).trans ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1)
    have hrun := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
    refine ⟨t10, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), by rw [hp10], hm10_st,
      inv.preserve (scr_lt_pow64 ctx.hm) (MemExcept.of_mem_eq hm10_st _) (fun _ h => False.elim h) (fun _ _ h => h) (fun _ _ h => h)
        (fun r hr => hkeep10 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
      (hkeep10 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24, hx25_10', hx26_10⟩

-- =====================================================================
-- Section 2: Stage 2 — Shift + Division + Integer Square Root (`72..102 -> 103`)
-- =====================================================================

private theorem dualScale_div_part {regions : MemoryRegions} {image : Image}
    {base numSrc denSrc : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hnumBuf : BufOk regions image numSrc c.L_D false) (hdenBuf : BufOk regions image denSrc c.L_D false)
    (hnumDisj : m.scratch_ptr + 8 * c.scratchWords ≤ numSrc ∨ numSrc + 8 * c.L_D ≤ m.scratch_ptr)
    (hdenDisj : m.scratch_ptr + 8 * c.scratchWords ≤ denSrc ∨ denSrc + 8 * c.L_D ≤ m.scratch_ptr)
    (hnumEq : ∀ j < c.L_D, rdW st (numSrc + 8 * j) = rdW s0 (numSrc + 8 * j))
    (hdenEq : ∀ j < c.L_D, rdW st (denSrc + 8 * j) = rdW s0 (denSrc + 8 * j))
    (hMpos : 0 < getU s0 denSrc c.L_D) (hpc : st.pc = pcAt (base + 72))
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 numSrc) (hx26 : st.getReg .x26 = BitVec.ofNat 64 denSrc) :
    let ModDI : Nat → Prop := fun a => InRange a (m.numPtr c) (m.hextPtr c)
    ∃ c8 : State,
      GuardedRunsLe regions image st c8
        (40 + 6 * (2 * c.w_sqrt) + 8 * c.L_D + (14 + 6 * c.L_n + 6 * c.L_D + 64 * c.L_n * (51 + 36 * c.L_D)))
        (40 + 6 * (2 * c.w_sqrt) + 8 * c.L_D + (14 + 6 * c.L_n + 6 * c.L_D + 64 * c.L_n * (51 + 36 * c.L_D))) ∧
      c8.pc = pcAt (base + 88) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → c8.getReg r = st.getReg r) ∧
      MemExcept st c8 ModDI ∧
      getU c8 (m.quotPtr c) c.L_n = (2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D) / getU s0 denSrc c.L_D := by
  dsimp only
  let ModDI : Nat → Prop := fun a => InRange a (m.numPtr c) (m.hextPtr c)
  have hsl := ctx.sl_divisqrt
  have hLD_p := ctx.hc.hLD_pos; have hLD_b := ctx.hc.hLD_b; have hLr_b := ctx.hc.hLr_b; have hw_p := ctx.hc.hw_pos; have hw_le := ctx.hc.hw_le
  have hscr_hdr : BufOk regions image m.scratch_ptr 21 false := bufTake ctx.hm.hscr.toRead (by unfold ScaleCfg.scratchWords; omega)
  have hnum_buf : BufOk regions image (m.numPtr c) c.L_n true := ctx.hm.hscr.sub (off := c.offNum) (by unfold ScaleCfg.offNum ScaleCfg.scratchWords; omega)
  have hquot_buf : BufOk regions image (m.quotPtr c) c.L_n true := ctx.hm.hscr.sub (off := c.offQuot) (by unfold ScaleCfg.offQuot ScaleCfg.scratchWords; omega)
  have hrem_buf : BufOk regions image (m.remPtr c) (c.L_D + 1) true := ctx.hm.hscr.sub (off := c.offRem) (by unfold ScaleCfg.offRem ScaleCfg.scratchWords; omega)
  have hpt : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  have hpc0 : st.pc = pcAt (base + 72 + 0) := hpc
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hscr_hdr (by decide) (hpt st 13 inv.hs1 (by decide) (by decide)) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_a3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hpa2) hpa2 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨a4, ra4, hpa4, hnt_a4, hma4, hzero_a4⟩ :=
    biZero_spec (ret := base + 75) ctx.sl_zero (bufTake (M := 2 * c.w_sqrt) hnum_buf (by unfold ScaleCfg.L_n; omega)) (by omega) (hret_of_hbase ctx.hbase (by decide)) hpa3
      (by rw [hx1_a3]) ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans inv.hptrs.1)))
      (by rw [hra3 .x11 (by decide), hx11_a2, hra1 .x22 (by decide), inv.hs6, slli1_eq_mul2' (by omega)])
  have hme_a4 : MemExcept st a4 ModDI :=
    (MemExcept.of_mem_eq (hma3.trans (hma2.trans hma1)) _).trans
      (MemExcept.of_memOnlyIn hma4 fun _ h1 h2 => ⟨h1, by unfold ScaleMem.numPtr ScaleMem.hextPtr ScaleCfg.offNum ScaleCfg.offHext ScaleCfg.L_n at *; omega⟩)
  have hcs_a4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a4.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_a4 r hne.1).trans ((hra3 r h1).trans ((hra2 r hne.2.2).trans (hra1 r hne.2.1)))
  have hpa4' : a4.pc = pcAt (base + 72 + 3) := by rw [hpa4]
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpa4') hpa4' hscr_hdr (by decide) (hpt a4 13 ((hcs_a4 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx6_b2, hrb2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx10_b3, hrb3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_b4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpb5) hpb5 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hnum_hi : BufOk regions image (m.numPtr c + 8 * (2 * c.w_sqrt)) c.L_D true := hnum_buf.sub (off := 2 * c.w_sqrt) (by unfold ScaleCfg.L_n; omega)
  have hdisj_nh : (m.numPtr c + 8 * (2 * c.w_sqrt)) + 8 * c.L_D ≤ numSrc ∨ numSrc + 8 * c.L_D ≤ m.numPtr c + 8 * (2 * c.w_sqrt) := by
    have hLn_eq : c.L_n = c.L_D + 2 * c.w_sqrt := rfl
    rcases hnumDisj with h | h <;> [left; right] <;> unfold ScaleMem.numPtr ScaleCfg.offNum ScaleCfg.scratchWords at * <;> omega
  have hhdr_a4 : ∀ idx < 21, rdW a4 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hme_a4.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega)
  have hx10_b6 : b6.getReg .x10 = BitVec.ofNat 64 (m.numPtr c + 8 * (2 * c.w_sqrt)) := by
    rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hx10_b3, hrb2 .x5 (by decide),
        hx5_b1, hhdr_a4 13 (by decide), inv.hptrs.1, hx6_b2, hrb1 .x22 (by decide), hcs_a4 .x22 (by decide) (by decide),
        inv.hs6, sci_slli4_eq_mul16 (by omega), bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  obtain ⟨b7, rb7, hpb7, hnt_b7, hmb7, hcpy_b7⟩ :=
    biCopy_spec (ret := base + 81) ctx.sl_copy hnum_hi hnumBuf (Or.inr hdisj_nh) (by omega) (hret_of_hbase ctx.hbase (by decide)) hpb6
      (by rw [hx1_b6]) hx10_b6
      ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans (hx11_b4.trans ((hrb3 .x25 (by decide)).trans ((hrb2 .x25 (by decide)).trans ((hrb1 .x25 (by decide)).trans ((hcs_a4 .x25 (by decide) (by decide)).trans hx25)))))))
      ((hrb6 .x12 (by decide)).trans (hx12_b5.trans ((hrb4 .x19 (by decide)).trans ((hrb3 .x19 (by decide)).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hcs_a4 .x19 (by decide) (by decide)).trans inv.hs3)))))))
  have hmb6_a4 : b6.mem = a4.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
  have hme_b7 : MemExcept st b7 ModDI :=
    (hme_a4.trans (MemExcept.of_mem_eq hmb6_a4 _)).trans
      (MemExcept.of_memOnlyIn hmb7 fun _ h1 h2 => ⟨by omega, by unfold ScaleMem.numPtr ScaleMem.hextPtr ScaleCfg.offNum ScaleCfg.offHext ScaleCfg.L_n at *; omega⟩)
  have hcs_b7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b7.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_b7 r hne.1).trans ((hrb6 r h1).trans ((hrb5 r hne.2.2.2.2.2).trans ((hrb4 r hne.2.2.2.2.1).trans
      ((hrb3 r hne.2.2.2.1).trans ((hrb2 r hne.2.2.1).trans ((hrb1 r hne.2.1).trans (hcs_a4 r hr h1)))))))
  have hnum_val : getU b7 (m.numPtr c) c.L_n = 2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D := by
    rw [getU_split_at b7 (m.numPtr c) c.L_n (2 * c.w_sqrt) (by unfold ScaleCfg.L_n; omega)]
    have hlo0 : getU b7 (m.numPtr c) (2 * c.w_sqrt) = 0 :=
      (hmb7.getU_eq (by have := hnum_buf.lt_pow64; unfold ScaleCfg.L_n at *; omega) (Or.inl le_rfl)).trans
        ((getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6_a4]).trans hzero_a4)
    have hhi : getU b7 (m.numPtr c + 8 * (2 * c.w_sqrt)) (c.L_n - 2 * c.w_sqrt) = getU s0 numSrc c.L_D := by
      rw [show c.L_n - 2 * c.w_sqrt = c.L_D by unfold ScaleCfg.L_n; omega]
      refine getU_congr_ptr fun j hj => (hcpy_b7 j hj).trans ?_
      exact (by unfold rdW MachineState.getMem; rw [hmb6_a4] : rdW b6 _ = rdW a4 _).trans
        ((hme_a4.rdW_eq (by have := hnumBuf.lt_pow64; omega) (by
          rintro ⟨h1, h2⟩; rcases hnumDisj with h | h <;> unfold ScaleMem.numPtr ScaleMem.hextPtr ScaleCfg.offNum ScaleCfg.offHext ScaleCfg.scratchWords at * <;> omega)).trans (hnumEq j hj))
    rw [hlo0, hhi, Nat.zero_add, show 64 * (2 * c.w_sqrt) = 128 * c.w_sqrt by omega, Nat.mul_comm]
  have hpb7' : b7.pc = pcAt (base + 72 + 9) := by rw [hpb7]
  have hhdr_b7 : ∀ idx < 21, rdW b7 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hme_b7.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega)
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpb7') hpb7' hscr_hdr (by decide) (hpt b7 14 ((hcs_b7 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpc1) hpc1 hscr_hdr (by decide) (hpt c1 15 ((hrc1 .x9 (by decide)).trans ((hcs_b7 .x9 (by decide) (by decide)).trans inv.hs1)) (by decide) (by decide)) (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpc2) hpc2 hscr_hdr (by decide) (hpt c2 13 ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_b7 .x9 (by decide) (by decide)).trans inv.hs1))) (by decide) (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx13_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx14_c5, hrc5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx15_c6, hrc6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx1_c7, hrc7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpc6) hpc6 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc7_b7 : c7.mem = b7.mem := hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))
  have hcs_c7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c7.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrc7 r h1).trans ((hrc6 r hne.2.2.2.2.2).trans ((hrc5 r hne.2.2.2.2.1).trans ((hrc4 r hne.2.2.2.1).trans
      ((hrc3 r hne.2.2.1).trans ((hrc2 r hne.2.1).trans ((hrc1 r hne.1).trans (hcs_b7 r hr h1)))))))
  have hnum_c7 : getU c7 (m.numPtr c) c.L_n = 2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc7_b7]).trans hnum_val
  have hden_c7 : getU c7 denSrc c.L_D = getU s0 denSrc c.L_D := getU_congr fun j hj =>
    (by unfold rdW MachineState.getMem; rw [hmc7_b7] : rdW c7 _ = rdW b7 _).trans
      ((hme_b7.rdW_eq (by have := hdenBuf.lt_pow64; omega) (by
        rintro ⟨h1, h2⟩; rcases hdenDisj with h | h <;> unfold ScaleMem.numPtr ScaleMem.hextPtr ScaleCfg.offNum ScaleCfg.offHext ScaleCfg.scratchWords at * <;> omega)).trans (hdenEq j hj))
  obtain ⟨c8, rc8, hpc8, hcs_c8', hmc8, hquot_c8, _, _⟩ :=
    biDivRemU_spec (ret := base + 88) ctx.sl_div hquot_buf hrem_buf hnum_buf.toRead hdenBuf
      (Or.inl (by unfold ScaleMem.quotPtr ScaleMem.remPtr ScaleCfg.offQuot ScaleCfg.offRem; omega))
      (Or.inr (by unfold ScaleMem.numPtr ScaleMem.quotPtr ScaleCfg.offNum ScaleCfg.offQuot; omega))
      (by rcases hdenDisj with h | h <;> [left; right] <;> unfold ScaleMem.quotPtr ScaleCfg.offQuot ScaleCfg.scratchWords at * <;> omega)
      (Or.inr (by unfold ScaleMem.numPtr ScaleMem.remPtr ScaleCfg.offNum ScaleCfg.offRem; omega))
      (by rcases hdenDisj with h | h <;> [left; right] <;> unfold ScaleMem.remPtr ScaleCfg.offRem ScaleCfg.scratchWords at * <;> omega)
      (by unfold ScaleCfg.L_n; omega) (by unfold ScaleCfg.L_n; omega) hLD_p (by omega)
      (by rw [hden_c7]; exact hMpos) (hret_of_hbase ctx.hbase (by decide)) hpc7 (by rw [hx1_c7])
      ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans ((hhdr_b7 14 (by decide)).trans inv.hptrs.2.1))))))))
      ((hrc7 .x11 (by decide)).trans ((hrc6 .x11 (by decide)).trans ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans (hx11_c2.trans ((by unfold rdW MachineState.getMem; rw [hmc1] : rdW c1 _ = rdW b7 _).trans ((hhdr_b7 15 (by decide)).trans inv.hptrs.2.2.1))))))))
      ((hrc7 .x12 (by decide)).trans ((hrc6 .x12 (by decide)).trans ((hrc5 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans (hx12_c3.trans ((by unfold rdW MachineState.getMem; rw [hmc2, hmc1] : rdW c2 _ = rdW b7 _).trans ((hhdr_b7 13 (by decide)).trans inv.hptrs.1)))))))
      ((hrc7 .x13 (by decide)).trans ((hrc6 .x13 (by decide)).trans ((hrc5 .x13 (by decide)).trans (hx13_c4.trans ((hrc3 .x26 (by decide)).trans ((hrc2 .x26 (by decide)).trans ((hrc1 .x26 (by decide)).trans ((hcs_b7 .x26 (by decide) (by decide)).trans hx26))))))))
      ((hrc7 .x14 (by decide)).trans ((hrc6 .x14 (by decide)).trans (hx14_c5.trans ((hrc4 .x27 (by decide)).trans ((hrc3 .x27 (by decide)).trans ((hrc2 .x27 (by decide)).trans ((hrc1 .x27 (by decide)).trans ((hcs_b7 .x27 (by decide) (by decide)).trans inv.hs11))))))))
      ((hrc7 .x15 (by decide)).trans (hx15_c6.trans ((hrc5 .x19 (by decide)).trans ((hrc4 .x19 (by decide)).trans ((hrc3 .x19 (by decide)).trans ((hrc2 .x19 (by decide)).trans ((hrc1 .x19 (by decide)).trans ((hcs_b7 .x19 (by decide) (by decide)).trans inv.hs3))))))))
  rw [hnum_c7, hden_c7] at hquot_c8
  have rb1_6 := (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6)
  have rc1_7 := ((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7)
  have hrun := (((((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo ra4).thenDo (GuardedRunsLe.of_exact rb1_6)).thenDo rb7).thenDo (GuardedRunsLe.of_exact rc1_7)).thenDo rc8
  exact ⟨c8, hrun.mono (by omega) (by omega), hpc8, fun r hr h1 => (hcs_c8' r hr).trans (hcs_c7 r hr h1),
    (hme_b7.trans (MemExcept.of_mem_eq hmc7_b7 _)).trans (hmc8.mono fun _ ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by unfold ScaleMem.numPtr ScaleMem.quotPtr ScaleCfg.offNum ScaleCfg.offQuot at *; omega, by unfold ScaleMem.quotPtr ScaleMem.hextPtr ScaleCfg.offQuot ScaleCfg.offHext at *; omega⟩
      · exact ⟨by unfold ScaleMem.numPtr ScaleMem.remPtr ScaleCfg.offNum ScaleCfg.offRem at *; omega, by unfold ScaleMem.remPtr ScaleMem.hextPtr ScaleCfg.offRem ScaleCfg.offHext at *; omega⟩),
    hquot_c8⟩

private theorem dualScale_divIsqrt_step {regions : MemoryRegions} {image : Image}
    {base i numSrc denSrc : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hnumBuf : BufOk regions image numSrc c.L_D false) (hdenBuf : BufOk regions image denSrc c.L_D false)
    (hnumDisj : m.scratch_ptr + 8 * c.scratchWords ≤ numSrc ∨ numSrc + 8 * c.L_D ≤ m.scratch_ptr)
    (hdenDisj : m.scratch_ptr + 8 * c.scratchWords ≤ denSrc ∨ denSrc + 8 * c.L_D ≤ m.scratch_ptr)
    (hnumEq : ∀ j < c.L_D, rdW st (numSrc + 8 * j) = rdW s0 (numSrc + 8 * j))
    (hdenEq : ∀ j < c.L_D, rdW st (denSrc + 8 * j) = rdW s0 (denSrc + 8 * j))
    (hNM : getU s0 numSrc c.L_D ≤ getU s0 denSrc c.L_D) (hMpos : 0 < getU s0 denSrc c.L_D)
    (hpc : st.pc = pcAt (base + 72)) (hx24 : st.getReg .x24 = BitVec.ofNat 64 i)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 numSrc) (hx26 : st.getReg .x26 = BitVec.ofNat 64 denSrc) :
    let ModDI : Nat → Prop := fun a => InRange a (m.numPtr c) (m.hextPtr c)
    ∃ st' : State,
      GuardedRunsLe regions image st st'
        (120 + 6 * (2 * c.w_sqrt) + 8 * c.L_D +
          (14 + 6 * c.L_n + 6 * c.L_D + 64 * c.L_n * (51 + 36 * c.L_D)) +
          8 * (2 * c.w_sqrt + 1) + (6 + 12 * c.L_sq + 64 * c.L_sq * (31 + 70 * c.L_sq)))
        (120 + 6 * (2 * c.w_sqrt) + 8 * c.L_D +
          (14 + 6 * c.L_n + 6 * c.L_D + 64 * c.L_n * (51 + 36 * c.L_D)) +
          8 * (2 * c.w_sqrt + 1) + (6 + 12 * c.L_sq + 64 * c.L_sq * (31 + 70 * c.L_sq))) ∧
      st'.pc = pcAt (base + 103) ∧ ScaleInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 i ∧ MemExcept st st' ModDI ∧
      getU st' (m.alphaPtr c) c.L_sq =
        Nat.sqrt ((2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D) / getU s0 denSrc c.L_D) := by
  dsimp only
  let ModDI : Nat → Prop := fun a => InRange a (m.numPtr c) (m.hextPtr c)
  have hsl := ctx.sl_divisqrt
  have hLD_p := ctx.hc.hLD_pos; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hscr_hdr : BufOk regions image m.scratch_ptr 21 false := bufTake ctx.hm.hscr.toRead (by unfold ScaleCfg.scratchWords; omega)
  have hquot_buf : BufOk regions image (m.quotPtr c) c.L_n true := ctx.hm.hscr.sub (off := c.offQuot) (by unfold ScaleCfg.offQuot ScaleCfg.scratchWords; omega)
  have hrad_buf : BufOk regions image (m.radPtr c) (2 * c.L_sq) true := ctx.hm.hscr.sub (off := c.offRad) (by unfold ScaleCfg.offRad ScaleCfg.scratchWords; omega)
  have halpha_buf : BufOk regions image (m.alphaPtr c) (2 * c.L_sq) true := ctx.hm.hscr.sub (off := c.offAlpha) (by unfold ScaleCfg.offAlpha ScaleCfg.scratchWords; omega)
  have hpt : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  obtain ⟨c8, rc8_all, hpc8, hcs_c8, hme_c8, hquot_c8⟩ :=
    dualScale_div_part ctx inv hnumBuf hdenBuf hnumDisj hdenDisj hnumEq hdenEq hMpos hpc hx25 hx26
  have hpc8' : c8.pc = pcAt (base + 72 + 16) := by rw [hpc8]
  have hhdr_c8 : ∀ idx < 21, rdW c8 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hme_c8.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega)
  obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpc8') hpc8' hscr_hdr (by decide) (hpt c8 16 ((hcs_c8 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpd1) hpd1 hscr_hdr (by decide) (hpt d1 14 ((hrd1 .x9 (by decide)).trans ((hcs_c8 .x9 (by decide) (by decide)).trans inv.hs1)) (by decide) (by decide)) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpd2) hpd2 (by decide)
  have hx12_d3' : d3.getReg .x12 = BitVec.ofNat 64 (2 * c.w_sqrt) := by
    rw [hx12_d3, hrd2 .x22 (by decide), hrd1 .x22 (by decide), hcs_c8 .x22 (by decide) (by decide), inv.hs6, slli1_eq_mul2' (by omega)]
  obtain ⟨d4, rd4, hpd4, hmd4, hx12_d4, hrd4⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpd3) hpd3 (by decide) hx12_d3' (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx1_d5, hrd5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpd4) hpd4 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨d6, rd6, hpd6, hnt_d6, hmd6, hcpy_d6⟩ :=
    biCopy_spec (ret := base + 93) ctx.sl_copy (bufTake (M := 2 * c.w_sqrt + 1) hrad_buf (by unfold ScaleCfg.L_sq; omega))
      (bufTake (M := 2 * c.w_sqrt + 1) hquot_buf.toRead (by unfold ScaleCfg.L_n; omega))
      (Or.inr (Or.inr (by unfold ScaleMem.quotPtr ScaleMem.radPtr ScaleCfg.offQuot ScaleCfg.offRad ScaleCfg.L_n; omega)))
      (by omega) (hret_of_hbase ctx.hbase (by decide)) hpd5 (by rw [hx1_d5])
      ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans ((hhdr_c8 16 (by decide)).trans inv.hptrs.2.2.2.1))))))
      ((hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans (hx11_d2.trans ((by unfold rdW MachineState.getMem; rw [hmd1] : rdW d1 _ = rdW c8 _).trans ((hhdr_c8 14 (by decide)).trans inv.hptrs.2.1))))))
      ((hrd5 .x12 (by decide)).trans hx12_d4)
  have hmd5_c8 : d5.mem = c8.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hme_d6 : MemExcept st d6 ModDI :=
    (hme_c8.trans (MemExcept.of_mem_eq hmd5_c8 _)).trans
      (MemExcept.of_memOnlyIn hmd6 fun _ h1 h2 => ⟨by unfold ScaleMem.numPtr ScaleMem.radPtr ScaleCfg.offNum ScaleCfg.offRad at *; omega,
        by unfold ScaleMem.radPtr ScaleMem.hextPtr ScaleCfg.offRad ScaleCfg.offHext ScaleCfg.L_sq at *; omega⟩)
  have hcs_d6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d6.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_d6 r hne.1).trans ((hrd5 r h1).trans ((hrd4 r hne.2.2.2).trans ((hrd3 r hne.2.2.2).trans
      ((hrd2 r hne.2.2.1).trans ((hrd1 r hne.2.1).trans (hcs_c8 r hr h1))))))
  have hpd6' : d6.pc = pcAt (base + 72 + 21) := by rw [hpd6]
  have hhdr_d6 : ∀ idx < 21, rdW d6 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hme_d6.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega)
  obtain ⟨e1, re1, hpe1, hme1, hx5_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpd6') hpd6' hscr_hdr (by decide) (hpt d6 16 ((hcs_d6 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx6_e2, hre2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpe1) hpe1 (by decide)
  have hx6_e2' : e2.getReg .x6 = BitVec.ofNat 64 (2 * c.w_sqrt) := by
    rw [hx6_e2, hre1 .x22 (by decide), hcs_d6 .x22 (by decide) (by decide), inv.hs6, slli1_eq_mul2' (by omega)]
  obtain ⟨e3, re3, hpe3, hme3, hx6_e3, hre3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpe2) hpe2 (by decide) hx6_e2' (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx6_e4, hre4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpe3) hpe3 (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx5_e5, hre5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpe4) hpe4 (by decide)
  have hrad_top_a : e5.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (m.radPtr c + 8 * (2 * c.w_sqrt + 1)) := by
    change e3.getReg .x6 = BitVec.ofNat 64 (2 * c.w_sqrt + 1) at hx6_e3
    rw [sext12_zero, BitVec.add_zero, hx5_e5, hre4 .x5 (by decide), hre3 .x5 (by decide), hre2 .x5 (by decide),
        hx5_e1, hhdr_d6 16 (by decide), inv.hptrs.2.2.2.1, hx6_e4, hx6_e3, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨e6, re6, hpe6, hsd_e6, hso_e6, hre6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpe5) hpe5 hrad_buf (by unfold ScaleCfg.L_sq; omega) hrad_top_a
  have hme_e6 : MemExcept st e6 ModDI := hme_d6.trans fun a ha hnot =>
    (hso_e6 a ha (fun he => hnot ⟨by unfold ScaleMem.numPtr ScaleMem.radPtr ScaleCfg.offNum ScaleCfg.offRad at *; omega,
      by unfold ScaleMem.radPtr ScaleMem.hextPtr ScaleCfg.offRad ScaleCfg.offHext ScaleCfg.L_sq at *; omega⟩)).trans (by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1])
  have hhdr_e6 : ∀ idx < 21, rdW e6 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi =>
    hme_e6.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega)
  have hcs_e6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e6.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hre6 r).trans ((hre5 r hne.1).trans ((hre4 r hne.2).trans ((hre3 r hne.2).trans ((hre2 r hne.2).trans ((hre1 r hne.1).trans (hcs_d6 r hr h1))))))
  obtain ⟨e7, re7, hpe7, hme7, hx10_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpe6) hpe6 hscr_hdr (by decide) (hpt e6 17 ((hcs_e6 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx11_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpe7) hpe7 hscr_hdr (by decide) (hpt e7 16 ((hre7 .x9 (by decide)).trans ((hcs_e6 .x9 (by decide) (by decide)).trans inv.hs1)) (by decide) (by decide)) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx12_e9, hre9⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hpe8) hpe8 (by decide) ((hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hcs_e6 .x22 (by decide) (by decide)).trans inv.hs6))) (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx1_e10, hre10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hpe9) hpe9 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hme10_e6 : e10.mem = e6.mem := hme10.trans (hme9.trans (hme8.trans hme7))
  have hrad_val : getU e10 (m.radPtr c) (2 * c.L_sq) = (2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D) / getU s0 denSrc c.L_D := by
    have hQ_le : (2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D) / getU s0 denSrc c.L_D ≤ 2 ^ (128 * c.w_sqrt) :=
      Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ hNM).trans_eq (Nat.mul_comm _ _))
    have hQ_lt : getU c8 (m.quotPtr c) c.L_n < 2 ^ (64 * (2 * c.w_sqrt + 1)) := by
      rw [hquot_c8]; have := Nat.pow_lt_pow_right (a := 2) (by decide) (show 128 * c.w_sqrt < 64 * (2 * c.w_sqrt + 1) by omega); omega
    have hq_trunc : getU c8 (m.quotPtr c) (2 * c.w_sqrt + 1) = getU c8 (m.quotPtr c) c.L_n := by
      have hsp := getU_split_at c8 (m.quotPtr c) c.L_n (2 * c.w_sqrt + 1) (by unfold ScaleCfg.L_n; omega)
      have hhi0 : getU c8 (m.quotPtr c + 8 * (2 * c.w_sqrt + 1)) (c.L_n - (2 * c.w_sqrt + 1)) = 0 := by
        by_contra hne; have := Nat.le_mul_of_pos_left (2 ^ (64 * (2 * c.w_sqrt + 1))) (Nat.pos_of_ne_zero hne); omega
      rw [hhi0, Nat.zero_mul, Nat.add_zero] at hsp; exact hsp.symm
    rw [show 2 * c.L_sq = (2 * c.w_sqrt + 1) + 1 by unfold ScaleCfg.L_sq; omega, getU_succ]
    have htop0 : rdW e10 (m.radPtr c + 8 * (2 * c.w_sqrt + 1)) = 0#64 :=
      (by unfold rdW MachineState.getMem; rw [hme10_e6] : rdW e10 _ = rdW e6 _).trans (hsd_e6.trans (getReg_x0 e5))
    have hlo_eq : getU e10 (m.radPtr c) (2 * c.w_sqrt + 1) = getU c8 (m.quotPtr c) (2 * c.w_sqrt + 1) :=
      getU_congr_ptr fun j hj =>
        ((by unfold rdW MachineState.getMem; rw [hme10_e6] : rdW e10 _ = rdW e6 _).trans
          ((hso_e6 _ (by have := hrad_buf.lt_pow64; unfold ScaleCfg.L_sq at *; omega) (by omega)).trans
            (by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]))).trans
          ((hcpy_d6 j hj).trans (by unfold rdW MachineState.getMem; rw [hmd5_c8]))
    rw [hlo_eq, htop0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, hq_trunc, hquot_c8]
  obtain ⟨sf, rsf, hpf, hcs_sf', hmsf, _, halpha_sf, _⟩ :=
    biIsqrt_spec (ret := base + 103) ctx.sl_isqrt halpha_buf hrad_buf
      (Or.inr (by unfold ScaleMem.radPtr ScaleMem.alphaPtr ScaleCfg.offRad ScaleCfg.offAlpha; omega))
      (by unfold ScaleCfg.L_sq; omega) (by unfold ScaleCfg.L_sq; omega) (hret_of_hbase ctx.hbase (by decide)) hpe10 (by rw [hx1_e10])
      ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans (hx10_e7.trans ((hhdr_e6 17 (by decide)).trans inv.hptrs.2.2.2.2.1)))))
      ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans (hx11_e8.trans ((by unfold rdW MachineState.getMem; rw [hme7] : rdW e7 _ = rdW e6 _).trans ((hhdr_e6 16 (by decide)).trans inv.hptrs.2.2.2.1)))))
      ((hre10 .x12 (by decide)).trans hx12_e9)
  rw [hrad_val] at halpha_sf
  have hme_all : MemExcept st sf ModDI :=
    (hme_e6.trans (MemExcept.of_mem_eq hme10_e6 _)).trans (hmsf.mono fun _ ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by unfold ScaleMem.numPtr ScaleMem.alphaPtr ScaleCfg.offNum ScaleCfg.offAlpha at *; omega, by unfold ScaleMem.alphaPtr ScaleMem.hextPtr ScaleCfg.offAlpha ScaleCfg.offHext at *; omega⟩
      · exact ⟨by unfold ScaleMem.numPtr ScaleMem.radPtr ScaleCfg.offNum ScaleCfg.offRad at *; omega, by unfold ScaleMem.radPtr ScaleMem.hextPtr ScaleCfg.offRad ScaleCfg.offHext at *; omega⟩)
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hcs_sf' r hr).trans ((hre10 r h1).trans ((hre9 r hne.2.2).trans ((hre8 r hne.2.1).trans ((hre7 r hne.1).trans (hcs_e6 r hr h1)))))
  have inv' : ScaleInv c m s0 sf :=
    inv.preserve (scr_lt_pow64 ctx.hm) hme_all
      (fun _ ⟨h1, h2⟩ => Or.inr ⟨by unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega, by unfold ScaleMem.hextPtr ScaleCfg.offHext ScaleCfg.scratchWords at *; omega⟩)
      (fun _ hi ⟨h1, _⟩ => by unfold ScaleMem.numPtr ScaleCfg.offNum at h1; omega) (fun _ _ ⟨_, h2⟩ => by omega)
      (fun r hr => hcs_sf r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have rd1_5 := ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5)
  have re1_10 := (((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10)
  have hrun := (((rc8_all.thenDo (GuardedRunsLe.of_exact rd1_5)).thenDo rd6).thenDo (GuardedRunsLe.of_exact re1_10)).thenDo rsf
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, inv', (hcs_sf .x24 (by decide) (by decide)).trans hx24, hme_all, halpha_sf⟩

-- =====================================================================
-- Section 3: Stage 3 — Multiply by `H` + Word-Shift Store (`103..130 -> 56`)
-- =====================================================================

private theorem dualScale_mulStore_mul {regions : MemoryRegions} {image : Image}
    {base a : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hpc : st.pc = pcAt (base + 103))
    (halpha : getU st (m.alphaPtr c) c.L_sq = a) :
    ∃ c6 : State,
      GuardedRunsLe regions image st c6
        (25 + 6 * c.L_mul + 8 * c.L_sq + (6 + 12 * c.L_mul + c.L_mul * (13 + 21 * c.L_mul)))
        (25 + 6 * c.L_mul + 8 * c.L_sq + (6 + 12 * c.L_mul + c.L_mul * (13 + 21 * c.L_mul))) ∧
      c6.pc = pcAt (base + 115) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → c6.getReg r = st.getReg r) ∧
      MemExcept st c6 (fun p => InRange p (m.aextPtr c) (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getU c6 (m.prodPtr c) (2 * c.L_mul) = getU s0 m.H_ptr c.L_Z * a := by
  let ModM : Nat → Prop := fun p => InRange p (m.aextPtr c) (m.scratch_ptr + 8 * c.scratchWords)
  have hsl := ctx.sl_mulst
  have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hscr_hdr : BufOk regions image m.scratch_ptr 21 false := bufTake ctx.hm.hscr.toRead (by unfold ScaleCfg.scratchWords; omega)
  have hhext_buf : BufOk regions image (m.hextPtr c) c.L_mul false := ctx.hm.hscr.toRead.sub (off := c.offHext) (by unfold ScaleCfg.offHext ScaleCfg.scratchWords; omega)
  have haext_buf : BufOk regions image (m.aextPtr c) c.L_mul true := ctx.hm.hscr.sub (off := c.offAext) (by unfold ScaleCfg.offAext ScaleCfg.scratchWords; omega)
  have hprod_buf : BufOk regions image (m.prodPtr c) (2 * c.L_mul) true := ctx.hm.hscr.sub (off := c.offProd) (by unfold ScaleCfg.offProd ScaleCfg.scratchWords; omega)
  have halpha_buf : BufOk regions image (m.alphaPtr c) c.L_sq false := ctx.hm.hscr.toRead.sub (off := c.offAlpha) (by unfold ScaleCfg.offAlpha ScaleCfg.scratchWords; omega)
  have hpt : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  have hpc0 : st.pc = pcAt (base + 103 + 0) := hpc
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hscr_hdr (by decide) (hpt st 19 inv.hs1 (by decide) (by decide)) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_a3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hpa2) hpa2 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨a4, ra4, hpa4, hnt_a4, hma4, hzero_a4⟩ :=
    biZero_spec (ret := base + 106) ctx.sl_zero haext_buf (by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega) (hret_of_hbase ctx.hbase (by decide)) hpa3
      (by rw [hx1_a3])
      ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans inv.hptrs.2.2.2.2.2.2.1)))
      ((hra3 .x11 (by decide)).trans (hx11_a2.trans ((hra1 .x23 (by decide)).trans inv.hs7)))
  have hme_a4 : MemExcept st a4 ModM :=
    (MemExcept.of_mem_eq (hma3.trans (hma2.trans hma1)) _).trans
      (MemExcept.of_memOnlyIn hma4 fun _ h1 h2 => ⟨h1, by unfold ScaleMem.aextPtr ScaleCfg.offAext ScaleCfg.scratchWords at *; omega⟩)
  have hcs_a4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a4.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_a4 r hne.1).trans ((hra3 r h1).trans ((hra2 r hne.2.2).trans (hra1 r hne.2.1)))
  have hhdr_a4 : ∀ idx < 21, rdW a4 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi' =>
    hme_a4.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.aextPtr ScaleCfg.offAext at h1; omega)
  have hpa4' : a4.pc = pcAt (base + 103 + 3) := by rw [hpa4]
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpa4') hpa4' hscr_hdr (by decide) (hpt a4 19 ((hcs_a4 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpb1) hpb1 hscr_hdr (by decide) (hpt b1 17 ((hrb1 .x9 (by decide)).trans ((hcs_a4 .x9 (by decide) (by decide)).trans inv.hs1)) (by decide) (by decide)) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx12_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpb2) hpb2 (by decide) ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_a4 .x22 (by decide) (by decide)).trans inv.hs6))) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpb3) hpb3 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨b5, rb5, hpb5, hnt_b5, hmb5, hcpy_b5⟩ :=
    biCopy_spec (ret := base + 110) ctx.sl_copy (bufTake (M := c.L_sq) haext_buf (by unfold ScaleCfg.L_mul; omega)) halpha_buf
      (Or.inr (Or.inr (by unfold ScaleMem.alphaPtr ScaleMem.aextPtr ScaleCfg.offAlpha ScaleCfg.offAext; omega)))
      (by unfold ScaleCfg.L_sq; omega) (hret_of_hbase ctx.hbase (by decide)) hpb4
      (by rw [hx1_b4])
      ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans ((hhdr_a4 19 (by decide)).trans inv.hptrs.2.2.2.2.2.2.1)))))
      ((hrb4 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans (hx11_b2.trans ((by unfold rdW MachineState.getMem; rw [hmb1] : rdW b1 _ = rdW a4 _).trans ((hhdr_a4 17 (by decide)).trans inv.hptrs.2.2.2.2.1)))))
      ((hrb4 .x12 (by decide)).trans hx12_b3)
  have hmb4_a4 : b4.mem = a4.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
  have hme_b5 : MemExcept st b5 ModM :=
    (hme_a4.trans (MemExcept.of_mem_eq hmb4_a4 _)).trans
      (MemExcept.of_memOnlyIn hmb5 fun _ h1 h2 => ⟨h1, by unfold ScaleMem.aextPtr ScaleCfg.offAext ScaleCfg.scratchWords ScaleCfg.L_mul at *; omega⟩)
  have hcs_b5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b5.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_b5 r hne.1).trans ((hrb4 r h1).trans ((hrb3 r hne.2.2.2).trans ((hrb2 r hne.2.2.1).trans ((hrb1 r hne.2.1).trans (hcs_a4 r hr h1)))))
  have haext_b5 : getU b5 (m.aextPtr c) c.L_mul = a := by
    rw [getU_split_at b5 (m.aextPtr c) c.L_mul c.L_sq (by unfold ScaleCfg.L_mul; omega)]
    have hlo : getU b5 (m.aextPtr c) c.L_sq = a :=
      (getU_congr_ptr fun j hj => (hcpy_b5 j hj).trans
        ((by unfold rdW MachineState.getMem; rw [hmb4_a4] : rdW b4 _ = rdW a4 _).trans
          (hme_a4.rdW_eq (by have := halpha_buf.lt_pow64; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.alphaPtr ScaleMem.aextPtr ScaleCfg.offAlpha ScaleCfg.offAext at *; omega)))).trans halpha
    have hhi : getU b5 (m.aextPtr c + 8 * c.L_sq) (c.L_mul - c.L_sq) = 0 := by
      unfold getU; refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      have hrw : rdW b5 (m.aextPtr c + 8 * c.L_sq + 8 * j) = 0#64 := by
        rw [show m.aextPtr c + 8 * c.L_sq + 8 * j = m.aextPtr c + 8 * (c.L_sq + j) by omega]
        exact (hmb5.rdW_eq (by have := haext_buf.lt_pow64; omega) (by right; omega)).trans
          ((by unfold rdW MachineState.getMem; rw [hmb4_a4] : rdW b4 _ = rdW a4 _).trans
            ((getU_eq_zero_iff a4 (m.aextPtr c) c.L_mul).mp hzero_a4 (c.L_sq + j) (by omega)))
      rw [hrw, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    rw [hlo, hhi, Nat.zero_mul, Nat.add_zero]
  have hpb5' : b5.pc = pcAt (base + 103 + 7) := by rw [hpb5]
  have hhdr_b5 : ∀ idx < 21, rdW b5 (m.scratch_ptr + 8 * idx) = rdW st (m.scratch_ptr + 8 * idx) := fun idx hi' =>
    hme_b5.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.aextPtr ScaleCfg.offAext at h1; omega)
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpb5') hpb5' hscr_hdr (by decide) (hpt b5 20 ((hcs_b5 .x9 (by decide) (by decide)).trans inv.hs1) (by decide) (by decide)) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpc1) hpc1 hscr_hdr (by decide) (hpt c1 18 ((hrc1 .x9 (by decide)).trans ((hcs_b5 .x9 (by decide) (by decide)).trans inv.hs1)) (by decide) (by decide)) (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpc2) hpc2 hscr_hdr (by decide) (hpt c2 19 ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_b5 .x9 (by decide) (by decide)).trans inv.hs1))) (by decide) (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx13_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpc4) hpc4 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc5_b5 : c5.mem = b5.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  have hhext_c5 : getU c5 (m.hextPtr c) c.L_mul = getU s0 m.H_ptr c.L_Z :=
    (getU_congr fun j hj => (by unfold rdW MachineState.getMem; rw [hmc5_b5] : rdW c5 _ = rdW b5 _).trans
      (hme_b5.rdW_eq (by have := hhext_buf.lt_pow64; omega) (by rintro ⟨h1, _⟩; unfold ScaleMem.hextPtr ScaleMem.aextPtr ScaleCfg.offHext ScaleCfg.offAext at *; omega))).trans inv.hhext
  have haext_c5 : getU c5 (m.aextPtr c) c.L_mul = a :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5_b5]).trans haext_b5
  obtain ⟨c6, rc6, hpc6, hmp_c6, hmc6, hprod_c6⟩ :=
    biMulU_spec (ret := base + 115) ctx.sl_mulU hprod_buf hhext_buf haext_buf.toRead
      (Or.inr (by unfold ScaleMem.hextPtr ScaleMem.prodPtr ScaleCfg.offHext ScaleCfg.offProd; omega))
      (Or.inr (by unfold ScaleMem.aextPtr ScaleMem.prodPtr ScaleCfg.offAext ScaleCfg.offProd; omega))
      (by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega) (hret_of_hbase ctx.hbase (by decide)) hpc5
      (by rw [hx1_c5])
      ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans ((hhdr_b5 20 (by decide)).trans inv.hptrs.2.2.2.2.2.2.2))))))
      ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans (hx11_c2.trans ((by unfold rdW MachineState.getMem; rw [hmc1] : rdW c1 _ = rdW b5 _).trans ((hhdr_b5 18 (by decide)).trans inv.hptrs.2.2.2.2.2.1))))))
      ((hrc5 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans (hx12_c3.trans ((by unfold rdW MachineState.getMem; rw [hmc2, hmc1] : rdW c2 _ = rdW b5 _).trans ((hhdr_b5 19 (by decide)).trans inv.hptrs.2.2.2.2.2.2.1)))))
      ((hrc5 .x13 (by decide)).trans (hx13_c4.trans ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hcs_b5 .x23 (by decide) (by decide)).trans inv.hs7))))))
  rw [hhext_c5, haext_c5] at hprod_c6
  have rb1_4 := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4)
  have rc1_5 := ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5)
  have hrun := (((((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo ra4).thenDo
    (GuardedRunsLe.of_exact rb1_4)).thenDo rb5).thenDo
    (GuardedRunsLe.of_exact rc1_5)).thenDo rc6
  have hmul_le : c.L_mul * (13 + 19 * c.L_mul) ≤ c.L_mul * (13 + 21 * c.L_mul) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨c6, hrun.mono (by omega) (by omega), hpc6, fun r hr h1 => ?_,
    (hme_b5.trans (MemExcept.of_mem_eq hmc5_b5 _)).trans
      (MemExcept.of_memOnlyIn hmc6 fun _ h1 h2 => ⟨by unfold ScaleMem.aextPtr ScaleMem.prodPtr ScaleCfg.offAext ScaleCfg.offProd at *; omega,
        by unfold ScaleMem.prodPtr ScaleCfg.offProd ScaleCfg.scratchWords at *; omega⟩),
    hprod_c6⟩
  have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hmp_c6 r (Or.inl hr)).trans ((hrc5 r h1).trans ((hrc4 r hne.2.2.2).trans ((hrc3 r hne.2.2.1).trans
    ((hrc2 r hne.2.1).trans ((hrc1 r hne.1).trans (hcs_b5 r hr h1))))))

private theorem dualScale_mulStore_zero {regions : MemoryRegions} {image : Image}
    {base i : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st c6 : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hi : i < c.k) (hpc6 : c6.pc = pcAt (base + 115))
    (hcs_c6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c6.getReg r = st.getReg r)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i)
    (hme_c6 : MemExcept st c6 (fun p => InRange p (m.aextPtr c) (m.scratch_ptr + 8 * c.scratchWords))) :
    ∃ d9 : State, GuardedRunsLe regions image c6 d9 (11 + 6 * (c.L_res - c.w_sqrt)) (12 + 6 * (c.L_res - c.w_sqrt)) ∧
      d9.pc = pcAt (base + 123) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → d9.getReg r = st.getReg r) ∧
      d9.getReg .x25 = BitVec.ofNat 64 (m.outEntry c i) ∧
      MemOnlyIn c6 d9 (m.outEntry c i) (m.outEntry c i + 8 * (c.L_res - c.w_sqrt)) ∧
      getU d9 (m.outEntry c i) (c.L_res - c.w_sqrt) = 0 := by
  have hsl := ctx.sl_mulst
  have hk_b := ctx.hc.hk_bound; have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hout_i : BufOk regions image (m.outEntry c i) c.L_u0 true := by
    have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1
    exact ctx.hm.hout.sub (off := i * c.L_u0) (by omega)
  have hpc6' : c6.pc = pcAt (base + 103 + 12) := by rw [hpc6]
  obtain ⟨d1, rd1, hpd1, hmd1, hx5_d1, hrd1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpc6') hpc6' (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx5_d3, hrd3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpd2) hpd2 (by decide)
  have had72 : d3.getReg .x8 + signExtend12 (BitVec.ofNat 12 72) = BitVec.ofNat 64 (m.desc_ptr + 8 * 9) := by
    rw [hrd3 .x8 (by decide), hrd2 .x8 (by decide), hrd1 .x8 (by decide), hcs_c6 .x8 (by decide) (by decide), inv.hs0,
        show signExtend12 (BitVec.ofNat 12 72) = BitVec.ofNat 64 72 by decide, bv64_add]
  obtain ⟨d4, rd4, hpd4, hmd4, hx6_d4, hrd4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpd3) hpd3 ctx.hm.hdesc (by decide) had72 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx25_d5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, hx10_d6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpd5) hpd5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, hx11_d7, hrd7⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpd6) hpd6 (by decide)
  obtain ⟨d8, rd8, hpd8, hmd8, hx1_d8, hrd8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpd7) hpd7 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hiLu0 : i * c.L_u0 < 2 ^ 30 := by
    have : c.k * c.L_u0 < 2 ^ 15 * 2 ^ 13 := Nat.mul_lt_mul_of_le_of_lt hk_b (by unfold ScaleCfg.L_u0; omega) (by positivity)
    have : i * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi.le; omega
  have hdesc_c6 : rdW c6 (m.desc_ptr + 8 * 9) = BitVec.ofNat 64 m.d_out_ptr :=
    (hme_c6.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
      rintro ⟨h1, h2⟩; rcases ctx.hm.hdisj_sd with h | h <;> unfold ScaleMem.aextPtr ScaleCfg.offAext at * <;> omega)).trans
      ((inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.1)
  have hx25_d5' : d5.getReg .x25 = BitVec.ofNat 64 (m.outEntry c i) := by
    rw [hx25_d5, hx6_d4, (show rdW d3 (m.desc_ptr + 8 * 9) = rdW c6 (m.desc_ptr + 8 * 9) by unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1]), hdesc_c6,
        hrd4 .x5 (by decide), hx5_d3, hx5_d2, hrd1 .x24 (by decide), hcs_c6 .x24 (by decide) (by decide), hx24,
        hx5_d1, hcs_c6 .x20 (by decide) (by decide), inv.hs4, hcs_c6 .x21 (by decide) (by decide), inv.hs5,
        bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8' (by change i * c.L_u0 < 2 ^ 61; omega), bv64_add]; rfl
  obtain ⟨d9, rd9, hpd9, hnt_d9, hmd9, hzero_d9⟩ :=
    biZero_spec (ret := base + 123) ctx.sl_zero (bufTake (M := c.L_res - c.w_sqrt) hout_i (by unfold ScaleCfg.L_u0; omega)) (by omega) (hret_of_hbase ctx.hbase (by decide)) hpd8
      (by rw [hx1_d8]) ((hrd8 .x10 (by decide)).trans ((hrd7 .x10 (by decide)).trans (hx10_d6.trans hx25_d5')))
      (by rw [hrd8 .x11 (by decide), hx11_d7, hrd6 .x21 (by decide), hrd5 .x21 (by decide), hrd4 .x21 (by decide),
              hrd3 .x21 (by decide), hrd2 .x21 (by decide), hrd1 .x21 (by decide), hcs_c6 .x21 (by decide) (by decide), inv.hs5,
              hrd6 .x22 (by decide), hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide), hrd2 .x22 (by decide),
              hrd1 .x22 (by decide), hcs_c6 .x22 (by decide) (by decide), inv.hs6, sci_sub_bv hw_le (by omega)])
  have rd1_8 := (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8)
  refine ⟨d9, ((GuardedRunsLe.of_exact rd1_8).thenDo rd9).mono (by omega) (by omega), hpd9, fun r hr h1 h25 => by
      have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hnt_d9 r hne.1).trans ((hrd8 r h1).trans ((hrd7 r hne.2.2.2.2).trans ((hrd6 r hne.2.2.2.1).trans
        ((hrd5 r h25).trans ((hrd4 r hne.2.2.1).trans ((hrd3 r hne.2.1).trans ((hrd2 r hne.2.1).trans ((hrd1 r hne.2.1).trans (hcs_c6 r hr h1))))))))),
    (hnt_d9 .x25 (by decide)).trans ((hrd8 .x25 (by decide)).trans ((hrd7 .x25 (by decide)).trans ((hrd6 .x25 (by decide)).trans hx25_d5'))),
    (MemOnlyIn.of_mem_eq (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))) _ _).trans hmd9, hzero_d9⟩

private theorem dualScale_mulStore_step {regions : MemoryRegions} {image : Image}
    {base i a : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 st : State}
    (ctx : ScaleCtx regions image base c m s0) (inv : ScaleInv c m s0 st)
    (hi : i < c.k) (ha_le : a ≤ 2 ^ (64 * c.w_sqrt))
    (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hpc : st.pc = pcAt (base + 103)) (hx24 : st.getReg .x24 = BitVec.ofNat 64 i)
    (halpha : getU st (m.alphaPtr c) c.L_sq = a) :
    let ModMS : Nat → Prop := fun p =>
      InRange p (m.aextPtr c) (m.scratch_ptr + 8 * c.scratchWords) ∨
      InRange p (m.outEntry c i) (m.outEntry c i + 8 * c.L_u0)
    ∃ st' : State,
      GuardedRunsLe regions image st st'
        (60 + 6 * c.L_mul + 8 * c.L_sq + (6 + 12 * c.L_mul + c.L_mul * (13 + 21 * c.L_mul)) +
          6 * (c.L_res - c.w_sqrt) + 8 * (c.L_Z + c.w_sqrt))
        (60 + 6 * c.L_mul + 8 * c.L_sq + (6 + 12 * c.L_mul + c.L_mul * (13 + 21 * c.L_mul)) +
          6 * (c.L_res - c.w_sqrt) + 8 * (c.L_Z + c.w_sqrt)) ∧
      st'.pc = pcAt (base + 56) ∧ ScaleInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧ MemExcept st st' ModMS ∧
      getS st' (m.outEntry c i) c.L_u0 = ((getU s0 m.H_ptr c.L_Z * a * 2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int) := by
  dsimp only
  let ModMS : Nat → Prop := fun p =>
    InRange p (m.aextPtr c) (m.scratch_ptr + 8 * c.scratchWords) ∨ InRange p (m.outEntry c i) (m.outEntry c i + 8 * c.L_u0)
  have hsl := ctx.sl_mulst
  have hLZ_p := ctx.hc.hLZ_pos; have hLZ_b := ctx.hc.hLZ_b; have hLr_b := ctx.hc.hLr_b; have hw_le := ctx.hc.hw_le
  have hscr_hdr : BufOk regions image m.scratch_ptr 21 false := bufTake ctx.hm.hscr.toRead (by unfold ScaleCfg.scratchWords; omega)
  have hprod_buf : BufOk regions image (m.prodPtr c) (2 * c.L_mul) true := ctx.hm.hscr.sub (off := c.offProd) (by unfold ScaleCfg.offProd ScaleCfg.scratchWords; omega)
  have hout_i : BufOk regions image (m.outEntry c i) c.L_u0 true := by
    have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1
    exact ctx.hm.hout.sub (off := i * c.L_u0) (by omega)
  have hpt : ∀ (u : State) (idx : Nat), u.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr → 13 ≤ idx → idx < 21 →
      u.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (m.scratch_ptr + 8 * idx) := fun u idx h9 h1 h2 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) := by interval_cases idx <;> decide
    rw [h9, hse, bv64_add]
  obtain ⟨c6, rc6_all, hpc6, hcs_c6, hme_c6_m, hprod_c6⟩ := dualScale_mulStore_mul ctx inv hpc halpha
  obtain ⟨d9, rd9_all, hpd9, hcs_d9, hx25_d9, hmd9, hzero_d9⟩ := dualScale_mulStore_zero ctx inv hi hpc6 hcs_c6 hx24 hme_c6_m
  have hme_d9 : MemExcept st d9 ModMS :=
    (hme_c6_m.mono fun _ h => Or.inl h).trans (MemExcept.of_memOnlyIn hmd9 fun _ h1 h2 => Or.inr ⟨h1, by unfold ScaleCfg.L_u0; omega⟩)
  have hpd9' : d9.pc = pcAt (base + 103 + 20) := by rw [hpd9]
  obtain ⟨e1, re1, hpe1, hme1, hx5_e1, hre1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpd9') hpd9' (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx5_e2, hre2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx10_e3, hre3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx11_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpe3) hpe3 hscr_hdr (by decide)
    (hpt e3 20 ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcs_d9 .x9 (by decide) (by decide) (by decide)).trans inv.hs1)))) (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx12_e5, hre5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpe4) hpe4 (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx1_e6, hre6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpe5) hpe5 (sci_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hout_hi : BufOk regions image (m.outEntry c i + 8 * (c.L_res - c.w_sqrt)) (c.L_Z + c.w_sqrt) true :=
    hout_i.sub (off := c.L_res - c.w_sqrt) (by unfold ScaleCfg.L_u0; omega)
  have hprod_pref : BufOk regions image (m.prodPtr c) (c.L_Z + c.w_sqrt) false :=
    bufTake hprod_buf.toRead (by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega)
  have hdisj_op : (m.outEntry c i + 8 * (c.L_res - c.w_sqrt)) + 8 * (c.L_Z + c.w_sqrt) ≤ m.prodPtr c ∨
      m.prodPtr c + 8 * (c.L_Z + c.w_sqrt) ≤ m.outEntry c i + 8 * (c.L_res - c.w_sqrt) := by
    have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
    have hsq_eq : c.L_sq = c.w_sqrt + 1 := rfl
    have hd_os := ctx.hm.hdisj_os
    unfold ScaleMem.outEntry ScaleMem.prodPtr ScaleCfg.offProd ScaleCfg.L_u0 ScaleCfg.scratchWords at *
    unfold ScaleCfg.L_mul at *
    rcases hd_os with h | h <;> [left; right] <;> omega
  have hhdr_d9 : rdW d9 (m.scratch_ptr + 8 * 20) = BitVec.ofNat 64 (m.prodPtr c) :=
    (hme_d9.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold ScaleCfg.scratchWords at *; omega) (by
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · unfold ScaleMem.aextPtr ScaleCfg.offAext at h1; omega
      · have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
        have hd_os := ctx.hm.hdisj_os; unfold ScaleMem.outEntry ScaleCfg.scratchWords at *; rcases hd_os with h | h <;> omega)).trans inv.hptrs.2.2.2.2.2.2.2
  have hx10_e6 : e6.getReg .x10 = BitVec.ofNat 64 (m.outEntry c i + 8 * (c.L_res - c.w_sqrt)) := by
    rw [hre6 .x10 (by decide), hre5 .x10 (by decide), hre4 .x10 (by decide), hx10_e3, hre2 .x25 (by decide), hre1 .x25 (by decide),
        hx25_d9, hx5_e2, hx5_e1, hcs_d9 .x21 (by decide) (by decide) (by decide), inv.hs5,
        hcs_d9 .x22 (by decide) (by decide) (by decide), inv.hs6, sci_sub_bv hw_le (by omega), slli3_eq_mul8' (by omega), bv64_add]
  have hx11_e6 : e6.getReg .x11 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hre6 .x11 (by decide), hre5 .x11 (by decide), hx11_e4, (show rdW e3 (m.scratch_ptr + 8 * 20) = rdW d9 (m.scratch_ptr + 8 * 20) by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]), hhdr_d9]
  have hx12_e6 : e6.getReg .x12 = BitVec.ofNat 64 (c.L_Z + c.w_sqrt) := by
    rw [hre6 .x12 (by decide), hx12_e5, hre4 .x20 (by decide), hre3 .x20 (by decide), hre2 .x20 (by decide), hre1 .x20 (by decide),
        hcs_d9 .x20 (by decide) (by decide) (by decide), inv.hs4,
        hre4 .x22 (by decide), hre3 .x22 (by decide), hre2 .x22 (by decide), hre1 .x22 (by decide),
        hcs_d9 .x22 (by decide) (by decide) (by decide), inv.hs6, bv64_add]
  obtain ⟨e7, re7, hpe7, hnt_e7, hme7, hcpy_e7⟩ :=
    biCopy_spec (ret := base + 129) ctx.sl_copy hout_hi hprod_pref (Or.inr hdisj_op) (by omega) (hret_of_hbase ctx.hbase (by decide)) hpe6
      (by rw [hx1_e6]) hx10_e6 hx11_e6 hx12_e6
  have hpe7' : e7.pc = pcAt (base + 103 + 26) := by rw [hpe7]
  have hcs_e7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → e7.getReg r = st.getReg r := fun r hr h1 h25 => by
    have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hnt_e7 r hne.1).trans ((hre6 r h1).trans ((hre5 r hne.2.2.2.2).trans ((hre4 r hne.2.2.2.1).trans
      ((hre3 r hne.2.2.1).trans ((hre2 r hne.2.1).trans ((hre1 r hne.2.1).trans (hcs_d9 r hr h1 h25)))))))
  obtain ⟨f1, rf1, hpf1, hmf1, hx24_f1, hrf1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpe7') hpe7' (by decide) ((hcs_e7 .x24 (by decide) (by decide) (by decide)).trans hx24) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpf1) hpf1 (sci_pcAt_jl base (by omega) (by decide) (by decide))
  have hme6_d9 : e6.mem = d9.mem := hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))
  have hme_all : MemExcept st sf ModMS :=
    ((hme_d9.trans (MemExcept.of_mem_eq hme6_d9 _)).trans
      (MemExcept.of_memOnlyIn hme7 fun _ h1 h2 => Or.inr ⟨by omega, by unfold ScaleCfg.L_u0; omega⟩)).trans
      (MemExcept.of_mem_eq (hmf.trans hmf1) _)
  have inv' : ScaleInv c m s0 sf :=
    inv.preserve (scr_lt_pow64 ctx.hm) hme_all
      (fun _ ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by unfold ScaleMem.aextPtr ScaleCfg.offAext at h1; omega, h2⟩
        · have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
          exact Or.inl ⟨by unfold ScaleMem.outEntry at h1; omega, by unfold ScaleMem.outEntry at h2; omega⟩)
      (fun _ hi' ha => by
        rcases ha with ⟨h1, _⟩ | ⟨h1, h2⟩
        · unfold ScaleMem.aextPtr ScaleCfg.offAext at h1; omega
        · have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
          have hd_os := ctx.hm.hdisj_os; unfold ScaleMem.outEntry ScaleCfg.scratchWords at *; rcases hd_os with h | h <;> omega)
      (fun _ hj ha => by
        rcases ha with ⟨h1, _⟩ | ⟨h1, h2⟩
        · unfold ScaleMem.hextPtr ScaleMem.aextPtr ScaleCfg.offHext ScaleCfg.offAext at *; omega
        · have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
          have hd_os := ctx.hm.hdisj_os; unfold ScaleMem.hextPtr ScaleMem.outEntry ScaleCfg.offHext ScaleCfg.scratchWords at *; rcases hd_os with h | h <;> omega)
      (fun r hr => (hrf r).trans ((hrf1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hcs_e7 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))
  have hout_u : getU sf (m.outEntry c i) c.L_u0 = getU s0 m.H_ptr c.L_Z * a * 2 ^ (64 * (c.L_res - c.w_sqrt)) := by
    rw [getU_split_at sf (m.outEntry c i) c.L_u0 (c.L_res - c.w_sqrt) (by unfold ScaleCfg.L_u0; omega)]
    have hlo0 : getU sf (m.outEntry c i) (c.L_res - c.w_sqrt) = 0 :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmf1]).trans
        ((hme7.getU_eq (by have := hout_i.lt_pow64; unfold ScaleCfg.L_u0 at *; omega) (Or.inl le_rfl)).trans
          ((getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme6_d9]).trans hzero_d9))
    have hprod_lt : getU s0 m.H_ptr c.L_Z * a < 2 ^ (64 * (c.L_Z + c.w_sqrt) - 1) := by
      rw [show 2 ^ (64 * (c.L_Z + c.w_sqrt) - 1) = 2 ^ (64 * c.L_Z - 1) * 2 ^ (64 * c.w_sqrt) by rw [← Nat.pow_add]; congr 1; omega]
      exact (Nat.mul_le_mul_left _ ha_le).trans_lt (Nat.mul_lt_mul_of_pos_right hH_lt (by positivity))
    have hprod_trunc : getU c6 (m.prodPtr c) (c.L_Z + c.w_sqrt) = getU s0 m.H_ptr c.L_Z * a := by
      have hsp2 := getU_split_at c6 (m.prodPtr c) (2 * c.L_mul) (c.L_Z + c.w_sqrt) (by unfold ScaleCfg.L_mul ScaleCfg.L_sq; omega)
      rw [hprod_c6] at hsp2
      have hpow_lt : 2 ^ (64 * (c.L_Z + c.w_sqrt) - 1) < 2 ^ (64 * (c.L_Z + c.w_sqrt)) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hhi0 : getU c6 (m.prodPtr c + 8 * (c.L_Z + c.w_sqrt)) (2 * c.L_mul - (c.L_Z + c.w_sqrt)) = 0 := by
        by_contra hne; have := Nat.le_mul_of_pos_left (2 ^ (64 * (c.L_Z + c.w_sqrt))) (Nat.pos_of_ne_zero hne); omega
      rw [hhi0, Nat.zero_mul, Nat.add_zero] at hsp2; exact hsp2.symm
    have hhi : getU sf (m.outEntry c i + 8 * (c.L_res - c.w_sqrt)) (c.L_u0 - (c.L_res - c.w_sqrt)) = getU s0 m.H_ptr c.L_Z * a := by
      rw [show c.L_u0 - (c.L_res - c.w_sqrt) = c.L_Z + c.w_sqrt by unfold ScaleCfg.L_u0; omega]
      refine (getU_congr_ptr fun j hj => ?_).trans hprod_trunc
      exact ((by unfold rdW MachineState.getMem; rw [hmf, hmf1] : rdW sf _ = rdW e7 _).trans (hcpy_e7 j hj)).trans
        ((by unfold rdW MachineState.getMem; rw [hme6_d9] : rdW e6 _ = rdW d9 _).trans
          (hmd9.rdW_eq (by have := hprod_pref.lt_pow64; omega) (by
            have h1' : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1'
            have hsq_eq : c.L_sq = c.w_sqrt + 1 := rfl
            have hd_os := ctx.hm.hdisj_os
            unfold ScaleMem.outEntry ScaleMem.prodPtr ScaleCfg.offProd ScaleCfg.L_u0 ScaleCfg.scratchWords at *
            unfold ScaleCfg.L_mul at *
            rcases hd_os with h | h <;> [right; left] <;> omega)))
    rw [hlo0, hhi, Nat.zero_add]
  have hout_s : getS sf (m.outEntry c i) c.L_u0 = ((getU s0 m.H_ptr c.L_Z * a * 2 ^ (64 * (c.L_res - c.w_sqrt)) : Nat) : Int) := by
    unfold getS; rw [hout_u]
    have hlt_s : getU s0 m.H_ptr c.L_Z * a * 2 ^ (64 * (c.L_res - c.w_sqrt)) < 2 ^ (64 * c.L_u0 - 1) := by
      rw [show 2 ^ (64 * c.L_u0 - 1) = 2 ^ (64 * c.L_Z - 1) * 2 ^ (64 * c.w_sqrt) * 2 ^ (64 * (c.L_res - c.w_sqrt)) by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; unfold ScaleCfg.L_u0; omega]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mul_le_mul_left _ ha_le) (Nat.mul_lt_mul_of_pos_right hH_lt (by positivity))) (by positivity)
    simp only [hlt_s, ↓reduceIte]
  have re1_6 := (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6)
  have hrun := (((rc6_all.thenDo rd9_all).thenDo (GuardedRunsLe.of_exact re1_6)).thenDo re7).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rsf))
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf, inv', (hrf .x24).trans hx24_f1, hme_all, hout_s⟩

-- =====================================================================
-- Section 4: Master Relocatable Spec for `dualScalePrepCode` (366 instrs)
-- =====================================================================

/-- **Master Relocatable Spec for `dualScalePrepCode` (366 instructions):**
Computes the exact fixed-point diagonal scales `d_tilde[i]` (`L_u0 = L_Z + L_res` signed limbs,
directly readable by `Compressor.Primal.CompRound.compRoundTriCode`) for BOTH:
- **Mode A (`c.modeB = 0`)**: `N_i = D_cap[i]`, `M_i = D_max`, so `d_real i ≈ H * sqrt(D_cap[i] / D_max)`,
- **Mode B (`c.modeB = 1`)**: `N_i = D_min`, `M_i = D_cap[k - 1 - i]`, so `d_real i ≈ H * sqrt(D_min / D_cap[k - 1 - i])`.
Preserves ALL `IsCalleeSaved` (`ra, s0..s11`), touches ONLY `m.ModRange c`, and proves the exact
unconditional relative error bound `|d_real i / (H * sqrt(N_i / M_i)) - 1| ≤ sqrt(M_i / N_i) / 2^(64*w_sqrt)`. -/
theorem dualScalePrep_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : ScaleCfg} {m : ScaleMem} {s0 : State}
    (hslice : SliceAt image base dualScalePrepCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualScalePrepCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hH_pos : 0 < getU s0 m.H_ptr c.L_Z) (hH_lt : getU s0 m.H_ptr c.L_Z < 2 ^ (64 * c.L_Z - 1))
    (hD_pos : ∀ i < c.k, 0 < getU s0 (m.dEntry c i) c.L_D)
    (hdref_pos : 0 < getU s0 m.d_ref_ptr c.L_D)
    (hNM : ∀ i < c.k,
      (c.modeB = 0 → getU s0 (m.dEntry c i) c.L_D ≤ getU s0 m.d_ref_ptr c.L_D) ∧
      (c.modeB = 1 → getU s0 m.d_ref_ptr c.L_D ≤ getU s0 (m.dEntry c (c.k - 1 - i)) c.L_D)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (scaleTotalCyc c) (scaleTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getS sf (m.outEntry c i) c.L_u0 = (scaleEntryVal c m s0 i : Int)) ∧
      (∀ i < c.k,
        let N : Nat := if c.modeB = 0 then getU s0 (m.dEntry c i) c.L_D else getU s0 m.d_ref_ptr c.L_D
        let M : Nat := if c.modeB = 0 then getU s0 m.d_ref_ptr c.L_D else getU s0 (m.dEntry c (c.k - 1 - i)) c.L_D
        let d_real : ℝ := (getS sf (m.outEntry c i) c.L_u0 : ℝ) / (2 : ℝ) ^ (64 * c.L_res)
        let d_ideal : ℝ := (getU s0 m.H_ptr c.L_Z : ℝ) * Real.sqrt ((N : ℝ) / (M : ℝ))
        d_real ≤ d_ideal ∧
        |d_real / d_ideal - 1| ≤ Real.sqrt ((M : ℝ) / (N : ℝ)) / (2 : ℝ) ^ (64 * c.w_sqrt)) := by
  have ctx : ScaleCtx regions image base c m s0 :=
    ⟨hslice, hc, hm, hdesc, by rw [dualScalePrepCode_length] at hbase; exact hbase⟩
  obtain ⟨p0, rp0, hpp0, inv0, hx24_0⟩ := dualScale_prologue ctx hpc hx10
  let LoopInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 56) ∧ ScaleInv c m s0 st ∧ st.getReg .x24 = BitVec.ofNat 64 i ∧
    (∀ q < i, getS st (m.outEntry c q) c.L_u0 = (scaleEntryVal c m s0 q : Int))
  have hL0 : LoopInv 0 p0 := ⟨hpp0, inv0, hx24_0, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
  have hLStep : ∀ i st, i < c.k → LoopInv i st →
      ∃ st', GuardedRunsLe regions image st st' (scaleIterCyc c) (scaleIterCyc c) ∧ True ∧ LoopInv (i + 1) st' := by
    intro i st hi ⟨hpc_i, inv_i, hx24_i, hdone_i⟩
    obtain ⟨s1, r1, hp1, hm1, inv1, hx24_1, hx25_1, hx26_1⟩ :=
      dualScale_select_step ctx inv_i hi hpc_i hx24_i
    set numSrc := if c.modeB = 0 then m.dEntry c i else m.d_ref_ptr
    set denSrc := if c.modeB = 0 then m.d_ref_ptr else m.dEntry c (c.k - 1 - i)
    have hD_buf : ∀ j < c.k, BufOk regions image (m.dEntry c j) c.L_D false := fun j hj => by
      have h1 : (j + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hj; rw [Nat.succ_mul] at h1
      exact hm.hD.sub (off := j * c.L_D) (by omega)
    have hD_disj : ∀ j < c.k, m.scratch_ptr + 8 * c.scratchWords ≤ m.dEntry c j ∨ m.dEntry c j + 8 * c.L_D ≤ m.scratch_ptr := fun j hj => by
      have h1 : (j + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hj; rw [Nat.succ_mul] at h1
      rcases hm.hdisj_sD with h | h <;> [left; right] <;> unfold ScaleMem.dEntry at * <;> omega
    have hD_eq : ∀ j < c.k, ∀ w < c.L_D, rdW s1 (m.dEntry c j + 8 * w) = rdW s0 (m.dEntry c j + 8 * w) := fun j hj w hw =>
      inv1.hmod.rdW_eq (by have := (hD_buf j hj).lt_pow64; omega) (by
        have h1' : (j + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right c.L_D hj; rw [Nat.succ_mul] at h1'
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hm.hdisj_oD with h | h <;> unfold ScaleMem.dEntry at * <;> omega
        · rcases hm.hdisj_sD with h | h <;> unfold ScaleMem.dEntry at * <;> omega)
    have hdref_eq : ∀ w < c.L_D, rdW s1 (m.d_ref_ptr + 8 * w) = rdW s0 (m.d_ref_ptr + 8 * w) := fun w hw =>
      inv1.hmod.rdW_eq (by have := hm.hdref.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hm.hdisj_or with h | h <;> omega
        · rcases hm.hdisj_sr with h | h <;> omega)
    have hnumBuf : BufOk regions image numSrc c.L_D false := by
      dsimp [numSrc]; split_ifs; exact hD_buf i hi; exact hm.hdref
    have hdenBuf : BufOk regions image denSrc c.L_D false := by
      dsimp [denSrc]; split_ifs; exact hm.hdref; exact hD_buf (c.k - 1 - i) (by omega)
    have hnumDisj : m.scratch_ptr + 8 * c.scratchWords ≤ numSrc ∨ numSrc + 8 * c.L_D ≤ m.scratch_ptr := by
      dsimp [numSrc]; split_ifs; exact hD_disj i hi; exact hm.hdisj_sr
    have hdenDisj : m.scratch_ptr + 8 * c.scratchWords ≤ denSrc ∨ denSrc + 8 * c.L_D ≤ m.scratch_ptr := by
      dsimp [denSrc]; split_ifs; exact hm.hdisj_sr; exact hD_disj (c.k - 1 - i) (by omega)
    have hnumEq : ∀ w < c.L_D, rdW s1 (numSrc + 8 * w) = rdW s0 (numSrc + 8 * w) := by
      dsimp [numSrc]; split_ifs; exact hD_eq i hi; exact hdref_eq
    have hdenEq : ∀ w < c.L_D, rdW s1 (denSrc + 8 * w) = rdW s0 (denSrc + 8 * w) := by
      dsimp [denSrc]; split_ifs; exact hdref_eq; exact hD_eq (c.k - 1 - i) (by omega)
    have hNM_i : getU s0 numSrc c.L_D ≤ getU s0 denSrc c.L_D := by
      rcases hc.hmode with h0 | h1
      · dsimp [numSrc, denSrc]; simp only [h0, ↓reduceIte]; exact (hNM i hi).1 h0
      · dsimp [numSrc, denSrc]; simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (hNM i hi).2 h1
    have hMpos_i : 0 < getU s0 denSrc c.L_D := by
      dsimp [denSrc]; split_ifs; exact hdref_pos; exact hD_pos (c.k - 1 - i) (by omega)
    have hNpos_i : 0 < getU s0 numSrc c.L_D := by
      dsimp [numSrc]; split_ifs; exact hD_pos i hi; exact hdref_pos
    obtain ⟨s2, r2, hp2, inv2, hx24_2, hme2, halpha2⟩ :=
      dualScale_divIsqrt_step ctx inv1 hnumBuf hdenBuf hnumDisj hdenDisj hnumEq hdenEq hNM_i hMpos_i hp1 hx24_1 hx25_1 hx26_1
    have ha_le : Nat.sqrt ((2 ^ (128 * c.w_sqrt) * getU s0 numSrc c.L_D) / getU s0 denSrc c.L_D) ≤ 2 ^ (64 * c.w_sqrt) :=
      (isqrt_ratio_rel_err hNpos_i hNM_i).1
    obtain ⟨s3, r3, hp3, inv3, hx24_3, hme3, hout3⟩ :=
      dualScale_mulStore_step ctx inv2 hi ha_le hH_lt hp2 hx24_2 halpha2
    have hrun := (r1.thenDo r2).thenDo r3
    refine ⟨s3, hrun.mono (by unfold scaleIterCyc; omega) (by unfold scaleIterCyc; omega), trivial, hp3, inv3, hx24_3, ?_⟩
    intro q hq
    by_cases hqi : q = i
    · subst hqi
      refine hout3.trans ?_
      unfold scaleEntryVal; dsimp only [numSrc, denSrc]
      rcases hc.hmode with h0 | h1
      · simp only [h0, ↓reduceIte]
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    · have hqlt : q < i := by omega
      have hq_buf : (q + 1) * c.L_u0 ≤ i * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hqlt
      rw [Nat.succ_mul] at hq_buf
      have hq_lt_k : (q + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega)
      rw [Nat.succ_mul] at hq_lt_k
      have h32 : getS s3 (m.outEntry c q) c.L_u0 = getS s2 (m.outEntry c q) c.L_u0 :=
        hme3.getS_eq (by have := hm.hout.lt_pow64; unfold ScaleMem.outEntry; omega) fun w hw ha => by
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hm.hdisj_os with h | h <;> unfold ScaleMem.outEntry ScaleMem.aextPtr ScaleCfg.offAext at * <;> omega
          · unfold ScaleMem.outEntry at *; omega
      have h21 : getS s2 (m.outEntry c q) c.L_u0 = getS s1 (m.outEntry c q) c.L_u0 :=
        hme2.getS_eq (by have := hm.hout.lt_pow64; unfold ScaleMem.outEntry; omega) fun w hw ⟨h1, h2⟩ => by
          rcases hm.hdisj_os with h | h <;> unfold ScaleMem.outEntry ScaleMem.numPtr ScaleMem.hextPtr ScaleCfg.offNum ScaleCfg.offHext ScaleCfg.scratchWords at * <;> omega
      have h10 : getS s1 (m.outEntry c q) c.L_u0 = getS st (m.outEntry c q) c.L_u0 :=
        getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm1]
      exact h32.trans (h21.trans (h10.trans (hdone_i q hqlt)))
  obtain ⟨p1, rloop, _, hpp1, inv1, hx24_1, hdone1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hLStep hL0
  have hge_k : (p1.getReg .x18).toNat ≤ (p1.getReg .x24).toNat := by rw [hx24_1, inv1.hs2]
  have hpp1' : p1.pc = pcAt (base + 56 + 0) := hpp1
  obtain ⟨p2, rp2, hpp2, hmp2, hrp2⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice ctx.sl_sel (k := 0) (by decide) hpp1') hpp1' hge_k
      (sci_pcAt_br base (by omega) (by decide) (by decide))
  have inv2 := inv1.preserve (scr_lt_pow64 hm) (MemExcept.of_mem_eq hmp2 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun _ _ h => h) (fun r _ => hrp2 r)
  obtain ⟨sf, rsf, hpf, hmf, hcsf⟩ := dualScale_epilogue ctx inv2 hret hra hpp2
  have hmf_p1 : sf.mem = p1.mem := hmf.trans hmp2
  have hrun := ((rp0.thenDo rloop).thenDo (GuardedRunsLe.of_exact rp2)).thenDo rsf
  have hout_sf : ∀ i < c.k, getS sf (m.outEntry c i) c.L_u0 = (scaleEntryVal c m s0 i : Int) := fun i hi =>
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_p1]).trans (hdone1 i hi)
  refine ⟨sf, hrun.mono (by unfold scaleTotalCyc; omega) (by unfold scaleTotalCyc; omega),
    hpf, hcsf, inv2.hmod.trans (MemExcept.of_mem_eq hmf _), hout_sf, ?_⟩
  intro i hi
  dsimp only
  set N : Nat := if c.modeB = 0 then getU s0 (m.dEntry c i) c.L_D else getU s0 m.d_ref_ptr c.L_D
  set M : Nat := if c.modeB = 0 then getU s0 m.d_ref_ptr c.L_D else getU s0 (m.dEntry c (c.k - 1 - i)) c.L_D
  have hNpos : 0 < N := by dsimp [N]; split_ifs; exact hD_pos i hi; exact hdref_pos
  have hNM_i : N ≤ M := by
    rcases hc.hmode with h0 | h1
    · dsimp [N, M]; simp only [h0, ↓reduceIte]; exact (hNM i hi).1 h0
    · dsimp [N, M]; simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (hNM i hi).2 h1
  have ⟨_, _, hhi, hrel⟩ := isqrt_ratio_rel_err (w := c.w_sqrt) hNpos hNM_i
  set a := Nat.sqrt ((2 ^ (128 * c.w_sqrt) * N) / M)
  have hHR : (0 : ℝ) < (getU s0 m.H_ptr c.L_Z : ℝ) := Nat.cast_pos.mpr hH_pos
  have hpow_split : (2 : ℝ) ^ (64 * c.L_res) = (2 : ℝ) ^ (64 * c.w_sqrt) * (2 : ℝ) ^ (64 * (c.L_res - c.w_sqrt)) := by
    rw [← pow_add]; congr 1; have := hc.hw_le; omega
  have hd_eq : (getS sf (m.outEntry c i) c.L_u0 : ℝ) / (2 : ℝ) ^ (64 * c.L_res) =
      (getU s0 m.H_ptr c.L_Z : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (64 * c.w_sqrt)) := by
    rw [hout_sf i hi, scaleEntryVal]
    rw [show (if c.modeB = 0 then getU s0 (m.dEntry c i) c.L_D else getU s0 m.d_ref_ptr c.L_D) = N from rfl,
        show (if c.modeB = 0 then getU s0 m.d_ref_ptr c.L_D else getU s0 (m.dEntry c (c.k - 1 - i)) c.L_D) = M from rfl]
    push_cast
    rw [hpow_split]
    have hp1 : (2 : ℝ) ^ (64 * c.w_sqrt) ≠ 0 := by positivity
    have hp2 : (2 : ℝ) ^ (64 * (c.L_res - c.w_sqrt)) ≠ 0 := by positivity
    field_simp [hp1, hp2]; rfl
  rw [hd_eq]
  constructor
  · exact mul_le_mul_of_nonneg_left hhi hHR.le
  · have hdiv_eq : ((getU s0 m.H_ptr c.L_Z : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (64 * c.w_sqrt))) /
        ((getU s0 m.H_ptr c.L_Z : ℝ) * Real.sqrt ((N : ℝ) / (M : ℝ))) =
        ((a : ℝ) / (2 : ℝ) ^ (64 * c.w_sqrt)) / Real.sqrt ((N : ℝ) / (M : ℝ)) :=
      mul_div_mul_left _ _ hHR.ne'
    rw [hdiv_eq]; exact hrel

end Compressor.Dual
