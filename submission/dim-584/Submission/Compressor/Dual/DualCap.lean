import Submission.Compressor.Dual.Layout

/-!
# Relocatable RV64IM Dual Diagonal Capping (`Compressor.Dual.DualCap`)

Self-contained relocatable RV64IM multi-limb unsigned clamp `R[i] := min(R[i], tau)` (28 instrs)
implementing Dual Diagonal Capping (`d_i = min(1, tau / r_i)`) and proving exact correspondence
with `Compressor.Dual.capDiag`, `dualCapMatrix`, `dualCap_norm_soundness`, and
`dualCap_worst_case_covolume`.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: `dualCapClampCode` (28 instrs)
-- =====================================================================

/-- Relocatable self-contained multi-limb unsigned clamp `R[i] := min(R[i], tau)` (28 instrs).
Args: `x10 = R_ptr` (`k * L` limbs), `x11 = tau_ptr` (`L` limbs), `x12 = k`, `x13 = L`.
Modifies ONLY `MemOnlyIn s s' R_ptr (R_ptr + 8 * (k * L))`, preserves `IsCalleeSaved`. -/
def dualCapClampCode : List Instruction :=
  [ .base (.ADDI .x14 .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.ADDI .x15 .x10 (0 : BitVec 12))          -- 1:  cur = R_ptr
  , .base (.SLLI .x16 .x13 (3 : BitVec 6))           -- 2:  stride = 8 * L
  , .base (.BGEU .x14 .x12 (relBranchOff 3 27))      -- 3:  if i >= k goto 27 (ret)
  , .base (.ADDI .x5  .x13 (0 : BitVec 12))          -- 4:  m = L
  , .base (.BEQ  .x5  .x0  (relBranchOff 5 24))      -- 5:  if m == 0 goto 24 (equal -> keep)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 6:  m--
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 7:  8 * m
  , .base (.ADD  .x7  .x15 .x6)                      -- 8:  cur + 8*m
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 9:  a = cur[m]
  , .base (.ADD  .x7  .x11 .x6)                      -- 10: tau + 8*m
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 11: b = tau[m]
  , .base (.BLTU .x28 .x29 (relBranchOff 12 24))     -- 12: if a < b goto 24 (cur < tau -> keep)
  , .base (.BLTU .x29 .x28 (relBranchOff 13 15))     -- 13: if b < a goto 15 (cur > tau -> clamp)
  , .base (.JAL  .x0  (relJalOff 14 5))              -- 14: goto 5
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 15: m = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 16 24))     -- 16: if m >= L goto 24
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 17: 8 * m
  , .base (.ADD  .x7  .x11 .x6)                      -- 18: tau + 8*m
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 19: b = tau[m]
  , .base (.ADD  .x7  .x15 .x6)                      -- 20: cur + 8*m
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 21: cur[m] = b
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 22: m++
  , .base (.JAL  .x0  (relJalOff 23 16))             -- 23: goto 16
  , .base (.ADD  .x15 .x15 .x16)                     -- 24: cur += stride
  , .base (.ADDI .x14 .x14 (1 : BitVec 12))          -- 25: i++
  , .base (.JAL  .x0  (relJalOff 26 3))              -- 26: goto 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 27: ret
  ]

theorem dualCapClampCode_encodable : dualCapClampCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 2: Inner Compare & Copy Sub-Loops
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem dualCapClamp_cmp_loop {regions : MemoryRegions} {image : Image}
    {base cur tau L : Nat} {s : State}
    (hslice : SliceAt image base dualCapClampCode)
    (hcur : BufOk regions image cur L false) (htau : BufOk regions image tau L false)
    (hL : L < 2 ^ 61)
    (hpc : s.pc = pcAt (base + 4))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 tau)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 cur) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (11 + 10 * L) (11 + 10 * L) ∧
      s'.pc = pcAt (base + (if getU s tau L < getU s cur L then 15 else 24)) ∧
      s'.mem = s.mem ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc) hpc (by decide)
  let Inv : Nat → State → Prop := fun m st =>
    m ≤ L ∧
    st.pc = pcAt (base + 5) ∧ st.mem = s.mem ∧
    st.getReg .x5 = BitVec.ofNat 64 m ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, m ≤ j → j < L → rdW s (cur + 8 * j) = rdW s (tau + 8 * j))
  let Post : State → Prop := fun st =>
    st.pc = pcAt (base + (if getU s tau L < getU s cur L then 15 else 24)) ∧
    st.mem = s.mem ∧ (∀ r, IsNotTemp r → st.getReg r = s.getReg r)
  have h0 : Inv L s1 := ⟨le_rfl, hpc1, hm1, hx5_1.trans hx13, fun r hr => hr1 r hr.1,
    fun _ hj1 hj2 => by omega⟩
  have hzero : ∀ st, Inv 0 st → ∃ sf, GuardedRunsLe regions image st sf 10 10 ∧ True ∧ Post sf := by
    intro st ⟨_, hpc_z, hm_z, hx5_z, hreg_z, heq_all⟩
    have hgetU_eq : getU s cur L = getU s tau L := by
      unfold getU
      exact Finset.sum_congr rfl fun j hj => by rw [heq_all j (Nat.zero_le j) (Finset.mem_range.mp hj)]
    have hnotlt : ¬(getU s tau L < getU s cur L) := by omega
    have heq0 : st.getReg .x5 = st.getReg .x0 := by rw [hx5_z, getReg_x0]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc_z) hpc_z heq0
        (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega), trivial,
      by simp only [hnotlt, ↓reduceIte]; exact hpcf, hmf.trans hm_z, fun r hr => (hrf r).trans (hreg_z r hr)⟩
  have hstep : ∀ k st, Inv (k + 1) st →
      (∃ sf, GuardedRunsLe regions image st sf 10 10 ∧ True ∧ Post sf) ∨
      (∃ st', GuardedRunsLe regions image st st' 10 10 ∧ True ∧ Inv k st') := by
    intro k st ⟨hkL, hpc_k, hm_k, hx5_k, hreg_k, hhi_eq⟩
    have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
      rw [hx5_k, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc_k) hpc_k hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct1) hpct1 (by decide)
    have hx5_v : t2.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hx5_2, hrt1 .x5, hx5_k, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct3) hpct3 (by decide)
    have haddr_c : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (cur + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x15 (by decide), hrt2 .x15 (by decide),
          hrt1 .x15, hreg_k .x15 (by decide), hx15, hx6_3, hx5_v, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct4)
        hpct4 hcur (by omega) haddr_c (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct5) hpct5 (by decide)
    have haddr_t : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (tau + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_6, hrt5 .x11 (by decide), hrt4 .x11 (by decide),
          hrt3 .x11 (by decide), hrt2 .x11 (by decide), hrt1 .x11, hreg_k .x11 (by decide), hx11,
          hrt5 .x6 (by decide), hrt4 .x6 (by decide), hx6_3, hx5_v, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct6)
        hpct6 htau (by omega) haddr_t (by decide)
    have hm_t7 : t7.mem = s.mem :=
      hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))))))
    have ha_eq : t7.getReg .x28 = rdW s (cur + 8 * k) := by
      rw [hrt7 .x28 (by decide), hrt6 .x28 (by decide), hx28_5]
      unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1, hm_k]
    have hb_eq : t7.getReg .x29 = rdW s (tau + 8 * k) := by
      rw [hx29_7]; unfold rdW MachineState.getMem; rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hm_k]
    have hreg_t7 : ∀ r, IsNotTemp r → t7.getReg r = s.getReg r := fun r hr =>
      (hrt7 r hr.2.2.2.2.1).trans ((hrt6 r hr.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
        ((hrt4 r hr.2.2.1).trans ((hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans ((hrt1 r).trans (hreg_k r hr)))))))
    have r1_7 := ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7)
    have hsplit_c := getU_split_at s cur L (k + 1) (by omega)
    have hsplit_t := getU_split_at s tau L (k + 1) (by omega)
    have htail_eq : getU s (cur + 8 * (k + 1)) (L - (k + 1)) = getU s (tau + 8 * (k + 1)) (L - (k + 1)) := by
      unfold getU; refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < L - (k + 1) := Finset.mem_range.mp hj
      rw [show cur + 8 * (k + 1) + 8 * j = cur + 8 * (k + 1 + j) by omega,
          show tau + 8 * (k + 1) + 8 * j = tau + 8 * (k + 1 + j) by omega,
          hhi_eq (k + 1 + j) (by omega) (by omega)]
    have hlow_c := getU_lt s cur k
    have hlow_t := getU_lt s tau k
    rcases lt_trichotomy (rdW s (cur + 8 * k)).toNat (rdW s (tau + 8 * k)).toNat with hlt | heq | hgt
    · left
      have hcond : (t7.getReg .x28).toNat < (t7.getReg .x29).toNat := by rw [ha_eq, hb_eq]; exact hlt
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct7) hpct7 hcond
          (pcAt_br base (by omega) (by decide) (by decide))
      have hnotlt : ¬(getU s tau L < getU s cur L) := by
        rw [hsplit_c, hsplit_t, htail_eq, getU_succ, getU_succ]
        have hpos_p : 0 < 2 ^ (64 * k) := by positivity
        nlinarith
      exact ⟨t8, (GuardedRunsLe.of_exact (r1_7.thenDo rt8)).mono (by omega) (by omega), trivial,
        by simp only [hnotlt, ↓reduceIte]; exact hpct8, hmt8.trans hm_t7,
        fun r hr => (hrt8 r).trans (hreg_t7 r hr)⟩
    · right
      have hge1 : (t7.getReg .x29).toNat ≤ (t7.getReg .x28).toNat := by rw [ha_eq, hb_eq]; omega
      have hge2 : (t7.getReg .x28).toNat ≤ (t7.getReg .x29).toNat := by rw [ha_eq, hb_eq]; omega
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct7) hpct7 hge1
      obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct8) hpct8
          (by rw [hrt8 .x28, hrt8 .x29]; exact hge2)
      obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct9) hpct9
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hx5_t10 : t10.getReg .x5 = BitVec.ofNat 64 k :=
        (hrt10 .x5).trans ((hrt9 .x5).trans ((hrt8 .x5).trans ((hrt7 .x5 (by decide)).trans
          ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
            ((hrt3 .x5 (by decide)).trans hx5_v)))))))
      exact ⟨t10, (GuardedRunsLe.of_exact (((r1_7.thenDo rt8).thenDo rt9).thenDo rt10)).mono (by omega) (by omega),
        trivial, by omega, hpct10, hmt10.trans (hmt9.trans (hmt8.trans hm_t7)), hx5_t10,
        fun r hr => (hrt10 r).trans ((hrt9 r).trans ((hrt8 r).trans (hreg_t7 r hr))),
        fun j hj1 hj2 => by
          rcases eq_or_lt_of_le hj1 with rfl | hgtj
          · exact BitVec.eq_of_toNat_eq heq
          · exact hhi_eq j (by omega) hj2⟩
    · left
      have hge1 : (t7.getReg .x29).toNat ≤ (t7.getReg .x28).toNat := by rw [ha_eq, hb_eq]; omega
      have hlt2 : (t7.getReg .x29).toNat < (t7.getReg .x28).toNat := by rw [ha_eq, hb_eq]; exact hgt
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct7) hpct7 hge1
      obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct8) hpct8
          (by rw [hrt8 .x28, hrt8 .x29]; exact hlt2) (pcAt_br base (by omega) (by decide) (by decide))
      have hlt_u : getU s tau L < getU s cur L := by
        rw [hsplit_c, hsplit_t, htail_eq, getU_succ, getU_succ]
        have hpos_p : 0 < 2 ^ (64 * k) := by positivity
        nlinarith
      exact ⟨t9, (GuardedRunsLe.of_exact ((r1_7.thenDo rt8).thenDo rt9)).mono (by omega) (by omega), trivial,
        by simp only [hlt_u, ↓reduceIte]; exact hpct9, hmt9.trans (hmt8.trans hm_t7),
        fun r hr => (hrt9 r).trans ((hrt8 r).trans (hreg_t7 r hr))⟩
  obtain ⟨sf, rf, _, hpcf, hmf, hregf⟩ :=
    GuardedRunsLe.loop_while (R := fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (stExit := 10) (cyExit := 10) (stStep := 10) (cyStep := 10) hzero hstep L s1 h0
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by omega), hpcf, hmf, hregf⟩

private theorem dualCapClamp_copy_loop {regions : MemoryRegions} {image : Image}
    {base cur tau L : Nat} {s : State}
    (hslice : SliceAt image base dualCapClampCode)
    (hcur : BufOk regions image cur L true) (htau : BufOk regions image tau L false)
    (hdisj : cur + 8 * L ≤ tau ∨ tau + 8 * L ≤ cur)
    (hL : L < 2 ^ 61)
    (hpc : s.pc = pcAt (base + 15))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 tau)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 cur) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (2 + 8 * L) (2 + 8 * L) ∧
      s'.pc = pcAt (base + 24) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' cur (cur + 8 * L) ∧
      getU s' cur L = getU s tau L := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun m st =>
    st.pc = pcAt (base + 16) ∧
    st.getReg .x5 = BitVec.ofNat 64 m ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < m → rdW st (cur + 8 * j) = rdW s (tau + 8 * j)) ∧
    (∀ j, j < L → rdW st (tau + 8 * j) = rdW s (tau + 8 * j))
  have h0 : Inv 0 s1 := ⟨hpc1, hx5_1, fun r hr => hr1 r hr.1,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun j _ => by unfold rdW MachineState.getMem; rw [hm1]⟩
  have hstep : ∀ m st, m < L → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 8 8 ∧
        MemOnlyIn st st' cur (cur + 8 * L) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨hpc_m, hx5_m, hreg_m, hdone_m, htau_m⟩
    have hlt_m : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
      rw [hx5_m, hreg_m .x13 (by decide), hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hm
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc_m) hpc_m hlt_m
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct2) hpct2 (by decide)
    have haddr_t : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (tau + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x11 (by decide), hrt1 .x11,
          hreg_m .x11 (by decide), hx11, hx6_2, hrt1 .x5, hx5_m, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct3)
        hpct3 htau hm haddr_t (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct4) hpct4 (by decide)
    have haddr_c : t5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (cur + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx7_5, hrt4 .x15 (by decide), hrt3 .x15 (by decide),
          hrt2 .x15 (by decide), hrt1 .x15, hreg_m .x15 (by decide), hx15,
          hrt4 .x6 (by decide), hrt3 .x6 (by decide), hx6_2, hrt1 .x5, hx5_m, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t6, rt6, hpct6, hwr6, hfr6, hrt6⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct5)
        hpct5 hcur hm haddr_c
    obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct6)
        hpct6 (by decide) ((hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
          ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5_m)))))) (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct7) hpct7
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem : MemOnlyIn st t8 cur (cur + 8 * L) := fun a ha hdisj_a => by
      rw [show rdW t8 a = rdW t6 a by unfold rdW MachineState.getMem; rw [hmt8, hmt7]]
      rw [hfr6 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
    have hval_m : rdW t8 (cur + 8 * m) = rdW s (tau + 8 * m) := by
      rw [show rdW t8 (cur + 8 * m) = rdW t6 (cur + 8 * m) by unfold rdW MachineState.getMem; rw [hmt8, hmt7],
          hwr6, hrt5 .x28 (by decide), hx28_4]
      rw [show rdW t3 (tau + 8 * m) = rdW st (tau + 8 * m) by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
      exact htau_m m hm
    refine ⟨t8, GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8),
      hmem, hpct8, (hrt8 .x5).trans hx5_7,
      fun r hr => (hrt8 r).trans ((hrt7 r hr.1).trans ((hrt6 r).trans ((hrt5 r hr.2.2.1).trans
        ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_m r hr)))))))),
      fun j hj => by
        by_cases hjm : j = m
        · subst hjm; exact hval_m
        · rw [show rdW t8 (cur + 8 * j) = rdW t6 (cur + 8 * j) by unfold rdW MachineState.getMem; rw [hmt8, hmt7],
              hfr6 (cur + 8 * j) (by have := hcur.lt_pow64; omega) (by omega),
              show rdW t5 (cur + 8 * j) = rdW st (cur + 8 * j) by unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
          exact hdone_m j (by omega),
      fun j hj => by
        rw [hmem (tau + 8 * j) (by have := htau.lt_pow64; omega) (by omega)]
        exact htau_m j hj⟩
  obtain ⟨s2, rloop, hmem_loop, hpc2, hx5_2, hreg2, hdone2, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b cur (cur + 8 * L))
      (fun st => MemOnlyIn.refl st cur (cur + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (s2.getReg .x13).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, hreg2 .x13 (by decide), hx13]
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc2) hpc2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
    hpc3, fun r hr => (hr3 r).trans (hreg2 r hr),
    ((MemOnlyIn.of_mem_eq hm1 cur (cur + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq hm3 cur (cur + 8 * L)),
    ?_⟩
  unfold getU
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show rdW s3 (cur + 8 * j) = rdW s2 (cur + 8 * j) by unfold rdW MachineState.getMem; rw [hm3],
      hdone2 j (Finset.mem_range.mp hj)]

-- =====================================================================
-- Section 3: Master `dualCapClamp_spec` & `dualCapMatrix` Correspondence
-- =====================================================================

/-- Master relocatable theorem for `dualCapClampCode` (28 instrs):
clamps `R[i] := min(R[i], tau)` in-place for all `i < k`. -/
theorem dualCapClamp_spec {regions : MemoryRegions} {image : Image}
    {base R_ptr tau_ptr k L ret : Nat} {s : State}
    (hslice : SliceAt image base dualCapClampCode)
    (hR : BufOk regions image R_ptr (k * L) true)
    (htau : BufOk regions image tau_ptr L false)
    (hdisj : R_ptr + 8 * (k * L) ≤ tau_ptr ∨ tau_ptr + 8 * L ≤ R_ptr)
    (hk : k < 2 ^ 32) (hL : L < 2 ^ 28)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 R_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 tau_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (5 + k * (17 + 18 * L)) (5 + k * (17 + 18 * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' R_ptr (R_ptr + 8 * (k * L)) ∧
      (∀ i, i < k → getU s' (R_ptr + 8 * L * i) L =
        min (getU s (R_ptr + 8 * L * i) L) (getU s tau_ptr L)) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx16_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  rw [sext12_zero] at hx14_1
  have hx16_v : s3.getReg .x16 = BitVec.ofNat 64 (8 * L) := by
    rw [hx16_3, hr2 .x13 (by decide), hr1 .x13 (by decide), hx13, slli3_eq_mul8 (by omega)]
  have hm3_eq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hcs3 : ∀ r, IsCalleeSaved r → s3.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 3) ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r) ∧
    st.getReg .x11 = BitVec.ofNat 64 tau_ptr ∧
    st.getReg .x12 = BitVec.ofNat 64 k ∧
    st.getReg .x13 = BitVec.ofNat 64 L ∧
    st.getReg .x14 = BitVec.ofNat 64 i ∧
    st.getReg .x15 = BitVec.ofNat 64 (R_ptr + 8 * L * i) ∧
    st.getReg .x16 = BitVec.ofNat 64 (8 * L) ∧
    (∀ j, j < i → getU st (R_ptr + 8 * L * j) L =
      min (getU s (R_ptr + 8 * L * j) L) (getU s tau_ptr L)) ∧
    (∀ j, i ≤ j → j < k → getU st (R_ptr + 8 * L * j) L = getU s (R_ptr + 8 * L * j) L) ∧
    getU st tau_ptr L = getU s tau_ptr L ∧
    (∀ m, m < L → rdW st (tau_ptr + 8 * m) = rdW s (tau_ptr + 8 * m))
  have h0 : Inv 0 s3 := ⟨hpc3, hcs3,
    (hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)),
    (hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)),
    (hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)),
    (hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans hx14_1),
    by rw [hr3 .x15 (by decide), hx15_2, hr1 .x10 (by decide), hx10, Nat.mul_zero, Nat.add_zero],
    hx16_v, fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun j _ _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm3_eq],
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm3_eq],
    fun _ _ => by unfold rdW MachineState.getMem; rw [hm3_eq]⟩
  have hstep : ∀ i st, i < k → Inv i st →
      ∃ st', GuardedRunsLe regions image st st' (17 + 18 * L) (17 + 18 * L) ∧
        MemOnlyIn st st' R_ptr (R_ptr + 8 * (k * L)) ∧ Inv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hcs_i, hx11_i, hx12_i, hx13_i, hx14_i, hx15_i, hx16_i, hdone_i, hrem_i, htau_u, htau_w⟩
    have hlt_ik : (st.getReg .x14).toNat < (st.getReg .x12).toNat := by
      rw [hx14_i, hx12_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_i) hpc_i hlt_ik
    set cur := R_ptr + 8 * L * i
    have hcur_off : cur = R_ptr + 8 * (i * L) := by dsimp only [cur]; ring
    have hcur_w : BufOk regions image cur L true := by
      rw [hcur_off]; exact hR.sub (by nlinarith)
    have hdisj_cur : cur + 8 * L ≤ tau_ptr ∨ tau_ptr + 8 * L ≤ cur := by
      have : cur + 8 * L ≤ R_ptr + 8 * (k * L) := by rw [hcur_off]; nlinarith
      omega
    obtain ⟨t2, rt2, hpct2, hmt2, hreg2⟩ :=
      dualCapClamp_cmp_loop hslice hcur_w.toRead htau (by omega) hpct1
        ((hrt1 .x11).trans hx11_i) ((hrt1 .x13).trans hx13_i) ((hrt1 .x15).trans hx15_i)
    have hm2_st : t2.mem = st.mem := hmt2.trans hmt1
    have hcur_eq : getU t1 cur L = getU s cur L :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt1]).trans (hrem_i i le_rfl hi)
    have htau_eq : getU t1 tau_ptr L = getU s tau_ptr L :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt1]).trans htau_u
    have hafter : ∃ t3, GuardedRunsLe regions image t2 t3 (2 + 8 * L) (2 + 8 * L) ∧
        t3.pc = pcAt (base + 24) ∧
        (∀ r, IsNotTemp r → t3.getReg r = st.getReg r) ∧
        MemOnlyIn st t3 cur (cur + 8 * L) ∧
        getU t3 cur L = min (getU s cur L) (getU s tau_ptr L) := by
      by_cases hcl : getU t1 tau_ptr L < getU t1 cur L
      · simp only [hcl, ↓reduceIte] at hpct2
        obtain ⟨t3, rt3, hpct3, hreg3, hmem3, hu3⟩ :=
          dualCapClamp_copy_loop hslice hcur_w htau hdisj_cur (by omega) hpct2
            ((hreg2 .x11 (by decide)).trans ((hrt1 .x11).trans hx11_i))
            ((hreg2 .x13 (by decide)).trans ((hrt1 .x13).trans hx13_i))
            ((hreg2 .x15 (by decide)).trans ((hrt1 .x15).trans hx15_i))
        have hmin_eq : min (getU s cur L) (getU s tau_ptr L) = getU s tau_ptr L := by
          rw [← hcur_eq, ← htau_eq]; exact Nat.min_eq_right (Nat.le_of_lt hcl)
        refine ⟨t3, rt3, hpct3, fun r hr => (hreg3 r hr).trans ((hreg2 r hr).trans (hrt1 r)),
          (MemOnlyIn.of_mem_eq hm2_st cur (cur + 8 * L)).trans hmem3, ?_⟩
        rw [hu3, hmin_eq]
        exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_st]).trans htau_u
      · simp only [hcl, ↓reduceIte] at hpct2
        have hmin_eq : min (getU s cur L) (getU s tau_ptr L) = getU s cur L := by
          rw [← hcur_eq, ← htau_eq]; exact Nat.min_eq_left (Nat.le_of_not_lt hcl)
        refine ⟨t2, (GuardedRunsLe.zero regions image t2).mono (by omega) (by omega), hpct2,
          fun r hr => (hreg2 r hr).trans (hrt1 r),
          MemOnlyIn.of_mem_eq hm2_st cur (cur + 8 * L), ?_⟩
        rw [hmin_eq]
        exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_st]).trans (hrem_i i le_rfl hi)
    obtain ⟨t3, rt3, hpct3, hreg3, hmem3, hu3⟩ := hafter
    obtain ⟨t4, rt4, hpct4, hmt4, hx15_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpct3) hpct3 (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx14_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct4)
        hpct4 (by decide) ((hrt4 .x14 (by decide)).trans ((hreg3 .x14 (by decide)).trans hx14_i)) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpct5) hpct5
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem_all : MemOnlyIn st t6 R_ptr (R_ptr + 8 * (k * L)) :=
      (hmem3.trans (MemOnlyIn.of_mem_eq (hmt6.trans (hmt5.trans hmt4)) cur (cur + 8 * L))).mono
        (by dsimp only [cur]; omega) (by rw [hcur_off]; nlinarith)
    have hmem_cur : MemOnlyIn st t6 cur (cur + 8 * L) :=
      hmem3.trans (MemOnlyIn.of_mem_eq (hmt6.trans (hmt5.trans hmt4)) cur (cur + 8 * L))
    have hrun := (((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo rt3).thenDo
      (GuardedRunsLe.of_exact ((rt4.thenDo rt5).thenDo rt6))
    refine ⟨t6, hrun.mono (by omega) (by omega), hmem_all, hpct6,
      fun r hr => by
        have hnt : IsNotTemp r ∧ r ≠ .x15 ∧ r ≠ .x14 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt6 r).trans ((hrt5 r hnt.2.2).trans ((hrt4 r hnt.2.1).trans ((hreg3 r hnt.1).trans (hcs_i r hr)))),
      (hrt6 .x11).trans ((hrt5 .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans ((hreg3 .x11 (by decide)).trans hx11_i))),
      (hrt6 .x12).trans ((hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans ((hreg3 .x12 (by decide)).trans hx12_i))),
      (hrt6 .x13).trans ((hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((hreg3 .x13 (by decide)).trans hx13_i))),
      (hrt6 .x14).trans hx14_5,
      by rw [hrt6 .x15, hrt5 .x15 (by decide), hx15_4, hreg3 .x15 (by decide), hx15_i,
             hreg3 .x16 (by decide), hx16_i, bv64_add]; congr 1; ring,
      (hrt6 .x16).trans ((hrt5 .x16 (by decide)).trans ((hrt4 .x16 (by decide)).trans ((hreg3 .x16 (by decide)).trans hx16_i))),
      fun j hj => by
        by_cases hji : j = i
        · subst hji
          exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt6, hmt5, hmt4]).trans hu3
        · have hdisj_j : R_ptr + 8 * L * j + 8 * L ≤ cur ∨ cur + 8 * L ≤ R_ptr + 8 * L * j := by
            left; dsimp only [cur]
            have hle : j + 1 ≤ i := by omega
            have hm := Nat.mul_le_mul_left (8 * L) hle
            linarith
          rw [hmem_cur.getU_eq (by have := hR.lt_pow64; nlinarith) hdisj_j]; exact hdone_i j (by omega),
      fun j hj1 hj2 => by
        have hdisj_j : R_ptr + 8 * L * j + 8 * L ≤ cur ∨ cur + 8 * L ≤ R_ptr + 8 * L * j := by
          right; dsimp only [cur]
          have hle : i + 1 ≤ j := by omega
          have hm := Nat.mul_le_mul_left (8 * L) hle
          linarith
        rw [hmem_cur.getU_eq (by have := hR.lt_pow64; nlinarith) hdisj_j]; exact hrem_i j (by omega) hj2,
      by rw [hmem_cur.getU_eq htau.lt_pow64 (by omega)]; exact htau_u,
      fun m hm => by
        rw [hmem_cur (tau_ptr + 8 * m) (by have := htau.lt_pow64; omega) (by omega)]; exact htau_w m hm⟩
  obtain ⟨sf, rloop, hmem_loop, hpcf, hcsf, _, hx12f, _, hx14f, _, _, hdonef, _, _, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b R_ptr (R_ptr + 8 * (k * L)))
      (fun st => MemOnlyIn.refl st R_ptr (R_ptr + 8 * (k * L)))
      (fun _ _ _ => MemOnlyIn.trans) k hstep h0
  have hge_k : (sf.getReg .x12).toNat ≤ (sf.getReg .x14).toNat := by
    rw [hx14f, hx12f]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcf) hpcf hge_k
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hcsf .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpce2,
    fun r hr => (hre2 r).trans ((hre1 r).trans (hcsf r hr)),
    ((MemOnlyIn.of_mem_eq hm3_eq R_ptr (R_ptr + 8 * (k * L))).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hme2.trans hme1) R_ptr (R_ptr + 8 * (k * L))),
    fun i hi =>
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]).trans (hdonef i hi)⟩

/-- Exact Dual Diagonal Capping correspondence: clamping `R[i]` by `tau` on RV64IM
produces `capDiag r τ i * r i = min (r i) τ` identically, matching `Compressor.Dual.dualCapMatrix`! -/
theorem dualCapClamp_matches_dualCapMatrix {k : Nat} (A_suf : Square k) (r_int : Fin k → Nat)
    (tau_int : Nat) (scale : ℝ) (hscale : 0 < scale)
    (hr_pos : ∀ i, 0 < r_int i) (_htau_pos : 0 < tau_int)
    (hdiag : ∀ i, A_suf i i = (r_int i : ℝ) / scale) :
    let r : Fin k → ℝ := fun i => A_suf i i
    let τ : ℝ := (tau_int : ℝ) / scale
    ∀ i : Fin k,
      ((min (r_int i) tau_int : Nat) : ℝ) / scale = dualCapMatrix (capDiag r τ) A_suf i i := by
  intro r τ i
  have hrp : ∀ j, 0 < r j := fun j => by
    dsimp only [r]; rw [hdiag j]; exact div_pos (by exact_mod_cast hr_pos j) hscale
  rw [dualCapMatrix_apply]
  change ((min (r_int i) tau_int : Nat) : ℝ) / scale = capDiag r τ i * r i
  rw [capDiag_mul_self hrp τ i]
  dsimp only [r, τ]; rw [hdiag i]
  by_cases h : r_int i ≤ tau_int
  · rw [Nat.min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hscale.le)]
  · push Not at h
    rw [Nat.min_eq_right h.le, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h.le) hscale.le)]

end Compressor.Dual
