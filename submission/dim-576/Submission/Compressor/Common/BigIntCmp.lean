import Submission.Compressor.Common.StepLib

/-!
# Verified Relocatable Multi-Limb Comparisons (`biCmpUCode`, `biCmpSCode`)

Zero global headers, zero memory writes, 100% relocatable via `SliceAt`:
- `biCmpUCode` (17 instrs): unsigned `L`-limb compare returning `-1 / 0 / 1` in `x10`.
- `biCmpSCode` (24 instrs): signed `L`-limb compare returning `-1 / 0 / 1` in `x10`.
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- 6. `biCmpUCode` & `biCmpSCode`: Unsigned & Signed `L`-Limb Compare
-- =====================================================================

/-- Shared high-to-low unsigned comparison loop (16 instrs), starting with `x5 = remaining limbs`. -/
def biCmpULoop : List Instruction :=
  [ .base (.BEQ  .x5  .x0  (relBranchOff 0 14))      -- 0:  if i == 0 goto eq (14)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 1:  i--
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  off = 8*i
  , .base (.ADD  .x7  .x10 .x6)                      -- 3:  pa + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  a = pa[i]
  , .base (.ADD  .x7  .x11 .x6)                      -- 5:  pb + off
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 6:  b = pb[i]
  , .base (.BLTU .x28 .x29 (relBranchOff 7 10))      -- 7:  if a < b goto lt (10)
  , .base (.BLTU .x29 .x28 (relBranchOff 8 12))      -- 8:  if b < a goto gt (12)
  , .base (.JAL  .x0  (relJalOff 9 0))               -- 9:  goto 0
  , .base (.ADDI .x10 .x0  (BitVec.ofInt 12 (-1)))   -- 10: lt: x10 = -1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 11: ret
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 12: gt: x10 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 13: ret
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 14: eq: x10 = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 15: ret
  ]

/-- Relocatable unsigned `L`-limb compare (`x10 = pa`, `x11 = pb`, `x12 = L`).
Returns `-1` (`BitVec.ofInt 64 (-1)`), `0#64`, or `1#64` in `x10`. Zero memory writes. -/
def biCmpUCode : List Instruction :=
  [.base (.ADDI .x5 .x12 (0 : BitVec 12))] ++ biCmpULoop

/-- Relocatable signed `L`-limb compare (`x10 = pa`, `x11 = pb`, `x12 = L`, `L ≥ 1`).
Returns `-1` (`BitVec.ofInt 64 (-1)`), `0#64`, or `1#64` in `x10`. Zero memory writes. -/
def biCmpSCode : List Instruction :=
  [ .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))   -- 0: i = L - 1
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 1: off = 8*(L-1)
  , .base (.ADD  .x7  .x10 .x6)                      -- 2: pa + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 3: a_top
  , .base (.ADD  .x7  .x11 .x6)                      -- 4: pb + off
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 5: b_top
  , .base (.BLT  .x28 .x29 (relBranchOff 6 18))      -- 6: if a_top <_s b_top goto lt (8+10)
  , .base (.BLT  .x29 .x28 (relBranchOff 7 20))      -- 7: if b_top <_s a_top goto gt (8+12)
  ] ++ biCmpULoop

theorem biCmpUCode_encodable : biCmpUCode.all isEncodable = true := by decide
theorem biCmpSCode_encodable : biCmpSCode.all isEncodable = true := by decide

/-- Expected 64-bit comparison encoding (`-1 / 0 / 1`). -/
def cmpValU (a b : Nat) : BitVec 64 :=
  if a < b then BitVec.ofInt 64 (-1) else if a = b then 0#64 else 1#64

def cmpValS (a b : Int) : BitVec 64 :=
  if a < b then BitVec.ofInt 64 (-1) else if a = b then 0#64 else 1#64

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

private theorem biCmpU_loop_spec {regions : MemoryRegions} {image : Image}
    {base pa pb L ret : Nat} {s0 : State}
    (hslice : SliceAt image base biCmpULoop)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 pb) :
    ∀ k (_hk : k ≤ L) (st : State),
      st.pc = pcAt (base + 0) →
      st.mem = s0.mem →
      st.getReg .x5 = BitVec.ofNat 64 k →
      (∀ r, IsNotTemp r → st.getReg r = s0.getReg r) →
      ∃ sf : State, GuardedRunsLe regions image st sf (3 + 11 * k) (3 + 11 * k) ∧
        sf.pc = pcAt ret ∧
        sf.mem = s0.mem ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        sf.getReg .x10 = cmpValU (getU s0 pa k) (getU s0 pb k) := by
  intro k
  induction k with
  | zero =>
    intro _ st hpc hmem hx5 hreg
    have h0 : st.getReg .x5 = st.getReg .x0 := by rw [hx5, getReg_x0]
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc h0
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct2) hpct2
        ((hrt2 .x1 (by decide)).trans ((hrt1 .x1).trans ((hreg .x1 (by decide)).trans hra))) hret
    refine ⟨t3, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).mono (by omega) (by omega),
      hpct3, hmt3.trans (hmt2.trans (hmt1.trans hmem)),
      fun r hcs => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt3 r).trans ((hrt2 r hnt.2).trans ((hrt1 r).trans (hreg r hnt.1))),
      ?_⟩
    rw [hrt3 .x10, hx10_2, sext12_zero, getU_zero, getU_zero]; rfl
  | succ k ih =>
    intro hk st hpc hmem hx5 hreg
    have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
      rw [hx5, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpct1) hpct1 (by decide)
    have hx5_k : t2.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hx5_2, hrt1 .x5, hx5, bv64_sub_one (by omega) (by omega)]; rfl
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct3) hpct3 (by decide)
    have h6_off : t3.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
      rw [hx6_3, hx5_k, slli3_eq_mul8 (by omega)]
    have hpa_addr : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x10 (by decide), hrt2 .x10 (by decide),
          hrt1 .x10, (hreg .x10 (by decide)).trans hx10, h6_off, bv64_add]
    obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct4)
        hpct4 hpa (by omega) hpa_addr (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct5) hpct5 (by decide)
    have hpb_addr : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pb + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_6, hrt5 .x11 (by decide), hrt4 .x11 (by decide),
          hrt3 .x11 (by decide), hrt2 .x11 (by decide), hrt1 .x11,
          (hreg .x11 (by decide)).trans hx11, hrt5 .x6 (by decide), hrt4 .x6 (by decide), h6_off, bv64_add]
    obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct6)
        hpct6 hpb (by omega) hpb_addr (by decide)
    have hm7 : t7.mem = s0.mem :=
      hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmem))))))
    have ha_eq : t7.getReg .x28 = rdW s0 (pa + 8 * k) := by
      rw [hrt7 .x28 (by decide), hrt6 .x28 (by decide), hx28_5]
      unfold rdW MachineState.getMem
      rw [hmt4, hmt3, hmt2, hmt1, hmem]
    have hb_eq : t7.getReg .x29 = rdW s0 (pb + 8 * k) := by
      rw [hx29_7]; unfold rdW MachineState.getMem
      rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hmem]
    have h7_nt : ∀ r, IsNotTemp r → t7.getReg r = s0.getReg r := fun r hr =>
      (hrt7 r hr.2.2.2.2.1).trans ((hrt6 r hr.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
        ((hrt4 r hr.2.2.1).trans ((hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans
          ((hrt1 r).trans (hreg r hr)))))))
    have r_pre : GuardedRuns regions image st t7 7 7 :=
      (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
    have hu_a := getU_lt s0 pa k; have hu_b := getU_lt s0 pb k
    by_cases hlt : (rdW s0 (pa + 8 * k)).toNat < (rdW s0 (pb + 8 * k)).toNat
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct7)
          hpct7 (by rw [ha_eq, hb_eq]; exact hlt)
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t9, rt9, hpct9, hmt9, hx10_9, hrt9⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
      obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
        step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9
          ((hrt9 .x1 (by decide)).trans ((hrt8 .x1).trans ((h7_nt .x1 (by decide)).trans hra))) hret
      refine ⟨t10, (GuardedRunsLe.of_exact (((r_pre.thenDo rt8).thenDo rt9).thenDo rt10)).mono
          (by omega) (by omega),
        hpct10, hmt10.trans (hmt9.trans (hmt8.trans hm7)),
        fun r hcs => by
          have hnt : IsNotTemp r ∧ r ≠ .x10 := by
            rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrt10 r).trans ((hrt9 r hnt.2).trans ((hrt8 r).trans (h7_nt r hnt.1))),
        ?_⟩
      have htot : getU s0 pa (k + 1) < getU s0 pb (k + 1) := by
        rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
      rw [hrt10 .x10, hx10_9, sext12_neg1, cmpValU]; simp only [htot, ↓reduceIte]
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct7)
          hpct7 (by rw [ha_eq, hb_eq]; exact Nat.le_of_not_lt hlt)
      by_cases hgt : (rdW s0 (pb + 8 * k)).toNat < (rdW s0 (pa + 8 * k)).toNat
      · obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct8)
            hpct8 (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact hgt)
            (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t10, rt10, hpct10, hmt10, hx10_10, hrt10⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct9) hpct9 (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
          step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct10) hpct10
            ((hrt10 .x1 (by decide)).trans ((hrt9 .x1).trans ((hrt8 .x1).trans
              ((h7_nt .x1 (by decide)).trans hra)))) hret
        refine ⟨t11, (GuardedRunsLe.of_exact ((((r_pre.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11)).mono
            (by omega) (by omega),
          hpct11, hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans hm7))),
          fun r hcs => by
            have hnt : IsNotTemp r ∧ r ≠ .x10 := by
              rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (hrt11 r).trans ((hrt10 r hnt.2).trans ((hrt9 r).trans ((hrt8 r).trans (h7_nt r hnt.1)))),
          ?_⟩
        have htot : getU s0 pb (k + 1) < getU s0 pa (k + 1) := by
          rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
        rw [hrt11 .x10, hx10_10, sext12_one, cmpValU]
        simp only [show ¬(getU s0 pa (k + 1) < getU s0 pb (k + 1)) by omega,
          show ¬(getU s0 pa (k + 1) = getU s0 pb (k + 1)) by omega, ↓reduceIte]
      · have heq_top : (rdW s0 (pa + 8 * k)).toNat = (rdW s0 (pb + 8 * k)).toNat := by omega
        obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct8)
            hpct8 (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact Nat.le_of_not_lt hgt)
        obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct9) hpct9
            (pcAt_jl base (by omega) (by decide) (by decide))
        have hx5_10 : t10.getReg .x5 = BitVec.ofNat 64 k := by
          rw [hrt10 .x5, hrt9 .x5, hrt8 .x5, hrt7 .x5 (by decide), hrt6 .x5 (by decide),
              hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), hx5_k]
        obtain ⟨sf, rf, hpcf, hmf, hregf, hresf⟩ := ih (by omega) t10 hpct10
          (hmt10.trans (hmt9.trans (hmt8.trans hm7))) hx5_10
          (fun r hr => (hrt10 r).trans ((hrt9 r).trans ((hrt8 r).trans (h7_nt r hr))))
        have hrun := (GuardedRunsLe.of_exact (((r_pre.thenDo rt8).thenDo rt9).thenDo rt10)).thenDo rf
        refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, hmf, hregf, ?_⟩
        rw [hresf, getU_succ, getU_succ, heq_top]
        unfold cmpValU
        have hlt_iff : getU s0 pa k < getU s0 pb k ↔
            getU s0 pa k + (rdW s0 (pb + 8 * k)).toNat * 2 ^ (64 * k) <
            getU s0 pb k + (rdW s0 (pb + 8 * k)).toNat * 2 ^ (64 * k) := by omega
        have heq_iff : getU s0 pa k = getU s0 pb k ↔
            getU s0 pa k + (rdW s0 (pb + 8 * k)).toNat * 2 ^ (64 * k) =
            getU s0 pb k + (rdW s0 (pb + 8 * k)).toNat * 2 ^ (64 * k) := by omega
        simp only [hlt_iff, heq_iff]

theorem biCmpU_spec {regions : MemoryRegions} {image : Image} {base pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biCmpUCode)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 11 * L) (4 + 11 * L) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = cmpValU (getU s pa L) (getU s pb L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hloop_slice : SliceAt image (base + 1) biCmpULoop := hslice.right
  obtain ⟨sf, rf, hpcf, hmf, hregf, hresf⟩ :=
    biCmpU_loop_spec hloop_slice hpa hpb hL hret hra hx10 hx11 L le_rfl s1
      hpc1 hm1 (hx5_1.trans hx12) (fun r hr => hr1 r hr.1)
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by omega),
    hpcf, hmf, hregf, hresf⟩

theorem biCmpS_spec {regions : MemoryRegions} {image : Image} {base pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biCmpSCode)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hLpos : 0 < L) (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (11 + 11 * (L - 1)) (11 + 11 * (L - 1)) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = cmpValS (getS s pa L) (getS s pb L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx5_top : t1.getReg .x5 = BitVec.ofNat 64 (L - 1) := by
    rw [hx5_1, hx12, bv64_sub_one hLpos (by omega)]
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct2) hpct2 (by decide)
  have h6_off : t2.getReg .x6 = BitVec.ofNat 64 (8 * (L - 1)) := by
    rw [hx6_2, hx5_top, slli3_eq_mul8 (by omega)]
  have hpa_addr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x10 (by decide), hrt1 .x10 (by decide), hx10, h6_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct3)
      hpct3 hpa (by omega) hpa_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct4) hpct4 (by decide)
  have hpb_addr : t5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pb + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx7_5, hrt4 .x11 (by decide), hrt3 .x11 (by decide),
        hrt2 .x11 (by decide), hrt1 .x11 (by decide), hx11,
        hrt4 .x6 (by decide), hrt3 .x6 (by decide), h6_off, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct5)
      hpct5 hpb (by omega) hpb_addr (by decide)
  have hm6 : t6.mem = s.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
  have ha_eq : t6.getReg .x28 = rdW s (pa + 8 * (L - 1)) := by
    rw [hrt6 .x28 (by decide), hrt5 .x28 (by decide), hx28_4]
    unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
  have hb_eq : t6.getReg .x29 = rdW s (pb + 8 * (L - 1)) := by
    rw [hx29_6]; unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
  have h6_nt : ∀ r, IsNotTemp r → t6.getReg r = s.getReg r := fun r hr =>
    (hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans
      ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.1).trans (hrt1 r hr.1)))))
  have r_pre : GuardedRuns regions image s t6 6 6 :=
    ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
  by_cases hlt : (rdW s (pa + 8 * (L - 1))).toInt < (rdW s (pb + 8 * (L - 1))).toInt
  · obtain ⟨t7, rt7, hpct7, hmt7, hrt7⟩ :=
      step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct6)
        hpct6 (by rw [ha_eq, hb_eq]; exact hlt)
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t8, rt8, hpct8, hmt8, hx10_8, hrt8⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct8) hpct8
        ((hrt8 .x1 (by decide)).trans ((hrt7 .x1).trans ((h6_nt .x1 (by decide)).trans hra))) hret
    refine ⟨t9, (GuardedRunsLe.of_exact (((r_pre.thenDo rt7).thenDo rt8).thenDo rt9)).mono
        (by omega) (by omega),
      hpct9, hmt9.trans (hmt8.trans (hmt7.trans hm6)),
      fun r hcs => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt9 r).trans ((hrt8 r hnt.2).trans ((hrt7 r).trans (h6_nt r hnt.1))),
      ?_⟩
    have hlt_s : getS s pa L < getS s pb L := (getS_lt_iff_top_lt hLpos).mpr (Or.inl hlt)
    rw [hrt9 .x10, hx10_8, sext12_neg1, cmpValS]; simp only [hlt_s, ↓reduceIte]
  · obtain ⟨t7, rt7, hpct7, hmt7, hrt7⟩ :=
      step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct6)
        hpct6 (by rw [ha_eq, hb_eq]; omega)
    by_cases hgt : (rdW s (pb + 8 * (L - 1))).toInt < (rdW s (pa + 8 * (L - 1))).toInt
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct7)
          hpct7 (by rw [hrt7 .x29, hrt7 .x28, ha_eq, hb_eq]; exact hgt)
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t9, rt9, hpct9, hmt9, hx10_9, hrt9⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct8) hpct8 (by decide)
      obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
        step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct9) hpct9
          ((hrt9 .x1 (by decide)).trans ((hrt8 .x1).trans ((hrt7 .x1).trans
            ((h6_nt .x1 (by decide)).trans hra)))) hret
      refine ⟨t10, (GuardedRunsLe.of_exact ((((r_pre.thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10)).mono
          (by omega) (by omega),
        hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hm6))),
        fun r hcs => by
          have hnt : IsNotTemp r ∧ r ≠ .x10 := by
            rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrt10 r).trans ((hrt9 r hnt.2).trans ((hrt8 r).trans ((hrt7 r).trans (h6_nt r hnt.1)))),
        ?_⟩
      have hgt_s : getS s pb L < getS s pa L := (getS_lt_iff_top_lt hLpos).mpr (Or.inl hgt)
      rw [hrt10 .x10, hx10_9, sext12_one, cmpValS]
      simp only [show ¬(getS s pa L < getS s pb L) by omega,
        show ¬(getS s pa L = getS s pb L) by omega, ↓reduceIte]
    · have heq_int : (rdW s (pa + 8 * (L - 1))).toInt = (rdW s (pb + 8 * (L - 1))).toInt := by omega
      have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s (pb + 8 * (L - 1)) :=
        BitVec.eq_of_toInt_eq heq_int
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct7)
          hpct7 (by rw [hrt7 .x29, hrt7 .x28, ha_eq, hb_eq]; omega)
      have hloop_slice : SliceAt image (base + 8) biCmpULoop := hslice.right
      have hx5_8 : t8.getReg .x5 = BitVec.ofNat 64 (L - 1) := by
        rw [hrt8 .x5, hrt7 .x5, hrt6 .x5 (by decide), hrt5 .x5 (by decide), hrt4 .x5 (by decide),
            hrt3 .x5 (by decide), hrt2 .x5 (by decide), hx5_top]
      obtain ⟨sf, rf, hpcf, hmf, hregf, hresf⟩ :=
        biCmpU_loop_spec hloop_slice hpa hpb hL hret hra hx10 hx11 (L - 1) (by omega) t8
          hpct8 (hmt8.trans (hmt7.trans hm6)) hx5_8
          (fun r hr => (hrt8 r).trans ((hrt7 r).trans (h6_nt r hr)))
      refine ⟨sf, ((GuardedRunsLe.of_exact ((r_pre.thenDo rt7).thenDo rt8)).thenDo rf).mono
          (by omega) (by omega),
        hpcf, hmf, hregf, ?_⟩
      rw [hresf]
      have hlt_iff : getU s pa (L - 1) < getU s pb (L - 1) ↔ getS s pa L < getS s pb L := by
        rw [getS_lt_iff_top_lt hLpos, heq_int, heq_bv]; simp only [lt_self_iff_false, false_or, true_and]
      have hgt_iff : getU s pb (L - 1) < getU s pa (L - 1) ↔ getS s pb L < getS s pa L := by
        rw [getS_lt_iff_top_lt hLpos, heq_int, heq_bv]; simp only [lt_self_iff_false, false_or, true_and]
      have heq_iff : getU s pa (L - 1) = getU s pb (L - 1) ↔ getS s pa L = getS s pb L := by
        constructor <;> intro h <;> omega
      unfold cmpValU cmpValS
      simp only [hlt_iff, heq_iff]

end Compressor.Common
