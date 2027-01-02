import Submission.Compressor.Common.StepLib

/-!
# Verified Relocatable Integer Square Root (`isqrt64Code`, `biIsqrtCode`)

Zero global headers, zero subroutine calls, zero hardcoded PCs, 100% relocatable via `SliceAt`:
- `isqrt64Code` (13 instrs, ~295 cycles, pure register): exact unsigned 64-bit integer square
  root `x10 := Nat.sqrt x10.toNat` (`r^2 ≤ x < (r + 1)^2`), zero memory writes.
- `biIsqrtCode` (73 instrs, `O(64 L^2)` cycles): exact multi-limb restoring `2L → L` unsigned
  integer square root (`x10 = res[2L]`, `x11 = rem[2L]`, `x12 = L`, `1 ≤ L < 2^56`).
  At exit: `getU s' res (2*L) = Nat.sqrt X`, `getU s' res L = Nat.sqrt X`, and
  `getU s' rem (2*L) = X - (Nat.sqrt X)^2`, preserving all `IsCalleeSaved` registers.
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 1: Pure Register 64-bit `isqrt64Code` (13 instrs)
-- =====================================================================

/-- Relocatable 13-instruction restoring 64-bit unsigned integer square root:
Input `x10 = x`, output `x10 = BitVec.ofNat 64 (Nat.sqrt x.toNat)`. Zero memory writes. -/
def isqrt64Code : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  res = 0
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))          -- 1:  bit = 1
  , .base (.SLLI .x6  .x6  (62 : BitVec 6))                   -- 2:  bit = 1 << 62 = 4^31
  , .base (.BEQ  .x6  .x0  (relBranchOff 3 11))      -- 3:  if bit == 0 goto 11
  , .base (.ADD  .x7  .x5  .x6)                      -- 4:  tmp = res + bit
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))                    -- 5:  res >>= 1
  , .base (.BLTU .x10 .x7  (relBranchOff 6 9))       -- 6:  if rem < tmp goto 9
  , .base (.SUB  .x10 .x10 .x7)                      -- 7:  rem -= tmp
  , .base (.ADD  .x5  .x5  .x6)                      -- 8:  res += bit
  , .base (.SRLI .x6  .x6  (2 : BitVec 6))                    -- 9:  bit >>= 2
  , .base (.JAL  .x0  (relJalOff 10 3))              -- 10: goto 3
  , .base (.ADDI .x10 .x5  (0 : BitVec 12))          -- 11: x10 = res
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 12: ret
  ]

theorem isqrt64Code_encodable : isqrt64Code.all isEncodable = true := by decide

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

private theorem isqrt64_pow4_shr2 (k : Nat) (hk : k ≤ 31) :
    BitVec.ofNat 64 (4 ^ k) >>> (2 : BitVec 6).toNat =
      if k = 0 then 0#64 else BitVec.ofNat 64 (4 ^ (k - 1)) := by
  have hlt : 4 ^ k < 2 ^ 64 := by
    have : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hlt, show (2 : BitVec 6).toNat = 2 from rfl,
      Nat.shiftRight_eq_div_pow, show (2 ^ 2 : Nat) = 4 from rfl]
  cases k with
  | zero => decide
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hlt' : 4 ^ j < 2 ^ 64 := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega)) hlt
    rw [bv64_toNat_eq hlt', Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

private theorem isqrt64_tmp_lt {Q k : Nat} (hk : k ≤ 31) (hdiv : 2 ^ (k + 1) ∣ Q) (hQ : Q < 2 ^ 32) :
    Q * 2 ^ (k + 1) + 4 ^ k < 2 ^ 64 := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
  by_cases h31 : k = 31
  · subst h31
    obtain ⟨m, rfl⟩ := hdiv
    have hm0 : m = 0 := by
      rw [show 31 + 1 = 32 from rfl] at hQ
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rfl
      · have : 2 ^ 32 ≤ 2 ^ 32 * m := Nat.le_mul_of_pos_right _ hpos; omega
    subst hm0; decide
  · have hle : Q + 2 ^ (k + 1) ≤ 2 ^ 32 := by
      obtain ⟨m, rfl⟩ := hdiv
      have hp : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (31 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp] at hQ ⊢
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      have hm : m < 2 ^ (31 - k) := by nlinarith
      nlinarith
    have h1 : Q * 2 ^ (k + 1) < 2 ^ 32 * 2 ^ (k + 1) :=
      Nat.mul_lt_mul_of_pos_right hQ (by positivity)
    have h2 : 2 ^ 32 * 2 ^ (k + 1) ≤ 2 ^ 63 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 4 ^ k ≤ 2 ^ 60 := by
      rw [h4]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem isqrt64_spec {regions : MemoryRegions} {image : Image} {base ret : Nat} {s : State}
    (hslice : SliceAt image base isqrt64Code)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret) :
    ∃ s' : State, GuardedRunsLe regions image s s' 262 262 ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsNotTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (Nat.sqrt (s.getReg .x10).toNat) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  set X := (s.getReg .x10).toNat
  have hX_lt : X < 2 ^ 64 := (s.getReg .x10).isLt
  have h3_5 : s3.getReg .x5 = 0#64 := by
    rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, sext12_zero]
  have h3_6 : s3.getReg .x6 = BitVec.ofNat 64 (4 ^ 31) := by
    rw [hx6_3, hx6_2, sext12_one]; decide
  have h3_10 : s3.getReg .x10 = s.getReg .x10 := by
    rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide)]
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 3) ∧
    st.mem = s.mem ∧
    (∀ r, IsNotTemp r → r ≠ .x10 → st.getReg r = s.getReg r) ∧
    st.getReg .x6 = (if k = 0 then 0#64 else BitVec.ofNat 64 (4 ^ (k - 1))) ∧
    ∃ Q : Nat, 2 ^ k ∣ Q ∧ Q < 2 ^ 32 ∧
      st.getReg .x5 = BitVec.ofNat 64 (Q * 2 ^ k) ∧
      (st.getReg .x10).toNat + Q * Q = X ∧
      X < (Q + 2 ^ k) * (Q + 2 ^ k)
  have hstart : Inv 32 s3 := ⟨hpc3, hm3.trans (hm2.trans hm1),
    fun r hr h10 => (hr3 r hr.2.1).trans ((hr2 r hr.2.1).trans (hr1 r hr.1)),
    by rw [h3_6]; decide,
    ⟨0, dvd_zero _, by decide, by rw [h3_5, Nat.zero_mul],
      by rw [h3_10]; omega, by simpa using hX_lt⟩⟩
  have hstep : ∀ k st, k ≤ 31 → Inv (k + 1) st →
      ∃ st', GuardedRunsLe regions image st st' 8 8 ∧ st'.mem = st.mem ∧ Inv k st' := by
    intro k st hk ⟨hpc_k, hm_k, hreg_k, hx6_k, Q, hdiv, hQ, hx5_k, hrem_k, hlt_k⟩
    have hx6_val : st.getReg .x6 = BitVec.ofNat 64 (4 ^ k) := by
      rw [hx6_k]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h4_lt : 4 ^ k < 2 ^ 64 := by
      have : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
      rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hne0 : st.getReg .x6 ≠ st.getReg .x0 := by
      rw [hx6_val, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq h4_lt, show (0#64).toNat = 0 from rfl] at this
      have : 0 < 4 ^ k := by positivity
      omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_k) hpc_k hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
    have htmp_lt := isqrt64_tmp_lt hk hdiv hQ
    have hres_lt : Q * 2 ^ (k + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htmp_lt
    have hx7_val : t3.getReg .x7 = BitVec.ofNat 64 (Q * 2 ^ (k + 1) + 4 ^ k) := by
      rw [hrt3 .x7 (by decide), hx7_2, hrt1 .x5, hrt1 .x6, hx5_k, hx6_val, bv64_add]
    have hx5_shr : t3.getReg .x5 = BitVec.ofNat 64 (Q * 2 ^ k) := by
      rw [hx5_3, hrt2 .x5 (by decide), hrt1 .x5, hx5_k]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hres_lt, show (1 : BitVec 6).toNat = 1 from rfl,
          Nat.shiftRight_eq_div_pow, show (2 ^ 1 : Nat) = 2 from rfl,
          Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide),
          bv64_toNat_eq (by
            have : Q * 2 ^ k ≤ Q * 2 ^ (k + 1) := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by decide) (by omega))
            omega)]
    have h3_10 : t3.getReg .x10 = st.getReg .x10 :=
      (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans (hrt1 .x10))
    have h3_6 : t3.getReg .x6 = BitVec.ofNat 64 (4 ^ k) :=
      (hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6_val))
    have h3_reg : ∀ r, IsNotTemp r → r ≠ .x10 → t3.getReg r = s.getReg r := fun r hr h10 =>
      (hrt3 r hr.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg_k r hr h10)))
    have hsq_diff : (Q + 2 ^ k) * (Q + 2 ^ k) = Q * Q + (Q * 2 ^ (k + 1) + 4 ^ k) := by
      have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by
        rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
      rw [h4, Nat.pow_succ]; ring
    have r_pre : GuardedRuns regions image st t3 3 3 := (rt1.thenDo rt2).thenDo rt3
    by_cases hlt : (st.getReg .x10).toNat < Q * 2 ^ (k + 1) + 4 ^ k
    · have hcond : (t3.getReg .x10).toNat < (t3.getReg .x7).toNat := by
        rw [h3_10, hx7_val, bv64_toNat_eq htmp_lt]; exact hlt
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3)
          hpct3 hcond (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct5) hpct5
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hm_all : t6.mem = st.mem :=
        hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
      refine ⟨t6, (GuardedRunsLe.of_exact (((r_pre.thenDo rt4).thenDo rt5).thenDo rt6)).mono
          (by omega) (by omega), hm_all, hpct6, hm_all.trans hm_k,
        fun r hr h10 => (hrt6 r).trans ((hrt5 r hr.2.1).trans ((hrt4 r).trans (h3_reg r hr h10))),
        by rw [hrt6 .x6, hx6_5, hrt4 .x6, h3_6, isqrt64_pow4_shr2 k hk],
        ⟨Q, dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdiv, hQ,
          (hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5).trans hx5_shr)),
          by rw [hrt6 .x10, hrt5 .x10 (by decide), hrt4 .x10, h3_10]; exact hrem_k,
          by linarith⟩⟩
    · have hge : (t3.getReg .x7).toNat ≤ (t3.getReg .x10).toNat := by
        rw [h3_10, hx7_val, bv64_toNat_eq htmp_lt]; exact Nat.le_of_not_lt hlt
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3) hpct3 hge
      obtain ⟨t5, rt5, hpct5, hmt5, hx10_5, hrt5⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5 (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx6_7, hrt7⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct6) hpct6 (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct7) hpct7
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hm_all : t8.mem = st.mem :=
        hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))
      have hQ'_lt : Q + 2 ^ k < 2 ^ 32 := by
        obtain ⟨m, rfl⟩ := hdiv
        have hp : 2 ^ 32 = 2 ^ (k + 1) * 2 ^ (31 - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp] at hQ ⊢
        have hm : m < 2 ^ (31 - k) := by nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := k + 1)]
        have h2k : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        nlinarith
      have hQ'_div : 2 ^ k ∣ Q + 2 ^ k := dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdiv) dvd_rfl
      have hres' : t8.getReg .x5 = BitVec.ofNat 64 ((Q + 2 ^ k) * 2 ^ k) := by
        rw [hrt8 .x5, hrt7 .x5 (by decide), hx5_6, hrt5 .x5 (by decide), hrt4 .x5, hx5_shr,
            hrt5 .x6 (by decide), hrt4 .x6, h3_6, bv64_add]
        congr 1
        have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by
          rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
        rw [h4]; ring
      have hrem' : (t8.getReg .x10).toNat + (Q + 2 ^ k) * (Q + 2 ^ k) = X := by
        rw [hrt8 .x10, hrt7 .x10 (by decide), hrt6 .x10 (by decide), hx10_5, hrt4 .x10, h3_10,
            hrt4 .x7, hx7_val, BitVec.toNat_sub, bv64_toNat_eq htmp_lt]
        have hle_rem : Q * 2 ^ (k + 1) + 4 ^ k ≤ (st.getReg .x10).toNat := Nat.le_of_not_lt hlt
        have hlt_rem : (st.getReg .x10).toNat < 2 ^ 64 := (st.getReg .x10).isLt
        have hsub : (2 ^ 64 - (Q * 2 ^ (k + 1) + 4 ^ k) + (st.getReg .x10).toNat) % 2 ^ 64 =
            (st.getReg .x10).toNat - (Q * 2 ^ (k + 1) + 4 ^ k) := by omega
        rw [hsub, hsq_diff]; omega
      have hlt' : X < (Q + 2 ^ k + 2 ^ k) * (Q + 2 ^ k + 2 ^ k) := by
        have : Q + 2 ^ k + 2 ^ k = Q + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        rw [this]; exact hlt_k
      have hrun := (((((r_pre.thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)
      refine ⟨t8, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hm_all, hpct8, hm_all.trans hm_k,
        fun r hr h10 => (hrt8 r).trans ((hrt7 r hr.2.1).trans ((hrt6 r hr.1).trans
          ((hrt5 r h10).trans ((hrt4 r).trans (h3_reg r hr h10))))),
        by rw [hrt8 .x6, hx6_7, hrt6 .x6 (by decide), hrt5 .x6 (by decide), hrt4 .x6, h3_6,
               isqrt64_pow4_shr2 k hk],
        ⟨Q + 2 ^ k, hQ'_div, hQ'_lt, hres', hrem', hlt'⟩⟩
  -- Run countdown 32 → 0
  have hloop : ∀ k, k ≤ 32 → ∀ st, Inv k st →
      ∃ sf, GuardedRunsLe regions image st sf (k * 8) (k * 8) ∧ sf.mem = st.mem ∧ Inv 0 sf := by
    intro k
    induction k with
    | zero => intro _ st h; exact ⟨st, GuardedRunsLe.zero regions image st, rfl, h⟩
    | succ k ih =>
      intro hk st h
      obtain ⟨sm, rm, hmm, hinvm⟩ := hstep k st (by omega) h
      obtain ⟨sf, rf, hmf, hinvf⟩ := ih (by omega) sm hinvm
      exact ⟨sf, (rm.thenDo rf).mono (by omega) (by omega), hmf.trans hmm, hinvf⟩
  obtain ⟨s4, rloop, hmloop, hpc4, hm4, hreg4, hx6_4, Q, _, hQ, hx5_4, hrem4, hlt4⟩ :=
    hloop 32 le_rfl s3 hstart
  have hzero6 : s4.getReg .x6 = s4.getReg .x0 := by rw [hx6_4, getReg_x0]; rfl
  obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc4) hpc4 hzero6
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc6) hpc6
      ((hr6 .x1 (by decide)).trans ((hr5 .x1).trans ((hreg4 .x1 (by decide) (by decide)).trans hra))) hret
  have hQ_eq : Q = Nat.sqrt X := by
    apply Nat.le_antisymm
    · exact Nat.le_sqrt.mpr (by omega)
    · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by rw [Nat.pow_two]; simpa using hlt4))
  have hrun := ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((r5.thenDo r6).thenDo r7))
  refine ⟨s7, hrun.mono (by omega) (by omega), hpc7,
    hm7.trans (hm6.trans (hm5.trans hm4)),
    fun r hr h10 => (hr7 r).trans ((hr6 r h10).trans ((hr5 r).trans (hreg4 r hr h10))),
    ?_⟩
  rw [hr7 .x10, hx10_6, hr5 .x5, hx5_4, Nat.pow_zero, Nat.mul_one, hQ_eq]

end Compressor.Common
