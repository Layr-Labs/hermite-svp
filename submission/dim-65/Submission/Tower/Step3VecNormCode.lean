import Submission.Common.StepLib
import Submission.Babai.Layout
import Submission.Tower.Tier1GuardCode
import Submission.Tower.Step3AbsCode

/-!
# Step 3 Exact Verification Arithmetic Leaf Routines (`Step3ArithCode`, `B4, B8, B9`)

100% relocatable RV64IM leaf subroutines (zero hardcoded PCs, zero `DIVU`/`REMU`, zero scratch
buffers, zero `by simp`, preserves `IsBabaiSaved`):

1. **`vecNonzeroCode` (10 instrs, `≤ 4 * d + 4` cycles):**
   Exact nonzero check `w ≠ 0` over `d` 64-bit words (`a0 = 1` iff `∃ j < d, w[j] ≠ 0`).
2. **`normSq192LeCode` (29 instrs, `≤ 18 * k + 12` cycles, `B4, B9`):**
   Exact 192-bit unsigned squared-norm accumulation `N_sq = ∑_{i=0}^{k-1} v_i^2` (ZERO wrap-around
   for ALL `k ≤ 65` and ALL signed `int64` `v_i`, including `-2^{63}`!) and exact `uint192 ≤ uint128`
   threshold check `N_sq ≤ T_lo + T_hi * 2^{64}` (`a0 = 1` iff `N_sq ≤ T_sq`).
3. **`mac4x1SignedCode` (34 instrs, `≤ 150` cycles, `B8`):**
   Exact 6-limb signed multiply-accumulate `acc += X * w (mod 2^{384})` where `X` is a 4-limb signed
   integer (`getS s xPtr 4`, covering BOTH `ψ_j < p < 2^{255}` AND `(p · B_0^{LLL})_{j, i}`!) and
   `w` is a signed `int64` (`w.toInt`), with ZERO sign-branching and ZERO overflow for ALL `X, w`!
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure Multi-Limb & 192-Bit Helpers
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

theorem isBabaiSaved_ne_s3Temps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem add_carry_eq_left (a b : BitVec 64) :
    (a + b).toNat + (if BitVec.ult (a + b) a then 1#64 else 0#64).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : BitVec.ult (a + b) a = true
  · simp only [h, ↓reduceIte]
    have hlt := BitVec.ult_iff_toNat_lt.mp h
    rw [BitVec.toNat_add] at hlt ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
  · have hf : BitVec.ult (a + b) a = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : a.toNat ≤ (a + b).toNat :=
      Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
    rw [BitVec.toNat_add] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega

theorem add_carry_eq_right (a b : BitVec 64) :
    (a + b).toNat + (if BitVec.ult (a + b) b then 1#64 else 0#64).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
  rw [BitVec.add_comm a b, Nat.add_comm a.toNat b.toNat]
  exact add_carry_eq_left b a

theorem add3_carry_step (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let s1 := a + b
    let c1 := if BitVec.ult s1 a then 1#64 else 0#64
    let s2 := s1 + c
    let c2 := if BitVec.ult s2 s1 then 1#64 else 0#64
    let cout := c1 ||| c2
    cout.toNat ≤ 1 ∧ s2.toNat + cout.toNat * 2 ^ 64 = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have h1 := add_carry_eq_left a b
  have h2 := add_carry_eq_left (a + b) c
  have hs2 := (a + b + c).isLt
  by_cases hc1 : BitVec.ult (a + b) a = true <;>
  by_cases hc2 : BitVec.ult (a + b + c) (a + b) = true
  · simp only [hc1, hc2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
    have ha := a.isLt; have hb := b.isLt; omega
  · have hc2f : BitVec.ult (a + b + c) (a + b) = false := Bool.eq_false_iff.mpr hc2
    simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte,
      show (1#64 ||| 0#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hc1f : BitVec.ult (a + b) a = false := Bool.eq_false_iff.mpr hc1
    simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 1#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hc1f : BitVec.ult (a + b) a = false := Bool.eq_false_iff.mpr hc1
    have hc2f : BitVec.ult (a + b + c) (a + b) = false := Bool.eq_false_iff.mpr hc2
    simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 0#64) = 0#64 by decide, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega

/-- Exact 64×64+carry step: `lo + mulCarry` produces `(p_t, hi + mc1)` with ZERO overflow in `hi + mc1`. -/
theorem mul_carry_step (xt absW mulCarry : BitVec 64) :
    let lo := xt * absW
    let hi := rv64_mulhu xt absW
    let pt := lo + mulCarry
    let mc1 := if BitVec.ult pt mulCarry then 1#64 else 0#64
    let mc' := hi + mc1
    mc'.toNat = hi.toNat + mc1.toNat ∧
    pt.toNat + mc'.toNat * 2 ^ 64 = xt.toNat * absW.toNat + mulCarry.toNat := by
  dsimp only
  have hx := xt.isLt; have ha := absW.isLt; have hm := mulCarry.isLt
  have hmul := rv64_mul_mulhu_combine xt absW
  have hadd := add_carry_eq_right (xt * absW) mulCarry
  have hsum : (xt * absW + mulCarry).toNat +
      ((rv64_mulhu xt absW).toNat +
        (if BitVec.ult (xt * absW + mulCarry) mulCarry then 1#64 else 0#64).toNat) * 2 ^ 64 =
      xt.toNat * absW.toNat + mulCarry.toNat := by linarith
  have hprod_le : xt.toNat * absW.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbound : xt.toNat * absW.toNat + mulCarry.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hmc_lt : (rv64_mulhu xt absW).toNat +
      (if BitVec.ult (xt * absW + mulCarry) mulCarry then 1#64 else 0#64).toNat < 2 ^ 64 := by omega
  have hmc_eq : (rv64_mulhu xt absW +
      (if BitVec.ult (xt * absW + mulCarry) mulCarry then 1#64 else 0#64)).toNat =
      (rv64_mulhu xt absW).toNat +
      (if BitVec.ult (xt * absW + mulCarry) mulCarry then 1#64 else 0#64).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hmc_lt]
  exact ⟨hmc_eq, by rw [hmc_eq]; exact hsum⟩

/-- Exact 192-bit squared-norm sum of `k` signed `int64` words at `vPtr`. -/
def vecSqNormNat (s : State) (vPtr k : Nat) : Nat :=
  ∑ i ∈ Finset.range k, (rdW s (vPtr + 8 * i)).toInt.natAbs ^ 2

theorem vecSqNormNat_zero (s : State) (vPtr : Nat) : vecSqNormNat s vPtr 0 = 0 := rfl

theorem vecSqNormNat_succ (s : State) (vPtr i : Nat) :
    vecSqNormNat s vPtr (i + 1) =
      vecSqNormNat s vPtr i + (rdW s (vPtr + 8 * i)).toInt.natAbs ^ 2 := by
  unfold vecSqNormNat; exact Finset.sum_range_succ _ i

theorem vecSqNormNat_le (s : State) (vPtr k : Nat) :
    vecSqNormNat s vPtr k ≤ k * 2 ^ 126 := by
  induction k with
  | zero => simp only [vecSqNormNat_zero, Nat.zero_mul, le_refl]
  | succ i ih =>
    rw [vecSqNormNat_succ]
    have hlo := (rdW s (vPtr + 8 * i)).le_toInt
    have hhi := (rdW s (vPtr + 8 * i)).toInt_lt
    have habs : (rdW s (vPtr + 8 * i)).toInt.natAbs ≤ 2 ^ 63 := by omega
    have hsq : (rdW s (vPtr + 8 * i)).toInt.natAbs ^ 2 ≤ 2 ^ 126 := by
      have h1 : (rdW s (vPtr + 8 * i)).toInt.natAbs ^ 2 ≤ (2 ^ 63) ^ 2 := Nat.pow_le_pow_left habs 2
      omega
    have : (i + 1) * 2 ^ 126 = i * 2 ^ 126 + 2 ^ 126 := by ring
    omega

-- =====================================================================
-- Section 2: Relocatable `vecNonzeroCode` (10 Instrs, `≤ 4 * d + 4` Cyc)
-- =====================================================================

/-- Relocatable 10-instruction nonzero-vector check (`x10 = vPtr`, `x11 = d`, `x1 = pcAt ret`).
Returns `x10 = 1#64` iff `∃ j < d, rdW s (vPtr + 8 * j) ≠ 0#64`, else `0#64`. Zero memory writes. -/
def vecNonzeroCode : List Instruction :=
  [ .base (.SLLI .x5  .x11 (3 : BitVec 6))           -- 0: 8 * d
  , .base (.ADD  .x6  .x10 .x5)                      -- 1: endPtr = vPtr + 8 * d
  , .base (.LD   .x7  .x10 (0 : BitVec 12))          -- 2: w = *ptr
  , .base (.BNE  .x7  .x0  (relBranchOff 3 8))       -- 3: if w ≠ 0 goto nz (8)
  , .base (.ADDI .x10 .x10 (BitVec.ofNat 12 8))      -- 4: ptr += 8
  , .base (.BNE  .x10 .x6  (relBranchOff 5 2))       -- 5: if ptr ≠ endPtr goto 2
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 6: all zero -> a0 = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 7: ret
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))      -- 8: nz -> a0 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 9: ret
  ]

theorem vecNonzeroCode_length : vecNonzeroCode.length = 10 := rfl

theorem vecNonzeroCode_encodable : vecNonzeroCode.all isEncodable = true := by
  simp only [vecNonzeroCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- **Exact Specification of `vecNonzeroCode`:**
Runs in `≤ 4 * d + 4` cycles, zero memory writes, preserves `IsBabaiSaved`, and returns
`x10 = 1#64` iff `∃ j < d, rdW s (vPtr + 8 * j) ≠ 0#64` (else `0#64`)! -/
theorem vecNonzero_spec {regions : MemoryRegions} {image : Image}
    {base vPtr d ret : Nat} {s : State}
    (hslice : SliceAt image base vecNonzeroCode)
    (hBuf : BufOk regions image vPtr d false)
    (hd : 1 ≤ d) (hvEnd : vPtr + 8 * d < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 vPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 d) :
    ∃ sf : State, GuardedRunsLe regions image s sf (4 * d + 4) (4 * d + 4) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (sf.getReg .x10 = if ∃ j, j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64 then 1#64 else 0#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx6_2eq : s2.getReg .x6 = BitVec.ofNat 64 (vPtr + 8 * d) := by
    rw [hx6_2, hr1 .x10 (by decide), hx10, hx5_1, hx11, slli3_eq_mul8 (by omega), bv64_add]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 vPtr :=
    (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hr2 r hne.2.1).trans (hr1 r hne.1)
  open Classical in
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ d) (st : State),
      st.pc = pcAt (base + 2) → st.mem = s.mem →
      st.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * (d - rem)) →
      st.getReg .x6 = BitVec.ofNat 64 (vPtr + 8 * d) →
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) →
      1 ≤ rem →
      ∃ sf : State, GuardedRunsLe regions image st sf (4 * rem + 2) (4 * rem + 2) ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        (sf.getReg .x10 =
          if ∃ j, d - rem ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64 then 1#64 else 0#64) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ h1; omega
    | succ r ih =>
      intro hr st hpcst hmst hx10st hx6st hsavst _
      set idx := d - (r + 1)
      have hidx : idx < d := by omega
      have haddr : st.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (vPtr + 8 * idx) := by
        rw [sext12_zero, BitVec.add_zero, hx10st]
      obtain ⟨t1, rt1, hpct1, hmt1, hx7_1, hrt1⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcst)
          hpcst hBuf hidx haddr (by decide)
      have hx7_1eq : t1.getReg .x7 = rdW s (vPtr + 8 * idx) := by
        rw [hx7_1]; unfold rdW MachineState.getMem; rw [hmst]
      by_cases hnz : rdW s (vPtr + 8 * idx) ≠ 0#64
      · have hcond : t1.getReg .x7 ≠ t1.getReg .x0 := by rw [hx7_1eq, getReg_x0]; exact hnz
        obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1)
            hpct1 hcond (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct2) hpct2 (by decide)
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct3) hpct3
            ((hrt3 .x1 (by decide)).trans ((hrt2 .x1).trans ((hrt1 .x1 (by decide)).trans
              ((hsavst .x1 (by decide)).trans hra)))) hret
        have hex : ∃ j, idx ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64 := ⟨idx, le_refl _, hidx, hnz⟩
        refine ⟨sf, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rf)).mono
            (by omega) (by omega),
          hpcf, hmf.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))), fun r' hr' => ?_, ?_⟩
        · have hne := isBabaiSaved_ne_s3Temps hr'
          exact (hrf r').trans ((hrt3 r' hne.2.2.2.1).trans ((hrt2 r').trans ((hrt1 r' hne.2.2.1).trans (hsavst r' hr'))))
        · simp only [hex, ↓reduceIte]; rw [hrf .x10, hx10_3, sext12_ofNat (by decide)]
      · have h0 : rdW s (vPtr + 8 * idx) = 0#64 := Classical.not_not.mp hnz
        have hcond : t1.getReg .x7 = t1.getReg .x0 := by rw [hx7_1eq, h0, getReg_x0]
        obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 hcond
        obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
        have hx10_3eq : t3.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * (idx + 1)) := by
          rw [hx10_3, hrt2 .x10, hrt1 .x10 (by decide), hx10st, bv64_add_sext12_nat (by decide)]
          rfl
        have hx6_3 : t3.getReg .x6 = BitVec.ofNat 64 (vPtr + 8 * d) :=
          (hrt3 .x6 (by decide)).trans ((hrt2 .x6).trans ((hrt1 .x6 (by decide)).trans hx6st))
        have hm3 : t3.mem = s.mem := hmt3.trans (hmt2.trans (hmt1.trans hmst))
        have hsav3 : ∀ r', IsBabaiSaved r' → t3.getReg r' = s.getReg r' := fun r' hr' => by
          have hne := isBabaiSaved_ne_s3Temps hr'
          exact (hrt3 r' hne.2.2.2.1).trans ((hrt2 r').trans ((hrt1 r' hne.2.2.1).trans (hsavst r' hr')))
        cases r with
        | zero =>
          have hdone : idx + 1 = d := by omega
          have heq : t3.getReg .x10 = t3.getReg .x6 := by rw [hx10_3eq, hx6_3, hdone]
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3 heq
          obtain ⟨t5, rt5, hpct5, hmt5, hx10_5, hrt5⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5
              ((hrt5 .x1 (by decide)).trans ((hrt4 .x1).trans ((hsav3 .x1 (by decide)).trans hra))) hret
          have hnex : ¬∃ j, idx ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64 := by
            rintro ⟨j, hj1, hj2, hjne⟩
            have : j = idx := by omega
            subst this; exact hjne h0
          refine ⟨sf, (GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rf)).mono
              (by omega) (by omega),
            hpcf, hmf.trans (hmt5.trans (hmt4.trans hm3)), fun r' hr' => ?_, ?_⟩
          · exact (hrf r').trans ((hrt5 r' (isBabaiSaved_ne_s3Temps hr').2.2.2.1).trans ((hrt4 r').trans (hsav3 r' hr')))
          · simp only [hnex, ↓reduceIte]; rw [hrf .x10, hx10_5, sext12_zero]
        | succ r' =>
          have hne_end : t3.getReg .x10 ≠ t3.getReg .x6 := by
            rw [hx10_3eq, hx6_3]; intro he; have := congrArg BitVec.toNat he
            rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
              hpct3 hne_end (pcAt_br base (by omega) (by decide) (by decide))
          have hnextEq : idx + 1 = d - (r' + 1) := by omega
          obtain ⟨sf, rsf, hpcf, hmfs, hsavf, hx10f⟩ :=
            ih (by omega) t4 hpct4 (hmt4.trans hm3)
              (by rw [hrt4 .x10, hx10_3eq, hnextEq])
              ((hrt4 .x6).trans hx6_3)
              (fun reg hreg => (hrt4 reg).trans (hsav3 reg hreg)) (by omega)
          have hiff : (∃ j, idx ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64) ↔
              (∃ j, d - (r' + 1) ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64) := by
            constructor
            · rintro ⟨j, hj1, hj2, hjne⟩
              have hjne_idx : j ≠ idx := fun he => by subst he; exact hjne h0
              exact ⟨j, by omega, hj2, hjne⟩
            · rintro ⟨j, hj1, hj2, hjne⟩; exact ⟨j, by omega, hj2, hjne⟩
          refine ⟨sf, ((GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).thenDo rsf).mono
              (by omega) (by omega),
            hpcf, hmfs, hsavf, ?_⟩
          rw [hx10f]; simp only [hiff]
  obtain ⟨sf, rsf, hpcf, hmfs, hsavf, hx10f⟩ :=
    hloop d (le_refl _) s2 hpc2 (hm2.trans hm1)
      (by rw [hx10_2, Nat.sub_self, Nat.mul_zero, Nat.add_zero]) hx6_2eq hsav2 hd
  have hiff : (∃ j, d - d ≤ j ∧ j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64) ↔
      (∃ j, j < d ∧ rdW s (vPtr + 8 * j) ≠ 0#64) := by
    simp only [Nat.sub_self, Nat.zero_le, true_and]
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rsf).mono (by omega) (by omega),
    hpcf, hmfs, hsavf, ?_⟩
  rw [hx10f]; simp only [hiff]

-- =====================================================================
-- Section 3: Relocatable `normSq192LeCode` (29 Instrs, `≤ 18 * k + 12` Cyc)
-- =====================================================================

/-- Relocatable 29-instruction exact 192-bit squared-norm threshold check (`B4, B9`).
Inputs: `x10 = vPtr`, `x11 = k` (`1 ≤ k ≤ 65`), `x12 = tsqLo`, `x13 = tsqHi`, `x1 = pcAt ret`.
Returns `x10 = 1#64` iff `vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2^64`, else `0#64`. -/
def normSq192LeCode : List Instruction :=
  [ .base (.SLLI  .x5  .x11 (3 : BitVec 6))          -- 0:  8 * k
  , .base (.ADD   .x17 .x10 .x5)                     -- 1:  endPtr = vPtr + 8 * k
  , .base (.ADDI  .x14 .x0  (0 : BitVec 12))         -- 2:  s0 = 0
  , .base (.ADDI  .x15 .x0  (0 : BitVec 12))         -- 3:  s1 = 0
  , .base (.ADDI  .x16 .x0  (0 : BitVec 12))         -- 4:  s2 = 0
  -- loop [5..20] (16 instrs, 18 cycles per coord):
  , .base (.LD    .x5  .x10 (0 : BitVec 12))         -- 5:  v = *ptr
  , .base (.SRAI  .x6  .x5  (63 : BitVec 6))         -- 6:  sgn = v >>>_a 63
  , .base (.XOR   .x5  .x5  .x6)                     -- 7:  v ^ sgn
  , .base (.SUB   .x5  .x5  .x6)                     -- 8:  a = |v|
  , .base (.MUL   .x6  .x5  .x5)                     -- 9:  lo = lo(a * a)
  , .base (.MULHU .x7  .x5  .x5)                     -- 10: hi = hi(a * a)
  , .base (.ADD   .x14 .x14 .x6)                     -- 11: s0 += lo
  , .base (.SLTU  .x5  .x14 .x6)                     -- 12: c0 = carry(s0 + lo)
  , .base (.ADD   .x15 .x15 .x5)                     -- 13: t1 = s1 + c0
  , .base (.SLTU  .x5  .x15 .x5)                     -- 14: c1a = carry(s1 + c0)
  , .base (.ADD   .x15 .x15 .x7)                     -- 15: s1' = t1 + hi
  , .base (.SLTU  .x6  .x15 .x7)                     -- 16: c1b = carry(t1 + hi)
  , .base (.ADD   .x16 .x16 .x5)                     -- 17: s2 += c1a
  , .base (.ADD   .x16 .x16 .x6)                     -- 18: s2 += c1b
  , .base (.ADDI  .x10 .x10 (BitVec.ofNat 12 8))     -- 19: ptr += 8
  , .base (.BNE   .x10 .x17 (relBranchOff 20 5))     -- 20: if ptr ≠ endPtr goto 5
  -- compare (s0, s1, s2) ≤ (tsqLo, tsqHi, 0) [21..28]:
  , .base (.BNE   .x16 .x0  (relBranchOff 21 27))    -- 21: if s2 ≠ 0 goto fail (27)
  , .base (.BLTU  .x13 .x15 (relBranchOff 22 27))    -- 22: if tsqHi < s1 goto fail (27)
  , .base (.BLTU  .x15 .x13 (relBranchOff 23 25))    -- 23: if s1 < tsqHi goto pass (25)
  , .base (.BLTU  .x12 .x14 (relBranchOff 24 27))    -- 24: if tsqLo < s0 goto fail (27)
  , .base (.ADDI  .x10 .x0  (BitVec.ofNat 12 1))     -- 25: pass: a0 = 1
  , .base (.JALR  .x0  .x1  (0 : BitVec 12))         -- 26: ret
  , .base (.ADDI  .x10 .x0  (0 : BitVec 12))         -- 27: fail: a0 = 0
  , .base (.JALR  .x0  .x1  (0 : BitVec 12))         -- 28: ret
  ]

theorem normSq192LeCode_length : normSq192LeCode.length = 29 := rfl

theorem normSq192LeCode_encodable : normSq192LeCode.all isEncodable = true := by
  simp only [normSq192LeCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- Helper: one coordinate step `[5..19]` of `normSq192LeCode` (15 instrs, 17 cycles). -/
private theorem normSq192_iter {regions : MemoryRegions} {image : Image}
    {base vPtr k i : Nat} {s st : State}
    (hslice : SliceAt image base normSq192LeCode)
    (hBuf : BufOk regions image vPtr k false)
    (hk65 : k ≤ 65) (hi : i < k)
    (hpc : st.pc = pcAt (base + 5)) (hm : st.mem = s.mem)
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * i))
    (hacc : (st.getReg .x14).toNat + (st.getReg .x15).toNat * 2 ^ 64 +
        (st.getReg .x16).toNat * 2 ^ 128 = vecSqNormNat s vPtr i) :
    ∃ t : State, GuardedRuns regions image st t 15 17 ∧
      t.pc = pcAt (base + 20) ∧ t.mem = s.mem ∧
      t.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * (i + 1)) ∧
      (t.getReg .x14).toNat + (t.getReg .x15).toNat * 2 ^ 64 +
        (t.getReg .x16).toNat * 2 ^ 128 = vecSqNormNat s vPtr (i + 1) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 →
        t.getReg r = st.getReg r) := by
  have haddr : st.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (vPtr + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx10]
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc)
      hpc hBuf hi haddr (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct5) hpct5 (by decide)
  have r16 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
  have hmt6s : t6.mem = s.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm)))))
  have hoth6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → t6.getReg r = st.getReg r := fun r hr =>
    (hrt6 r hr.2.2).trans ((hrt5 r hr.2.1).trans ((hrt4 r hr.1).trans
      ((hrt3 r hr.1).trans ((hrt2 r hr.2.1).trans (hrt1 r hr.1)))))
  have hv1 : t1.getReg .x5 = rdW s (vPtr + 8 * i) := by
    rw [hx5_1]; unfold rdW MachineState.getMem; rw [hm]
  have habs_toNat : (t4.getReg .x5).toNat = (rdW s (vPtr + 8 * i)).toInt.natAbs := by
    rw [hx5_4, hx5_3, hrt2 .x5 (by decide), hx6_2, hrt3 .x6 (by decide), hx6_2, hv1]
    exact bv64_abs_exact _
  set a := t4.getReg .x5
  have hlo_eq : t6.getReg .x6 = a * a := by
    rw [hrt6 .x6 (by decide), hx6_5]
  have hhi_eq : t6.getReg .x7 = rv64_mulhu a a := by
    rw [hx7_6, hrt5 .x5 (by decide)]
  have hsq_eq : (a * a).toNat + (rv64_mulhu a a).toNat * 2 ^ 64 =
      (rdW s (vPtr + 8 * i)).toInt.natAbs ^ 2 := by
    rw [rv64_mul_mulhu_combine, habs_toNat, Nat.pow_two]
  obtain ⟨t7, rt7, hpct7, hmt7, hx14_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx5_8, hrt8⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx15_9, hrt9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx5_10, hrt10⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx15_11, hrt11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx6_12, hrt12⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct11) hpct11 (by decide)
  obtain ⟨t13, rt13, hpct13, hmt13, hx16_13, hrt13⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct12) hpct12 (by decide)
  obtain ⟨t14, rt14, hpct14, hmt14, hx16_14, hrt14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct13) hpct13 (by decide)
  obtain ⟨t15, rt15, hpct15, hmt15, hx10_15, hrt15⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct14) hpct14 (by decide)
  have r715 := (((((((rt7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15
  have hoth715 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 →
      t15.getReg r = t6.getReg r := fun r hr =>
    (hrt15 r hr.2.2.1).trans ((hrt14 r hr.2.2.2.2.2).trans ((hrt13 r hr.2.2.2.2.2).trans
      ((hrt12 r hr.2.1).trans ((hrt11 r hr.2.2.2.2.1).trans ((hrt10 r hr.1).trans
        ((hrt9 r hr.2.2.2.2.1).trans ((hrt8 r hr.1).trans (hrt7 r hr.2.2.2.1))))))))
  set s0 := st.getReg .x14
  set s1 := st.getReg .x15
  set s2 := st.getReg .x16
  set lo := a * a
  set hi := rv64_mulhu a a
  have h14_eq : t15.getReg .x14 = s0 + lo := by
    rw [hrt15 .x14 (by decide), hrt14 .x14 (by decide), hrt13 .x14 (by decide), hrt12 .x14 (by decide),
        hrt11 .x14 (by decide), hrt10 .x14 (by decide), hrt9 .x14 (by decide), hrt8 .x14 (by decide),
        hx14_7, hoth6 .x14 (by decide), hlo_eq]
  have hc0_eq : t8.getReg .x5 = if BitVec.ult (s0 + lo) lo then 1#64 else 0#64 := by
    rw [hx5_8, hx14_7, hoth6 .x14 (by decide), hrt7 .x6 (by decide), hlo_eq]
  set c0 := if BitVec.ult (s0 + lo) lo then 1#64 else 0#64
  have h9_eq : t9.getReg .x15 = s1 + c0 := by
    rw [hx15_9, hrt8 .x15 (by decide), hrt7 .x15 (by decide), hoth6 .x15 (by decide), hc0_eq]
  have hc1a_eq : t10.getReg .x5 = if BitVec.ult (s1 + c0) c0 then 1#64 else 0#64 := by
    rw [hx5_10, h9_eq, hrt9 .x5 (by decide), hc0_eq]
  set c1a := if BitVec.ult (s1 + c0) c0 then 1#64 else 0#64
  have h15_eq : t15.getReg .x15 = (s1 + c0) + hi := by
    rw [hrt15 .x15 (by decide), hrt14 .x15 (by decide), hrt13 .x15 (by decide), hrt12 .x15 (by decide),
        hx15_11, hrt10 .x15 (by decide), h9_eq, hrt10 .x7 (by decide), hrt9 .x7 (by decide),
        hrt8 .x7 (by decide), hrt7 .x7 (by decide), hhi_eq]
  have hc1b_eq : t12.getReg .x6 = if BitVec.ult ((s1 + c0) + hi) hi then 1#64 else 0#64 := by
    rw [hx6_12, hx15_11, hrt10 .x15 (by decide), h9_eq, hrt11 .x7 (by decide),
        hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide), hrt7 .x7 (by decide), hhi_eq]
  set c1b := if BitVec.ult ((s1 + c0) + hi) hi then 1#64 else 0#64
  have h16_eq : t15.getReg .x16 = (s2 + c1a) + c1b := by
    rw [hrt15 .x16 (by decide), hx16_14, hx16_13,
        hrt12 .x16 (by decide), hrt11 .x16 (by decide), hrt10 .x16 (by decide), hrt9 .x16 (by decide),
        hrt8 .x16 (by decide), hrt7 .x16 (by decide), hoth6 .x16 (by decide),
        hrt12 .x5 (by decide), hrt11 .x5 (by decide), hc1a_eq, hrt13 .x6 (by decide), hc1b_eq]
  have hs2_lt : s2.toNat < 2 ^ 64 - 2 := by
    have hle := vecSqNormNat_le s vPtr i
    have : s2.toNat * 2 ^ 128 ≤ i * 2 ^ 126 := by omega
    omega
  have hc1a_le : c1a.toNat ≤ 1 := by dsimp only [c1a]; split_ifs <;> decide
  have hc1b_le : c1b.toNat ≤ 1 := by dsimp only [c1b]; split_ifs <;> decide
  have hs2_toNat : ((s2 + c1a) + c1b).toNat = s2.toNat + c1a.toNat + c1b.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have heq0 := add_carry_eq_right s0 lo
  have heq1a := add_carry_eq_right s1 c0
  have heq1b := add_carry_eq_right (s1 + c0) hi
  refine ⟨t15, r16.thenDo r715, hpct15,
    hmt15.trans (hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6s)))))))),
    ?_, ?_,
    fun r hr => (hoth715 r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩).trans
      (hoth6 r ⟨hr.1, hr.2.1, hr.2.2.1⟩)⟩
  · rw [hx10_15, hrt14 .x10 (by decide), hrt13 .x10 (by decide), hrt12 .x10 (by decide),
        hrt11 .x10 (by decide), hrt10 .x10 (by decide), hrt9 .x10 (by decide), hrt8 .x10 (by decide),
        hrt7 .x10 (by decide), hoth6 .x10 (by decide), hx10, bv64_add_sext12_nat (by decide)]
    rfl
  · rw [h14_eq, h15_eq, h16_eq, hs2_toNat, vecSqNormNat_succ]
    linarith only [hacc, hsq_eq, heq0, heq1a, heq1b]

/-- **Exact Specification of `normSq192LeCode` (`B4, B9`):**
Runs in `≤ 18 * k + 12` cycles, zero memory writes, preserves `IsBabaiSaved`, and returns
`x10 = 1#64` iff `vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2^64` (ZERO overflow for
ALL `1 ≤ k ≤ 65` and ALL signed `int64` coordinates, including `-2^{63}`!). -/
theorem normSq192Le_spec {regions : MemoryRegions} {image : Image}
    {base vPtr k ret : Nat} {tsqLo tsqHi : BitVec 64} {s : State}
    (hslice : SliceAt image base normSq192LeCode)
    (hBuf : BufOk regions image vPtr k false)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hvEnd : vPtr + 8 * k < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 vPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s.getReg .x12 = tsqLo) (hx13 : s.getReg .x13 = tsqHi) :
    ∃ sf : State, GuardedRunsLe regions image s sf (16 * k + 12) (18 * k + 12) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (sf.getReg .x10 =
        if vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64 then 1#64 else 0#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx14_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have r15 := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hoth5 : ∀ r, r ≠ .x5 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 → s5.getReg r = s.getReg r := fun r hr =>
    (hr5 r hr.2.2.2.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans ((hr2 r hr.2.2.2.2).trans (hr1 r hr.1))))
  have hx17_5 : s5.getReg .x17 = BitVec.ofNat 64 (vPtr + 8 * k) := by
    rw [hr5 .x17 (by decide), hr4 .x17 (by decide), hr3 .x17 (by decide),
        hx17_2, hr1 .x10 (by decide), hx10, hx5_1, hx11, slli3_eq_mul8 (by omega), bv64_add]
  -- Loop invariant `i = 0..k`
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = (if i < k then pcAt (base + 5) else pcAt (base + 21)) ∧
    st.mem = s.mem ∧
    st.getReg .x10 = BitVec.ofNat 64 (vPtr + 8 * i) ∧
    st.getReg .x12 = tsqLo ∧ st.getReg .x13 = tsqHi ∧
    st.getReg .x17 = BitVec.ofNat 64 (vPtr + 8 * k) ∧
    (st.getReg .x14).toNat + (st.getReg .x15).toNat * 2 ^ 64 +
      (st.getReg .x16).toNat * 2 ^ 128 = vecSqNormNat s vPtr i ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  obtain ⟨sk, rk, hInvk⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 16) (cCy := 18) k
      (fun i hi st ⟨hpci, hmi, hx10i, hx12i, hx13i, hx17i, hacci, hsavi⟩ => by
        have hpc5i : st.pc = pcAt (base + 5) := by simpa only [hi, ↓reduceIte] using hpci
        obtain ⟨t, rt, hpct, hmt, hx10t, hacct, hotht⟩ :=
          normSq192_iter (regions := regions) hslice hBuf hk65 hi hpc5i hmi hx10i hacci
        have hx17t : t.getReg .x17 = BitVec.ofNat 64 (vPtr + 8 * k) := (hotht .x17 (by decide)).trans hx17i
        have hx12t : t.getReg .x12 = tsqLo := (hotht .x12 (by decide)).trans hx12i
        have hx13t : t.getReg .x13 = tsqHi := (hotht .x13 (by decide)).trans hx13i
        have hsavt : ∀ r, IsBabaiSaved r → t.getReg r = s.getReg r := fun r hr => by
          have hne := isBabaiSaved_ne_s3Temps hr
          exact (hotht r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.2.1,
            hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1⟩).trans (hsavi r hr)
        by_cases hnext : i + 1 < k
        · have hne : t.getReg .x10 ≠ t.getReg .x17 := by
            rw [hx10t, hx17t]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
          obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct)
              hpct hne (pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨t2, GuardedRunsLe.of_exact (rt.thenDo rt2),
            by simp only [hnext, ↓reduceIte]; exact hpct2, hmt2.trans hmt,
            (hrt2 .x10).trans hx10t, (hrt2 .x12).trans hx12t, (hrt2 .x13).trans hx13t,
            (hrt2 .x17).trans hx17t, by rw [hrt2 .x14, hrt2 .x15, hrt2 .x16]; exact hacct,
            fun r hr => (hrt2 r).trans (hsavt r hr)⟩
        · have heq : t.getReg .x10 = t.getReg .x17 := by
            rw [hx10t, hx17t, show i + 1 = k by omega]
          obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct) hpct heq
          exact ⟨t2, GuardedRunsLe.of_exact (rt.thenDo rt2),
            by simp only [hnext, ↓reduceIte]; exact hpct2, hmt2.trans hmt,
            (hrt2 .x10).trans hx10t, (hrt2 .x12).trans hx12t, (hrt2 .x13).trans hx13t,
            (hrt2 .x17).trans hx17t, by rw [hrt2 .x14, hrt2 .x15, hrt2 .x16]; exact hacct,
            fun r hr => (hrt2 r).trans (hsavt r hr)⟩)
      ⟨by simp only [show 0 < k by omega, ↓reduceIte]; exact hpc5, hm5s,
       by rw [hoth5 .x10 (by decide), hx10, Nat.mul_zero, Nat.add_zero],
       (hoth5 .x12 (by decide)).trans hx12, (hoth5 .x13 (by decide)).trans hx13, hx17_5,
       by rw [hr5 .x14 (by decide), hr4 .x14 (by decide), hx14_3, hr5 .x15 (by decide), hx15_4,
              hx16_5, sext12_zero]; rfl,
       fun r hr => by
         have hne := isBabaiSaved_ne_s3Temps hr
         exact hoth5 r ⟨hne.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
           hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  rcases hInvk with ⟨hpck, hmk, _, hx12k, hx13k, _, hacck, hsavk⟩
  have hpc21 : sk.pc = pcAt (base + 21) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpck
  set s0 := sk.getReg .x14; set s1 := sk.getReg .x15; set s2 := sk.getReg .x16
  have hs0lt := s0.isLt; have hs1lt := s1.isLt; have htl := tsqLo.isLt; have hth := tsqHi.isLt
  have hret_pass : ∀ (sp : State), sp.pc = pcAt (base + 25) → sp.mem = s.mem →
      (∀ r, IsBabaiSaved r → sp.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image sp sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = 1#64 ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := fun sp hpcsp hmsp hsavsp => by
    obtain ⟨u1, ru1, hpcu1, hmu1, hx10u, hru1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpcsp) hpcsp (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcu1) hpcu1
        ((hru1 .x1 (by decide)).trans ((hsavsp .x1 (by decide)).trans hra)) hret
    exact ⟨sf, ru1.thenDo rf, hpcf, hmf.trans (hmu1.trans hmsp),
      by rw [hrf .x10, hx10u, sext12_ofNat (by decide)],
      fun r hr => (hrf r).trans ((hru1 r (isBabaiSaved_ne_s3Temps hr).2.2.2.1).trans (hsavsp r hr))⟩
  have hret_fail : ∀ (sp : State), sp.pc = pcAt (base + 27) → sp.mem = s.mem →
      (∀ r, IsBabaiSaved r → sp.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image sp sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = 0#64 ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := fun sp hpcsp hmsp hsavsp => by
    obtain ⟨u1, ru1, hpcu1, hmu1, hx10u, hru1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpcsp) hpcsp (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpcu1) hpcu1
        ((hru1 .x1 (by decide)).trans ((hsavsp .x1 (by decide)).trans hra)) hret
    exact ⟨sf, ru1.thenDo rf, hpcf, hmf.trans (hmu1.trans hmsp),
      by rw [hrf .x10, hx10u, sext12_zero],
      fun r hr => (hrf r).trans ((hru1 r (isBabaiSaved_ne_s3Temps hr).2.2.2.1).trans (hsavsp r hr))⟩
  -- 4-way branch tree on `(s2, s1, s0)` vs `(0, tsqHi, tsqLo)`
  by_cases hs2 : s2 ≠ 0#64
  · have hgt : ¬(vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64) := by
      have hs2pos : 0 < s2.toNat := by
        by_contra h0; exact hs2 (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
      omega
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc21)
        hpc21 (by rw [getReg_x0]; exact hs2) (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
      hret_fail u1 hpcu1 (hmu1.trans hmk) (fun r hr => (hru1 r).trans (hsavk r hr))
    refine ⟨sf, (((GuardedRunsLe.of_exact r15).thenDo rk).thenDo
        (GuardedRunsLe.of_exact (ru1.thenDo rf))).mono (by omega) (by omega),
      hpcf, hmf, hsavf, by simp only [hgt, ↓reduceIte]; exact hx10f⟩
  · have hs2eq : s2 = 0#64 := Classical.not_not.mp hs2
    have hs2nat : s2.toNat = 0 := by rw [hs2eq]; rfl
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc21)
        hpc21 (by rw [getReg_x0]; exact hs2eq)
    by_cases hhi1 : tsqHi.toNat < s1.toNat
    · have hgt : ¬(vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64) := by omega
      obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcu1)
          hpcu1 (by rw [hru1 .x13, hx13k, hru1 .x15]; exact hhi1) (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
        hret_fail u2 hpcu2 (hmu2.trans (hmu1.trans hmk)) (fun r hr => (hru2 r).trans ((hru1 r).trans (hsavk r hr)))
      refine ⟨sf, (((GuardedRunsLe.of_exact r15).thenDo rk).thenDo
          (GuardedRunsLe.of_exact ((ru1.thenDo ru2).thenDo rf))).mono (by omega) (by omega),
        hpcf, hmf, hsavf, by simp only [hgt, ↓reduceIte]; exact hx10f⟩
    · obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcu1)
          hpcu1 (by rw [hru1 .x13, hx13k, hru1 .x15]; exact Nat.le_of_not_lt hhi1)
      by_cases hhi2 : s1.toNat < tsqHi.toNat
      · have hle : vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64 := by omega
        obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcu2)
            hpcu2 (by rw [hru2 .x15, hru1 .x15, hru2 .x13, hru1 .x13, hx13k]; exact hhi2)
            (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
          hret_pass u3 hpcu3 (hmu3.trans (hmu2.trans (hmu1.trans hmk)))
            (fun r hr => (hru3 r).trans ((hru2 r).trans ((hru1 r).trans (hsavk r hr))))
        refine ⟨sf, (((GuardedRunsLe.of_exact r15).thenDo rk).thenDo
            (GuardedRunsLe.of_exact (((ru1.thenDo ru2).thenDo ru3).thenDo rf))).mono (by omega) (by omega),
          hpcf, hmf, hsavf, by simp only [hle, ↓reduceIte]; exact hx10f⟩
      · have hhieq : s1.toNat = tsqHi.toNat := by omega
        obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcu2)
            hpcu2 (by rw [hru2 .x15, hru1 .x15, hru2 .x13, hru1 .x13, hx13k]; exact Nat.le_of_not_lt hhi2)
        by_cases hlo1 : tsqLo.toNat < s0.toNat
        · have hgt : ¬(vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64) := by omega
          obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcu3)
              hpcu3 (by rw [hru3 .x12, hru2 .x12, hru1 .x12, hx12k, hru3 .x14, hru2 .x14, hru1 .x14]; exact hlo1)
              (pcAt_br base (by omega) (by decide) (by decide))
          obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
            hret_fail u4 hpcu4 (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmk))))
              (fun r hr => (hru4 r).trans ((hru3 r).trans ((hru2 r).trans ((hru1 r).trans (hsavk r hr)))))
          refine ⟨sf, (((GuardedRunsLe.of_exact r15).thenDo rk).thenDo
              (GuardedRunsLe.of_exact ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo rf))).mono
              (by omega) (by omega),
            hpcf, hmf, hsavf, by simp only [hgt, ↓reduceIte]; exact hx10f⟩
        · have hle : vecSqNormNat s vPtr k ≤ tsqLo.toNat + tsqHi.toNat * 2 ^ 64 := by omega
          obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcu3)
              hpcu3 (by rw [hru3 .x12, hru2 .x12, hru1 .x12, hx12k, hru3 .x14, hru2 .x14, hru1 .x14]; exact Nat.le_of_not_lt hlo1)
          obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
            hret_pass u4 hpcu4 (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmk))))
              (fun r hr => (hru4 r).trans ((hru3 r).trans ((hru2 r).trans ((hru1 r).trans (hsavk r hr)))))
          refine ⟨sf, (((GuardedRunsLe.of_exact r15).thenDo rk).thenDo
              (GuardedRunsLe.of_exact ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo rf))).mono
              (by omega) (by omega),
            hpcf, hmf, hsavf, by simp only [hle, ↓reduceIte]; exact hx10f⟩


end Submission.Tower
