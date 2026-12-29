import Submission.GenAS18Exp
import Submission.BigIntMulS
import Submission.FPBkzEnumMath

/-!
# Certified RV64IM `as18_proj_norm` (`2285..2434`)

Certifies the projected squared norm subroutine `as18_proj_norm`:
1. Pure integer recurrence `as18Center`, `as18Term`, `as18ProjNorm` and its tight relative +
   additive accuracy bound `as18ProjNorm_err` against `projSqNormQ` for ANY `m ≤ AS18_BETA`
   and ANY `c : Fin m → Int` with `|c u| ≤ 2^32` (using a 3-line rational AM-GM!).
2. `run_as18_proj_norm`: deterministic `GuardedRunsLe` proof that `as18_proj_norm` computes
   `getS sf al.normAccAddr FP_L_W = as18ProjNorm MU D pos m c`, preserves `FPRegs` and all
   memory outside `ProjNormMod al` (disjoint from `B, D, MU`, `BkzLayout`, `diffVec`,
   `curVec`, `avgVec`, `bestNorm`, and the coset table).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 0. General Step & Memory Helpers
-- =====================================================================

theorem step_bge_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (hbr : execInstrBr s (.BGE rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

theorem bv64_toInt_ofNat_lt {a : Nat} (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt = (a : Int) := by
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have ha64 : a < 2 ^ 64 := by omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
  have h : 2 * a < 2 ^ 64 := by omega
  simp only [h, ↓reduceIte]

theorem bv64_toInt_ofInt_abs {x : Int} (hx : |x| ≤ 2 ^ 60) :
    (BitVec.ofInt 64 x).toInt = x := by
  have hlo : -(2 ^ 63 : Int) ≤ x := by
    have h63 : (2 : Int) ^ 60 ≤ (2 : Int) ^ 63 := by decide
    linarith [neg_abs_le x]
  have hhi : x < (2 ^ 63 : Int) := by
    have h63 : (2 : Int) ^ 60 < (2 : Int) ^ 63 := by decide
    linarith [le_abs_self x]
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le]
  · simpa using hlo
  · simpa using hhi

theorem isNotLeafTemp_of_isSReg {r : Reg} (h : IsSReg r) : IsNotLeafTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isCalleeSaved_of_isSReg {r : Reg} (h : IsSReg r) : IsCalleeSaved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsCalleeSaved]

private theorem two_pow_pos_int (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  exact_mod_cast Nat.two_pow_pos n

private theorem two_pow_le_int {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide) h

private theorem two_pow_lt_int {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_lt_pow_right (by decide) h

private theorem getS_add_of_nat_mod {s s' : State} {dst pa pb M : Nat} (hM : 0 < M)
    (hmod : getU s' dst M = (getU s pa M + getU s pb M) % 2 ^ (64 * M))
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M + getS s pb M)
    (hhi : getS s pa M + getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M + getS s pb M := by
  have hint : ((getU s' dst M : Int) - ((getU s pa M : Int) + (getU s pb M : Int))) % (2 ^ (64 * M) : Int) = 0 := by
    rw [hmod]
    have hdiv := Nat.div_add_mod (getU s pa M + getU s pb M) (2 ^ (64 * M))
    set q := (getU s pa M + getU s pb M) / 2 ^ (64 * M)
    set r := (getU s pa M + getU s pb M) % 2 ^ (64 * M)
    have h1 : (r : Int) - ((getU s pa M : Int) + (getU s pb M : Int)) = (2 ^ (64 * M) : Int) * (-(q : Int)) := by
      have hcast : ((2 ^ (64 * M) : Nat) : Int) * (q : Int) + (r : Int) = (getU s pa M : Int) + (getU s pb M : Int) := by
        exact_mod_cast hdiv
      push_cast at hcast; linarith
    rw [h1]; exact Int.mul_emod_right _ _
  exact getS_add_of_mod hM hint hlo hhi

theorem getS_eq_of_getU_eq {s1 s2 : State} {p1 p2 L : Nat}
    (hU : getU s1 p1 L = getU s2 p2 L) :
    getS s1 p1 L = getS s2 p2 L := by
  unfold getS; simp only [hU]

theorem getS_of_rdW_eq {s1 s2 : State} {ptr L : Nat}
    (h : ∀ i < L, rdW s1 (ptr + 8 * i) = rdW s2 (ptr + 8 * i)) :
    getS s1 ptr L = getS s2 ptr L :=
  getS_eq_of_getU_eq (getU_of_rdW_eq h)

theorem getS_eq_zero_of_getU_eq_zero {s : State} {ptr L : Nat}
    (hU : getU s ptr L = 0) : getS s ptr L = 0 := by
  unfold getS; rw [hU]; simp [Nat.two_pow_pos]

theorem memExcept_of_memOnlyIn {s1 s2 : State} {lo hi : Nat}
    (h : MemOnlyIn s1 s2 lo hi) : MemExcept s1 s2 (fun a => InRange a lo hi) :=
  fun a ha hnot => h a ha (by
    unfold InRange at hnot
    by_cases h1 : a < lo
    · exact Or.inl h1
    · exact Or.inr (by omega))

theorem memExcept_of_sd {s1 s2 : State} {addr : Nat}
    (h : ∀ a < 2 ^ 64, a ≠ addr → rdW s2 a = rdW s1 a) :
    MemExcept s1 s2 (fun a => a = addr) :=
  fun a ha hne => h a ha hne

-- =====================================================================
-- 1. Pure Integer Recurrence & Accuracy Bound (`as18ProjNorm`)
-- =====================================================================

/-- Exact integer `center` computed by `as18_proj_norm` at level `u` (scaled by `2^FP_P`):
`c_u * 2^FP_P + ∑_{v = u + 1}^{m - 1} c_v * MU[pos + v][pos + u]`. -/
def as18Center (MU : Nat → Nat → Int) (pos m : Nat) (c : Fin m → Int) (u : Nat) (hu : u < m) : Int :=
  c ⟨u, hu⟩ * (2 : Int) ^ FP_P +
    ∑ v : Fin m, if u < v.val then c v * MU (pos + v.val) (pos + u) else 0

/-- Single-level term added to `NORM_ACC` in `as18_proj_norm`. -/
def as18Term (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat)
    (c : Fin m → Int) (u : Nat) (hu : u < m) : Int :=
  let ctr := as18Center MU pos m c u hu
  (((ctr * ctr) / (2 : Int) ^ FP_P) * D (pos + u)) / (2 : Int) ^ FP_P

/-- Total Q384 projected squared norm computed by `as18_proj_norm`. -/
def as18ProjNorm (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (c : Fin m → Int) : Int :=
  ∑ u : Fin m, as18Term MU D pos m c u.val u.isLt

theorem as18Center_eq_sub_fpCenter (MU : Nat → Nat → Int) (pos m : Nat)
    (c : Fin m → Int) (u : Nat) (hu : u < m) :
    as18Center MU pos m c u hu = c ⟨u, hu⟩ * (2 : Int) ^ FP_P - fpCenter MU pos m c u := by
  unfold as18Center fpCenter; ring

theorem as18Term_nonneg {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat}
    {c : Fin m → Int} (hu : u < m) (hD : 0 ≤ D (pos + u)) :
    0 ≤ as18Term MU D pos m c u hu := by
  unfold as18Term
  have hsq : 0 ≤ as18Center MU pos m c u hu * as18Center MU pos m c u hu := mul_self_nonneg _
  have h1 : 0 ≤ (as18Center MU pos m c u hu * as18Center MU pos m c u hu) / (2 : Int) ^ FP_P :=
    Int.ediv_nonneg hsq (two_pow_pos_int FP_P).le
  exact Int.ediv_nonneg (mul_nonneg h1 hD) (two_pow_pos_int FP_P).le

private theorem int_ediv_le_two_pow {x : Int} {a b c : Nat} (hsum : a = b + c)
    (hx : x ≤ (2 : Int) ^ a) : x / (2 : Int) ^ c ≤ (2 : Int) ^ b := by
  have hpow : (2 : Int) ^ a = (2 : Int) ^ b * (2 : Int) ^ c := by rw [hsum, pow_add]
  exact Int.ediv_le_of_le_mul (two_pow_pos_int c) (by rwa [← hpow])

private theorem two_pow_mul_two_pow_int {a b c : Nat} (h : a + b = c) :
    (2 : Int) ^ a * (2 : Int) ^ b = (2 : Int) ^ c := by
  rw [← pow_add, h]

theorem as18ProjNorm_nonneg {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat}
    {c : Fin m → Int} (hD : ∀ u < m, 0 ≤ D (pos + u)) :
    0 ≤ as18ProjNorm MU D pos m c :=
  Finset.sum_nonneg fun u _ => as18Term_nonneg u.isLt (hD u.val u.isLt)

private theorem as18Center_abs_le {k pos m u : Nat} {MU : Nat → Nat → Int} {c : Fin m → Int}
    (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hu : u < m)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420)
    (hc_abs : ∀ v : Fin m, |c v| ≤ 2 ^ 60) :
    |as18Center MU pos m c u hu| ≤ (2 : Int) ^ 488 := by
  have h1 : |as18Center MU pos m c u hu| ≤ |c ⟨u, hu⟩ * (2 : Int) ^ FP_P| +
      ∑ w : Fin m, |if u < w.val then c w * MU (pos + w.val) (pos + u) else 0| := by
    unfold as18Center
    have ha := abs_add_le (c ⟨u, hu⟩ * (2 : Int) ^ FP_P)
      (∑ w : Fin m, if u < w.val then c w * MU (pos + w.val) (pos + u) else 0)
    have hb := Finset.abs_sum_le_sum_abs
      (fun w : Fin m => if u < w.val then c w * MU (pos + w.val) (pos + u) else 0) Finset.univ
    exact ha.trans (add_le_add le_rfl hb)
  have hcu : |c ⟨u, hu⟩ * (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 482 := by
    rw [abs_mul, abs_of_pos (two_pow_pos_int FP_P)]
    have ha := mul_le_mul_of_nonneg_right (hc_abs ⟨u, hu⟩) (two_pow_pos_int FP_P).le
    have hpow : (2 : Int) ^ 60 * (2 : Int) ^ FP_P = (2 : Int) ^ (60 + FP_P) :=
      two_pow_mul_two_pow_int rfl
    have hb : (2 : Int) ^ (60 + FP_P) ≤ (2 : Int) ^ 482 := two_pow_le_int (by decide)
    exact (ha.trans_eq hpow).trans hb
  have h2 : ∑ w : Fin m, |if u < w.val then c w * MU (pos + w.val) (pos + u) else 0| ≤
      (m : Int) * (2 : Int) ^ 480 := by
    calc ∑ w : Fin m, |if u < w.val then c w * MU (pos + w.val) (pos + u) else 0|
        ≤ ∑ _w : Fin m, (2 : Int) ^ 480 := Finset.sum_le_sum fun w _ => by
          split_ifs with hw
          · rw [abs_mul]
            have hmul := mul_le_mul (hc_abs w) (hMU_abs (pos + w.val) (pos + u) (by have := w.isLt; omega) (by omega)).le (abs_nonneg _) (two_pow_pos_int 60).le
            exact hmul.trans_eq (two_pow_mul_two_pow_int (a := 60) (b := 420) (c := 480) rfl)
          · simp [(two_pow_pos_int 480).le]
      _ = (m : Int) * (2 : Int) ^ 480 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm44 : (m : Int) ≤ 44 := by unfold AS18_BETA at hm; omega
  have h480 : (2 : Int) ^ 480 ≤ (2 : Int) ^ 482 := two_pow_le_int (by decide)
  have h64 : (64 : Int) * (2 : Int) ^ 482 = (2 : Int) ^ 488 := by
    have h6 : (64 : Int) = (2 : Int) ^ 6 := by decide
    rw [h6]; exact two_pow_mul_two_pow_int (a := 6) (b := 482) (c := 488) rfl
  have h45 : (1 + (m : Int)) * (2 : Int) ^ 482 ≤ (64 : Int) * (2 : Int) ^ 482 :=
    mul_le_mul_of_nonneg_right (by omega) (two_pow_pos_int 482).le
  have hsum_le : (m : Int) * (2 : Int) ^ 480 ≤ (m : Int) * (2 : Int) ^ 482 :=
    mul_le_mul_of_nonneg_left h480 (by omega)
  have hcomb : |as18Center MU pos m c u hu| ≤ (1 + (m : Int)) * (2 : Int) ^ 482 := by
    rw [add_mul, one_mul]; exact h1.trans (add_le_add hcu (h2.trans hsum_le))
  exact (hcomb.trans h45).trans_eq h64

/-- Tight relative + additive accuracy of `as18Term` against `(c_u - exactCenter_u)^2 * gsSqQ B (pos + u)`. -/
theorem as18Term_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m u : Nat} (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hu : u < m)
    (hgs_ub : gsSqQ B (pos + u) (by omega) ≤ (2 : ℚ) ^ 108 * gsSqQ B pos (by omega))
    {c : Fin m → Int} (hc : ∀ v : Fin m, |c v| ≤ 2 ^ 60) :
    |(as18Term MU D pos m c u hu : ℚ) / (2 : ℚ) ^ FP_P -
      ((c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu) ^ 2 * gsSqQ B (pos + u) (by omega)| ≤
      (1 / (2 : ℚ) ^ 29) *
        (((c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu) ^ 2 * gsSqQ B (pos + u) (by omega)) +
      (1 / (2 : ℚ) ^ 94) * gsSqQ B pos (by omega) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hgs_pos : 0 < gsSqQ B pos (by omega) := (bStar_props B inv.hdet pos (by omega)).2.1
  have hgs_u_pos : 0 < gsSqQ B (pos + u) (by omega) := (bStar_props B inv.hdet (pos + u) (by omega)).2.1
  obtain ⟨hDu_lo, hDu_hi, hDu_pos⟩ := fp_D_pos_576 hk inv (by omega : pos + u < k)
  set a : ℚ := (as18Center MU pos m c u hu : ℚ) / (2 : ℚ) ^ FP_P
  set b : ℚ := (c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu
  set δ : ℚ := a - b
  -- Step 1: |δ| ≤ 1 / 2^124
  have hδ : |δ| ≤ 1 / (2 : ℚ) ^ 124 := by
    have hdiff_eq : δ = ∑ v : Fin m, if u < v.val then
        (c v : ℚ) * ((MU (pos + v.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
          gsMuQ B (pos + v.val) (pos + u) (by omega) (by omega)) else 0 := by
      dsimp only [δ, a, b]
      unfold as18Center exactCenter
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hP_pos), Finset.sum_div, sub_neg_eq_add,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hdiff_eq]
    calc |∑ v : Fin m, if u < v.val then
            (c v : ℚ) * ((MU (pos + v.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
              gsMuQ B (pos + v.val) (pos + u) (by omega) (by omega)) else 0|
        ≤ ∑ v : Fin m, |if u < v.val then
            (c v : ℚ) * ((MU (pos + v.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
              gsMuQ B (pos + v.val) (pos + u) (by omega) (by omega)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin m, (2 : ℚ) ^ 60 * (4 / (2 : ℚ) ^ 192) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hv
          · rw [abs_mul]
            have hcv : |(c v : ℚ)| ≤ (2 : ℚ) ^ 60 := by exact_mod_cast hc v
            have hmu_err := inv.hMU_err (pos + v.val) (pos + u) (by omega) (by omega)
            have h8 := pow8_div_powP_le (a := pos + u) (by omega)
            have h4 : 4 * ((8 : ℚ) ^ (pos + u) / (2 : ℚ) ^ FP_P) ≤ 4 / (2 : ℚ) ^ 192 := by
              have := mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℚ) ≤ 4)
              rwa [mul_one_div] at this
            exact mul_le_mul hcv (hmu_err.trans h4) (abs_nonneg _) (by positivity)
          · rw [abs_zero]; positivity
      _ = (m : ℚ) * ((2 : ℚ) ^ 60 * (4 / (2 : ℚ) ^ 192)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (64 : ℚ) * ((2 : ℚ) ^ 60 * (4 / (2 : ℚ) ^ 192)) := by
          have hm64 : (m : ℚ) ≤ 64 := by unfold AS18_BETA at hm; exact_mod_cast (show m ≤ 64 by omega)
          exact mul_le_mul_of_nonneg_right hm64 (by positivity)
      _ = 1 / (2 : ℚ) ^ 124 := by
          have hpow : (2 : ℚ) ^ 192 = (64 : ℚ) * (2 : ℚ) ^ 60 * 4 * (2 : ℚ) ^ 124 := by
            have h64 : (64 : ℚ) = (2 : ℚ) ^ 6 := by norm_num
            have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
            rw [h64, h4, ← pow_add, ← pow_add, ← pow_add]
          rw [hpow]; field_simp
  -- Step 2: |a^2 - b^2| ≤ (1 / 2^30) * b^2 + (2^30 + 1) / 2^248 via rational AM-GM
  have hsq_err : |a ^ 2 - b ^ 2| ≤ (1 / (2 : ℚ) ^ 30) * b ^ 2 + ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 := by
    have hab : a ^ 2 - b ^ 2 = 2 * b * δ + δ ^ 2 := by dsimp only [δ]; ring
    have htri : |a ^ 2 - b ^ 2| ≤ 2 * |b| * |δ| + |δ| ^ 2 := by
      rw [hab]
      calc |2 * b * δ + δ ^ 2| ≤ |2 * b * δ| + |δ ^ 2| := abs_add_le _ _
        _ = 2 * |b| * |δ| + |δ| ^ 2 := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2), abs_pow]
    have hamgm : 2 * |b| * |δ| ≤ (1 / (2 : ℚ) ^ 30) * b ^ 2 + (2 : ℚ) ^ 30 * |δ| ^ 2 := by
      have hnn : (0 : ℚ) ≤ (|b| / (2 : ℚ) ^ 15 - (2 : ℚ) ^ 15 * |δ|) ^ 2 := sq_nonneg _
      have hexp : (|b| / (2 : ℚ) ^ 15 - (2 : ℚ) ^ 15 * |δ|) ^ 2 =
          (1 / (2 : ℚ) ^ 30) * b ^ 2 + (2 : ℚ) ^ 30 * |δ| ^ 2 - 2 * |b| * |δ| := by
        have hsqb : |b| ^ 2 = b ^ 2 := sq_abs b
        ring_nf; rw [hsqb]; norm_num; ring
      linarith
    have hδsq : |δ| ^ 2 ≤ 1 / (2 : ℚ) ^ 248 := by
      have h1 := mul_le_mul hδ hδ (abs_nonneg _) (by positivity)
      rw [← sq] at h1
      have h248 : (1 / (2 : ℚ) ^ 124) * (1 / (2 : ℚ) ^ 124) = 1 / (2 : ℚ) ^ 248 := by
        rw [one_div_mul_one_div, ← pow_add]
      linarith
    have hcomb : ((2 : ℚ) ^ 30 + 1) * |δ| ^ 2 ≤ ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hδsq (by positivity)
    linarith
  -- Step 3: Floor-truncation bounds for `q1 = (ctr^2) / 2^FP_P` and `q2 = (q1 * D_u) / 2^FP_P`
  set ctr := as18Center MU pos m c u hu
  set q1 : Int := (ctr * ctr) / (2 : Int) ^ FP_P
  set q2 : Int := (q1 * D (pos + u)) / (2 : Int) ^ FP_P
  have hq1_le : (q1 : ℚ) / (2 : ℚ) ^ FP_P ≤ a ^ 2 := by
    have h1 : q1 * (2 : Int) ^ FP_P ≤ ctr * ctr := by
      have hdiv := Int.mul_ediv_add_emod (ctr * ctr) ((2 : Int) ^ FP_P)
      have hmod := Int.emod_nonneg (ctr * ctr) (by positivity : (2 : Int) ^ FP_P ≠ 0)
      linarith
    have h1q : (q1 : ℚ) * (2 : ℚ) ^ FP_P ≤ (ctr : ℚ) * (ctr : ℚ) := by exact_mod_cast h1
    dsimp only [a]; rw [sq, div_mul_div_comm, div_le_div_iff₀ hP_pos (by positivity)]
    nlinarith
  have hq1_ge : a ^ 2 - 1 / (2 : ℚ) ^ FP_P ≤ (q1 : ℚ) / (2 : ℚ) ^ FP_P := by
    have h1 : ctr * ctr < (q1 + 1) * (2 : Int) ^ FP_P := by
      have hdiv := Int.mul_ediv_add_emod (ctr * ctr) ((2 : Int) ^ FP_P)
      have hmod := Int.emod_lt_of_pos (ctr * ctr) (by positivity : (0 : Int) < (2 : Int) ^ FP_P)
      linarith
    have h1q : (ctr : ℚ) * (ctr : ℚ) ≤ ((q1 : ℚ) + 1) * (2 : ℚ) ^ FP_P := by exact_mod_cast h1.le
    have hP2 : (0 : ℚ) < (2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P := by positivity
    rw [← sub_nonneg]
    have heq : (q1 : ℚ) / (2 : ℚ) ^ FP_P - (a ^ 2 - 1 / (2 : ℚ) ^ FP_P) =
        (((q1 : ℚ) + 1) * (2 : ℚ) ^ FP_P - (ctr : ℚ) * (ctr : ℚ)) / ((2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P) := by
      dsimp only [a]; field_simp; ring
    rw [heq]; exact div_nonneg (by linarith) hP2.le
  have hq1_nn : (0 : ℚ) ≤ (q1 : ℚ) / (2 : ℚ) ^ FP_P :=
    div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_self_nonneg ctr) (by positivity)) hP_pos.le
  have hq2_le : (q2 : ℚ) / (2 : ℚ) ^ FP_P ≤ ((q1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) := by
    have h1 : q2 * (2 : Int) ^ FP_P ≤ q1 * D (pos + u) := by
      have hdiv := Int.mul_ediv_add_emod (q1 * D (pos + u)) ((2 : Int) ^ FP_P)
      have hmod := Int.emod_nonneg (q1 * D (pos + u)) (by positivity : (2 : Int) ^ FP_P ≠ 0)
      linarith
    have h1q : (q2 : ℚ) * (2 : ℚ) ^ FP_P ≤ (q1 : ℚ) * (D (pos + u) : ℚ) := by exact_mod_cast h1
    rw [div_mul_div_comm, div_le_div_iff₀ hP_pos (by positivity)]
    nlinarith
  have hq2_ge : ((q1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) - 1 / (2 : ℚ) ^ FP_P ≤
      (q2 : ℚ) / (2 : ℚ) ^ FP_P := by
    have h1 : q1 * D (pos + u) < (q2 + 1) * (2 : Int) ^ FP_P := by
      have hdiv := Int.mul_ediv_add_emod (q1 * D (pos + u)) ((2 : Int) ^ FP_P)
      have hmod := Int.emod_lt_of_pos (q1 * D (pos + u)) (by positivity : (0 : Int) < (2 : Int) ^ FP_P)
      linarith
    have h1q : (q1 : ℚ) * (D (pos + u) : ℚ) ≤ ((q2 : ℚ) + 1) * (2 : ℚ) ^ FP_P := by exact_mod_cast h1.le
    have hP2 : (0 : ℚ) < (2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P := by positivity
    rw [← sub_nonneg]
    have heq : (q2 : ℚ) / (2 : ℚ) ^ FP_P - ((q1 : ℚ) / (2 : ℚ) ^ FP_P * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) - 1 / (2 : ℚ) ^ FP_P) =
        (((q2 : ℚ) + 1) * (2 : ℚ) ^ FP_P - (q1 : ℚ) * (D (pos + u) : ℚ)) / ((2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P) := by
      field_simp; ring
    rw [heq]; exact div_nonneg (by linarith) hP2.le
  -- Step 4: Combine upper and lower bounds on q2 / 2^FP_P
  have hDu_nn : (0 : ℚ) ≤ (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P :=
    div_nonneg (by exact_mod_cast hDu_pos.le) hP_pos.le
  have hP384 : (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 384 := rfl
  -- Lower bound on gsSqQ B pos: ≥ 1 / 2^29 (from LLL basis integer determinant ≥ 1)
  have hgs_lb : 1 / (2 : ℚ) ^ 29 ≤ gsSqQ B pos (by omega) := by
    have halpha : (339 / 250 : ℚ) ^ pos ≤ (2 : ℚ) ^ 29 := by
      have h1 : (339 / 250 : ℚ) ^ pos ≤ (339 / 250 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (339 / 250 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 29 := by norm_num
      exact h1.trans h2
    have hlo := fp_gsSqQ_lower inv (by omega : pos < k)
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 29 * gsSqQ B pos (by omega) :=
      hlo.trans (mul_le_mul_of_nonneg_right halpha hgs_pos.le)
    rw [div_le_iff₀ (by positivity)]; linarith
  -- Numeric inequalities
  have hnum1 : ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 * (2 : ℚ) ^ 108 ≤ 1 / (2 : ℚ) ^ 104 := by
    have hpow : (2 : ℚ) ^ 248 = (2 : ℚ) ^ 36 * (2 : ℚ) ^ 108 * (2 : ℚ) ^ 104 := by
      rw [← pow_add, ← pow_add]
    have h36 : ((2 : ℚ) ^ 30 + 1) ≤ (2 : ℚ) ^ 36 := by norm_num
    rw [hpow]
    have hpos3 : (0 : ℚ) < (2 : ℚ) ^ 104 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos3]
    have hmul : ((2 : ℚ) ^ 30 + 1) * ((2 : ℚ) ^ 108 * (2 : ℚ) ^ 104) ≤
        (2 : ℚ) ^ 36 * ((2 : ℚ) ^ 108 * (2 : ℚ) ^ 104) :=
      mul_le_mul_of_nonneg_right h36 (by positivity)
    linarith
  have hnum2 : (1 / (2 : ℚ) ^ 384) * (2 : ℚ) ^ 108 ≤ 1 / (2 : ℚ) ^ 104 := by
    have hpow : (2 : ℚ) ^ 384 = (2 : ℚ) ^ 172 * (2 : ℚ) ^ 108 * (2 : ℚ) ^ 104 := by
      rw [← pow_add, ← pow_add]
    have h172 : (1 : ℚ) ≤ (2 : ℚ) ^ 172 := one_le_pow₀ (by norm_num)
    rw [hpow, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h172 (show (0 : ℚ) ≤ (2 : ℚ) ^ 108 * (2 : ℚ) ^ 104 by positivity)
    linarith
  have hnum3 : 1 / (2 : ℚ) ^ 384 ≤ (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := by
    calc 1 / (2 : ℚ) ^ 384
        ≤ (1 / (2 : ℚ) ^ 104) * (1 / (2 : ℚ) ^ 29) := by
          rw [one_div_mul_one_div, ← pow_add, one_div_le_one_div (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := mul_le_mul_of_nonneg_left hgs_lb (by positivity)
  have h192_le : 1 / (2 : ℚ) ^ 192 ≤ 1 / (2 : ℚ) ^ 31 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  -- Assemble upper & lower bounds using abstract names so linarith never reduces large powers!
  have hsq_abs := abs_le.mp hsq_err
  have hq2_eq : (as18Term MU D pos m c u hu : ℚ) = (q2 : ℚ) := rfl
  rw [hq2_eq, abs_le]
  have h5 : 5 * (1 / (2 : ℚ) ^ 104) ≤ 1 / (2 : ℚ) ^ 94 := by
    have h104 : (2 : ℚ) ^ 104 = (2 : ℚ) ^ 10 * (2 : ℚ) ^ 94 := by rw [← pow_add]
    have h5' : (5 : ℚ) ≤ (2 : ℚ) ^ 10 := by norm_num
    rw [h104, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h5' (show (0 : ℚ) ≤ (2 : ℚ) ^ 94 by positivity)
    linarith
  have hadd_err : (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248) * gsSqQ B (pos + u) (by omega) ≤
      (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := by
    calc (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248) * gsSqQ B (pos + u) (by omega)
        ≤ (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248) * ((2 : ℚ) ^ 108 * gsSqQ B pos (by omega)) :=
          mul_le_mul_of_nonneg_left hgs_ub (by positivity)
      _ = (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 * (2 : ℚ) ^ 108) * gsSqQ B pos (by omega) := by ring
      _ ≤ (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := mul_le_mul_of_nonneg_right hnum1 hgs_pos.le
  have htrunc_err : (1 / (2 : ℚ) ^ FP_P) * gsSqQ B (pos + u) (by omega) ≤
      (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := by
    rw [hP384]
    calc (1 / (2 : ℚ) ^ 384) * gsSqQ B (pos + u) (by omega)
        ≤ (1 / (2 : ℚ) ^ 384) * ((2 : ℚ) ^ 108 * gsSqQ B pos (by omega)) :=
          mul_le_mul_of_nonneg_left hgs_ub (by positivity)
      _ = ((1 / (2 : ℚ) ^ 384) * (2 : ℚ) ^ 108) * gsSqQ B pos (by omega) := by ring
      _ ≤ (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega) := mul_le_mul_of_nonneg_right hnum2 hgs_pos.le
  set E104 : ℚ := (1 / (2 : ℚ) ^ 104) * gsSqQ B pos (by omega)
  set E94 : ℚ := (1 / (2 : ℚ) ^ 94) * gsSqQ B pos (by omega)
  set DuQ : ℚ := (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P
  set Q1 : ℚ := (q1 : ℚ) / (2 : ℚ) ^ FP_P
  set Q2 : ℚ := (q2 : ℚ) / (2 : ℚ) ^ FP_P
  set GsU : ℚ := gsSqQ B (pos + u) (by omega)
  have hE104_nn : 0 ≤ E104 := by positivity
  have h5E : 5 * E104 ≤ E94 := by
    dsimp only [E104, E94]
    have := mul_le_mul_of_nonneg_right h5 hgs_pos.le
    linarith
  have hDu_lb : (1 - 1 / (2 : ℚ) ^ 31) * GsU ≤ DuQ := by
    have := mul_le_mul_of_nonneg_right h192_le hgs_u_pos.le; linarith
  have hDu_ub : DuQ ≤ (1 + 1 / (2 : ℚ) ^ 31) * GsU := by
    have := mul_le_mul_of_nonneg_right h192_le hgs_u_pos.le; linarith
  have hDu_le2 : DuQ ≤ 2 * GsU := by
    have : (1 + 1 / (2 : ℚ) ^ 31 : ℚ) ≤ 2 := by norm_num
    exact hDu_ub.trans (mul_le_mul_of_nonneg_right this hgs_u_pos.le)
  have hP_lb : 1 / (2 : ℚ) ^ FP_P ≤ E104 := by dsimp only [E104]; rwa [hP384]
  constructor
  · -- Lower bound
    have hq1_lb : (1 - 1 / (2 : ℚ) ^ 30) * b ^ 2 - (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 + 1 / (2 : ℚ) ^ FP_P) ≤ Q1 := by linarith
    have hmul_lb := mul_le_mul_of_nonneg_right hq1_lb hDu_nn
    have hb_part : (1 - 1 / (2 : ℚ) ^ 29) * (b ^ 2 * GsU) ≤ (1 - 1 / (2 : ℚ) ^ 30) * b ^ 2 * DuQ := by
      have h1 : (1 - 1 / (2 : ℚ) ^ 29 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 30) * (1 - 1 / (2 : ℚ) ^ 31) := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hDu_lb (show (0 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 30) * b ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℚ) ≤ b ^ 2 * GsU by positivity)
      linarith
    have herr_part : (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 + 1 / (2 : ℚ) ^ FP_P) * DuQ ≤ 4 * E104 := by
      have h1 := mul_le_mul_of_nonneg_left hDu_le2 (by positivity : (0 : ℚ) ≤ ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 + 1 / (2 : ℚ) ^ FP_P)
      linarith
    linarith
  · -- Upper bound
    have hq1_ub : Q1 ≤ (1 + 1 / (2 : ℚ) ^ 30) * b ^ 2 + ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248 := by linarith
    have hmul_ub := mul_le_mul_of_nonneg_right hq1_ub hDu_nn
    have hb_part : (1 + 1 / (2 : ℚ) ^ 30) * b ^ 2 * DuQ ≤ (1 + 1 / (2 : ℚ) ^ 29) * (b ^ 2 * GsU) := by
      have h1 : (1 + 1 / (2 : ℚ) ^ 30 : ℚ) * (1 + 1 / (2 : ℚ) ^ 31) ≤ 1 + 1 / (2 : ℚ) ^ 29 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hDu_ub (show (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 30) * b ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℚ) ≤ b ^ 2 * GsU by positivity)
      linarith
    have herr_part : (((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248) * DuQ ≤ 2 * E104 := by
      have h1 := mul_le_mul_of_nonneg_left hDu_le2 (by positivity : (0 : ℚ) ≤ ((2 : ℚ) ^ 30 + 1) / (2 : ℚ) ^ 248)
      linarith
    linarith

/-- Total accuracy of `as18ProjNorm` against `projSqNormQ`:
`|(as18ProjNorm : ℚ) / 2^FP_P - projSqNormQ| ≤ (1 / 2^29) * projSqNormQ + (1 / 2^88) * gsSqQ B pos`. -/
theorem as18ProjNorm_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hpos : pos < k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA)
    (hgs_ub : ∀ u (hu : u < m), gsSqQ B (pos + u) (by omega) ≤ (2 : ℚ) ^ 108 * gsSqQ B pos hpos)
    {c : Fin m → Int} (hc : ∀ v : Fin m, |c v| ≤ 2 ^ 60) :
    |(as18ProjNorm MU D pos m c : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop c| ≤
      (1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m hstop c + (1 / (2 : ℚ) ^ 88) * gsSqQ B pos hpos := by
  have hgs_pos : 0 < gsSqQ B pos hpos := (bStar_props B inv.hdet pos hpos).2.1
  have hsub : (as18ProjNorm MU D pos m c : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop c =
      ∑ u : Fin m, ((as18Term MU D pos m c u.val u.isLt : ℚ) / (2 : ℚ) ^ FP_P -
        ((c u : ℚ) - exactCenter B pos m hstop c u.val u.isLt) ^ 2 * gsSqQ B (pos + u.val) (by have := u.isLt; omega)) := by
    unfold as18ProjNorm projSqNormQ
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 2; unfold exactCenter; ring_nf
  rw [hsub]
  calc |∑ u : Fin m, ((as18Term MU D pos m c u.val u.isLt : ℚ) / (2 : ℚ) ^ FP_P -
          ((c u : ℚ) - exactCenter B pos m hstop c u.val u.isLt) ^ 2 * gsSqQ B (pos + u.val) (by have := u.isLt; omega))|
      ≤ ∑ u : Fin m, |(as18Term MU D pos m c u.val u.isLt : ℚ) / (2 : ℚ) ^ FP_P -
          ((c u : ℚ) - exactCenter B pos m hstop c u.val u.isLt) ^ 2 * gsSqQ B (pos + u.val) (by have := u.isLt; omega)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin m, ((1 / (2 : ℚ) ^ 29) *
          (((c u : ℚ) - exactCenter B pos m hstop c u.val u.isLt) ^ 2 * gsSqQ B (pos + u.val) (by have := u.isLt; omega)) +
          (1 / (2 : ℚ) ^ 94) * gsSqQ B pos hpos) :=
        Finset.sum_le_sum fun u _ => as18Term_err hk inv hstop hm u.isLt (hgs_ub u.val u.isLt) hc
    _ = (1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m hstop c +
          (m : ℚ) * ((1 / (2 : ℚ) ^ 94) * gsSqQ B pos hpos) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 2
        unfold projSqNormQ exactCenter
        refine Finset.sum_congr rfl fun u _ => ?_; ring_nf
    _ ≤ (1 / (2 : ℚ) ^ 29) * projSqNormQ B pos m hstop c + (1 / (2 : ℚ) ^ 88) * gsSqQ B pos hpos := by
        have hm64 : (m : ℚ) ≤ 64 := by unfold AS18_BETA at hm; exact_mod_cast (show m ≤ 64 by omega)
        have h64 : (64 : ℚ) * (1 / (2 : ℚ) ^ 94) = 1 / (2 : ℚ) ^ 88 := by
          have h94 : (2 : ℚ) ^ 94 = 64 * (2 : ℚ) ^ 88 := by
            have : (64 : ℚ) = (2 : ℚ) ^ 6 := by norm_num
            rw [this, ← pow_add]
          rw [h94]; field_simp
        have hle : (m : ℚ) * ((1 / (2 : ℚ) ^ 94) * gsSqQ B pos hpos) ≤
            (64 : ℚ) * ((1 / (2 : ℚ) ^ 94) * gsSqQ B pos hpos) :=
          mul_le_mul_of_nonneg_right hm64 (by positivity)
        linarith

-- =====================================================================
-- 2. Reusable 3-Instruction Address Helper (`LUI rd, 1; ADDI rd, rd, imm; ADD rd, x28, rd`)
-- =====================================================================

/-- Helper for `LUI rd, 1; ADDI rd, rd, imm; ADD rd, x28, rd` when `2048 ≤ imm < 4096`. -/
theorem step_lui1_addi_add_ex {regions : MemoryRegions} {s : State} {idx base imm : Nat}
    {rd : Reg}
    (hidx : idx + 3 < 2 ^ 40)
    (himm1 : 2048 ≤ imm) (himm2 : imm < 4096)
    (hrd : rd ≠ .x0) (hrd28 : rd ≠ .x28)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 base)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LUI rd (1 : BitVec 20))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI rd rd (BitVec.ofNat 12 imm))))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x28 rd))) :
    ∃ sf : State, GuardedRunsLe regions s sf 3 3 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) ∧
      sf.mem = s.mem ∧
      sf.getReg rd = BitVec.ofNat 64 (base + imm) ∧
      (∀ r, r ≠ rd → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hrd1, hr1⟩ := step_alu_ex (regions := regions) (s := s)
    (idx := idx) (rd := rd) (val := BitVec.ofNat 64 4096) (by omega) hpc hd0 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rfl) hrd
  have hval2 : BitVec.ofNat 64 4096 + signExtend12 (BitVec.ofNat 12 imm) = BitVec.ofNat 64 imm := by
    apply BitVec.eq_of_toInt_eq
    have hsext : (signExtend12 (BitVec.ofNat 12 imm)).toInt = (imm : Int) - 4096 := by
      unfold signExtend12
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 from rfl, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hmod : imm % 2 ^ 12 = imm := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hlt : ¬ (2 * imm < 2 ^ 12) := by omega
      simp only [hlt, ↓reduceIte]
      have hsub : ((imm : Int) - ((2 ^ 12 : Nat) : Int)) = (imm : Int) - 4096 := by norm_num
      rw [hsub]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have h4096 : (BitVec.ofNat 64 4096).toInt = 4096 := by decide
    have himm64 : (BitVec.ofNat 64 imm).toInt = (imm : Int) := bv64_toInt_ofNat_lt (by omega)
    rw [BitVec.toInt_add, h4096, hsext, himm64]
    have hsum : (4096 : Int) + ((imm : Int) - 4096) = (imm : Int) := by ring
    rw [hsum, Int.bmod_eq_of_le]
    · have : (0 : Int) ≤ (2 ^ 63 : Nat) := by positivity
      simp
    · have : (4096 : Int) ≤ (2 ^ 63 : Nat) := by decide
      simpa using (show (imm : Int) < ((2 ^ 63 : Nat) : Int) by omega)
  obtain ⟨s2, r2, hpc2, hm2, hrd2, hr2⟩ := step_alu_ex (regions := regions) (s := s1)
    (idx := idx + 1) (rd := rd) (val := BitVec.ofNat 64 imm) (by omega) hpc1 hd1 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hrd1, hval2]) hrd
  obtain ⟨s3, r3, hpc3, hm3, hrd3, hr3⟩ := step_add_nat_ex (regions := regions) (s := s2)
    (idx := idx + 2) (rd := rd) (rs1 := .x28) (rs2 := rd) (a := base) (b := imm)
    (by omega) hpc2 hd2 ((hr2 .x28 hrd28.symm).trans ((hr1 .x28 hrd28.symm).trans hx28)) hrd2 hrd
  exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
    (by omega) (by simp only [instructionCycles]; omega), by rw [hpc3], hm3.trans (hm2.trans hm1), hrd3,
    fun r hr => (hr3 r hr).trans ((hr2 r hr).trans (hr1 r hr))⟩

-- =====================================================================
-- 3. Memory Footprint & Helpers for `as18_proj_norm`
-- =====================================================================

/-- Exact memory addresses modified by `as18_proj_norm` (`2285..2434`). -/
def ProjNormMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_RA_SUB ∨
  a = al.as18Base + OFF_AS18_U ∨
  a = al.as18Base + OFF_AS18_V ∨
  InRange a al.normAccAddr (al.normAccAddr + 8 * FP_L_W) ∨
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
  InRange a al.tmp2Addr (al.tmp2Addr + 16 * FP_L_W) ∨
  MulsHdr al.bl.lay.sb a ∨
  InRange a (al.bl.lay.tb + 9 * (8 * FP_L_W)) (al.bl.lay.tb + 11 * (8 * FP_L_W))

/-- Tighter footprint for the body of `pn_v_loop` (only `center` and `tmp1`). -/
private def PnVBodyMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)

/-- Tighter footprint for `pn_v_loop` (`OFF_AS18_V`, `center`, `tmp1`; preserves `U`, `RA_SUB`, `NORM_ACC`). -/
private def PnVMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_V ∨ PnVBodyMod al a

private theorem pnVMod_subset_projNormMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : PnVMod al a) : ProjNormMod al a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- `ProjNormMod` never touches `bBase..sbEnd` (which holds `B, D, MU`) or `bkzBase..bkzEnd` or
AS18 header fields `< 96` (except `8 = RA_SUB`) or `diffVec`/`curVec`/`avgVec`/`bestNorm`/table. -/
theorem projNormMod_disjoint_range {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    (∀ a, al.bl.lay.bBase ≤ a → a < al.bl.bkzEnd → ¬ProjNormMod al a) ∧
    (∀ a, al.as18Base + 16 ≤ a → a < al.as18Base + 96 → ¬ProjNormMod al a) ∧
    (∀ a, al.as18Base + 112 ≤ a → a < al.as18Base + OFF_AS18_NORM_ACC → ¬ProjNormMod al a) := by
  have htb : al.bl.lay.tb = al.bl.lay.sb + 256 := rfl
  have hslot : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by
    unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
  have hb_end : al.bl.lay.bBase ≤ al.bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : al.as18Base = al.bl.bkzEnd := rfl
  have hbkz_ge : al.bl.lay.sbEnd ≤ al.bl.bkzEnd := by
    unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega
  refine ⟨fun a ha1 ha2 h => ?_, fun a ha1 ha2 h => ?_, fun a ha1 ha2 h => ?_⟩
  · rcases h with h | h | h | h | h | h | h | h | h
    · unfold OFF_AS18_RA_SUB at h; omega
    · unfold OFF_AS18_U at h; omega
    · unfold OFF_AS18_V at h; omega
    · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h; omega
    · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER at h; omega
    · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 at h; omega
    · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 at h; omega
    · unfold MulsHdr InRange at h; rcases h with h | h | h | h <;> omega
    · unfold InRange at h; omega
  · rcases h with h | h | h | h | h | h | h | h | h
    · unfold OFF_AS18_RA_SUB at h; omega
    · unfold OFF_AS18_U at h; omega
    · unfold OFF_AS18_V at h; omega
    · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h; omega
    · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER at h; omega
    · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 at h; omega
    · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 at h; omega
    · unfold MulsHdr InRange at h; rcases h with h | h | h | h <;> omega
    · unfold InRange at h; omega
  · rcases h with h | h | h | h | h | h | h | h | h
    · unfold OFF_AS18_RA_SUB at h; omega
    · unfold OFF_AS18_U at h; omega
    · unfold OFF_AS18_V at h; omega
    · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at *; omega
    · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER OFF_AS18_NORM_ACC at *; omega
    · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_NORM_ACC at *; omega
    · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 OFF_AS18_NORM_ACC at *; omega
    · unfold MulsHdr InRange at h; rcases h with h | h | h | h <;> omega
    · unfold InRange at h; omega

private theorem lay_bBase_le_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) : lay.bBase ≤ lay.dAddr j := by
  unfold FPLayout.dAddr FPLayout.dBase FPLayout.btmpBase; omega

private theorem lay_rAddr_end_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j : Nat} (hj : j < k) :
    lay.dAddr j + 8 * FP_L_W ≤ lay.sbEnd := by
  unfold FPLayout.dAddr FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
  have : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at this; omega

private theorem lay_bBase_le_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a b : Nat) : lay.bBase ≤ lay.muAddr a b := by
  unfold FPLayout.muAddr FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega

private theorem lay_muAddr_end_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muAddr a b + 8 * FP_L_MU ≤ lay.sbEnd := by
  have hlt := lay.muTriIdx_lt ha hb
  unfold FPLayout.muAddr FPLayout.sbEnd
  have : (lay.muTriIdx a b + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
  rw [Nat.add_mul, one_mul] at this; omega

private theorem lay_sbEnd_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.bl.lay.sbEnd < 2 ^ 64 := by
  have h := al.has18_lt
  unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS AS18_EXTRA_WORDS at h; omega

/-- Helper: signed `getS` of a 14-word buffer whose low 6 words are 0 and high 8 words hold `val`. -/
private theorem getS_center_init {s : State} {ptr : Nat} {val : BitVec 64}
    (hlo : getU s ptr 6 = 0)
    (hhi : getS s (ptr + 48) 8 = val.toInt) :
    getS s ptr 14 = val.toInt * (2 : Int) ^ FP_P := by
  have hdiv := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := 6) (M := 14) (by decide)
  have hP : 64 * 6 = FP_P := rfl
  rw [hP, show 8 * 6 = 48 from rfl, show 14 - 6 = 8 from rfl, hhi] at hdiv
  -- getS s ptr 14 = 2^384 * (getS s ptr 14 / 2^384) + (getS s ptr 14 % 2^384)
  -- and getS s ptr 14 ≡ getU s ptr 14 ≡ getU s ptr 6 = 0 (mod 2^384)!
  have hmod1 : (getS s ptr 14 - (getU s ptr 14 : Int)) % ((2 : Int) ^ (64 * 14)) = 0 :=
    getS_sub_getU_mod s ptr 14
  have hsplit : getU s ptr 14 = getU s ptr 6 + 2 ^ 384 * getU s (ptr + 48) 8 := by
    have h := getU_split s ptr 6 8
    simpa only [show 6 + 8 = 14 from rfl, show 64 * 6 = 384 from rfl, show 8 * 6 = 48 from rfl] using h
  have hrem0 : getS s ptr 14 % (2 : Int) ^ FP_P = 0 := by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod1
    have hpow : (2 : Int) ^ (64 * 14) = (2 : Int) ^ FP_P * (2 : Int) ^ (64 * 8) := by
      unfold FP_P; rw [← pow_add]
    have hU : (getU s ptr 14 : Int) = (2 : Int) ^ FP_P * (getU s (ptr + 48) 8 : Int) := by
      rw [hsplit, hlo, zero_add]; push_cast; rfl
    have heq : getS s ptr 14 = (2 : Int) ^ FP_P * ((2 : Int) ^ (64 * 8) * q + (getU s (ptr + 48) 8 : Int)) := by
      have h1 : getS s ptr 14 = (getS s ptr 14 - (getU s ptr 14 : Int)) + (getU s ptr 14 : Int) := by ring
      rw [h1, hq, hpow, hU]; ring
    rw [heq]; exact Int.mul_emod_right _ _
  have heuc := Int.mul_ediv_add_emod (getS s ptr 14) ((2 : Int) ^ FP_P)
  rw [← hdiv, hrem0, add_zero] at heuc
  linarith

/-- Helper: taking words `6..19` of a nonnegative 28-word signed integer `< 2^(64*19)` equals `x / 2^384`. -/
private theorem getS_hi14_of_nonneg {s : State} {ptr : Nat}
    (hnn : 0 ≤ getS s ptr 28)
    (hlt : getS s ptr 28 < (2 : Int) ^ (64 * 19 + 63)) :
    getS s (ptr + 48) 14 = getS s ptr 28 / (2 : Int) ^ FP_P := by
  have hdiv := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := 6) (M := 28) (by decide)
  rw [show 64 * 6 = FP_P from rfl, show 8 * 6 = 48 from rfl, show 28 - 6 = 22 from rfl] at hdiv
  have hhi_nn : 0 ≤ getS s (ptr + 48) 22 := by rw [hdiv]; exact Int.ediv_nonneg hnn (by positivity)
  have hhi_lt : getS s (ptr + 48) 22 < (2 : Int) ^ (64 * 14 - 1) := by
    rw [hdiv]
    have hpow : (2 : Int) ^ (64 * 19 + 63) = (2 : Int) ^ (64 * 14 - 1) * (2 : Int) ^ FP_P := by
      have hexp : (64 * 19 + 63 : Nat) = (64 * 14 - 1) + FP_P := by decide
      rw [hexp, pow_add]
    rw [hpow] at hlt
    exact (Int.ediv_lt_iff_lt_mul (by positivity)).mpr hlt
  have htrunc := getS_trunc_eq (s := s) (dst := ptr + 48) (src := ptr + 48) (Ls := 22) (Ld := 14)
    (by decide) (by decide) (fun t _ => rfl)
    ((neg_nonpos.mpr (by positivity)).trans hhi_nn) hhi_lt
  rw [htrunc, hdiv]

-- =====================================================================
-- 4. Inner `v`-Loop (`2316..2381`)
-- =====================================================================

/-- Inner `v`-loop (`2316..2381`): accumulates `∑_{j=v}^{m-1} c_j * MU[pos+j][pos+u]` into `CENTER`. -/
private theorem pn_v_loop {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {MU : Nat → Nat → Int} {pos m u : Nat} {c : Fin m → Int}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hu : u < m)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420)
    (hc_abs : ∀ v : Fin m, |c v| ≤ 2 ^ 60) :
    ∀ (rem v : Nat) (s : State) (ctr0 : Int),
      v + rem = m → u < v →
      |ctr0| ≤ (1 + (v - (u + 1) : Nat)) * (2 : Int) ^ 482 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2316) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u →
      rdW s (al.as18Base + OFF_AS18_V) = BitVec.ofNat 64 v →
      (∀ w : Fin m, rdW s (al.diffVecAddr w.val) = BitVec.ofInt 64 (c w)) →
      (∀ w : Fin m, u < w.val → getS s (al.bl.lay.muAddr (pos + w.val) (pos + u)) FP_L_MU = MU (pos + w.val) (pos + u)) →
      getS s al.centerAddr FP_L_W = ctr0 →
      ∃ sf : State, GuardedRunsLe regions s sf (14 + rem * 700) (16 + rem * 800) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2382) ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        MemExcept s sf (PnVMod al) ∧
        getS sf al.centerAddr FP_L_W =
          ctr0 + ∑ w : Fin m, if v ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0 := by
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_m   := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u   := (al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_v   := al.hdr_word_ok (w := 13) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_ctr := al.center_ok
  have hbuf_t1  := al.tmp1_ok
  intro rem
  induction rem with
  | zero =>
    intro v s ctr0 hvm huv hctr0 hpc hregs hpos hm_w hu_w hv_w hdiff hMU hctr
    -- 2316..2319: as18_get_base; ld v; ld m; bge v, m, pn_v_done (2382)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2316) (by omega) hpc dec_2316
      (pc_jal_bwd (idx := 2316) (off := 2095588) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2317) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc1 dec_2317
      (by rw [hx28_1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2318) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2318
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hv_w
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 m := by
      rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hm_w
    have hbr3 : execInstrBr s3 (.BGE .x5 .x6 (252 : BitVec 13)) = s3.setPC (BitVec.ofNat 64 (4096 + 4 * 2382)) := by
      have hge : ¬ (BitVec.ofNat 64 v).slt (BitVec.ofNat 64 m) := by
        rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega),
            bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega)]; omega
      simp only [execInstrBr, hx5_3, hx6_3', hge, not_false_eq_true, ↓reduceIte, hpc3]
      exact congrArg s3.setPC (pc_branch_fwd (idx := 2319) (off := 252) (target := 2382) (by decide) (by omega))
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3) (idx := 2319) (target := 2382)
      (by omega) hpc3 dec_2319 hbr3
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hsum0 : (∑ w : Fin m, if v ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => if_neg (by omega)
    have hrun := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4))
    refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
      FPRegs.of_sregs (fun r hr => (hr4 r).trans ((hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1,
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
      MemExcept.of_mem_eq hm4_s _,
      by rw [getS_of_mem_eq hm4_s, hctr, hsum0, add_zero]⟩
  | succ rem' ih =>
    intro v s ctr0 hvm huv hctr0 hpc hregs hpos hm_w hu_w hv_w hdiff hMU hctr
    -- 2316..2319: BGE not taken (v < m)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2316) (by omega) hpc dec_2316
      (pc_jal_bwd (idx := 2316) (off := 2095588) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2317) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc1 dec_2317
      (by rw [hx28_1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2318) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2318
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hv_w
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 m := by
      rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hm_w
    have hbr3 : execInstrBr s3 (.BGE .x5 .x6 (252 : BitVec 13)) = s3.setPC (BitVec.ofNat 64 (4096 + 4 * 2320)) := by
      have hlt : (BitVec.ofNat 64 v).slt (BitVec.ofNat 64 m) := by
        rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega),
            bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega)]; omega
      simp only [execInstrBr, hx5_3, hx6_3', hlt, not_true_eq_false, ↓reduceIte, hpc3]
      exact congrArg s3.setPC (pc_add4 _)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3) (idx := 2319) (target := 2320)
      (by omega) hpc3 dec_2319 hbr3
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r hr => (hr4 r).trans ((hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    -- 2320..2336: compute &MU[pos+v][pos+u], call bi_sext(tmp1, &MU, 7, 14)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 2320) (rd := .x7) (addr := al.as18Base + 56) (by omega) hpc4 dec_2320
      (by rw [hx28_4, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)])
      hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
    have hx7_5' : s5.getReg .x7 = BitVec.ofNat 64 pos := by
      rw [hx7_5, rdW_of_mem_eq (hm4.trans hm3_s)]; exact hpos
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
      (idx := 2321) (rd := .x6) (rs1 := .x7) (rs2 := .x5) (a := pos) (b := v)
      (by omega) hpc5 dec_2321 hx7_5' ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans hx5_3)) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (s := s6)
      (idx := 2322) (rd := .x29) (rs1 := .x6) (a := pos + v)
      (by omega) hpc6 dec_2322 hx6_6 (by omega) (by unfold FP_N at hkN; omega) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
      (idx := 2323) (rd := .x30) (rs1 := .x6) (rs2 := .x29) (a := pos + v) (b := pos + v - 1)
      (by omega) hpc7 dec_2323 ((hr7 .x6 (by decide)).trans hx6_6) hx29_7 (by decide)
    have hprod_lt : (pos + v) * (pos + v - 1) < 2 ^ 64 := by
      have h1 : pos + v ≤ 64 := by unfold FP_N at hkN; omega
      have h2 := Nat.mul_le_mul h1 (show pos + v - 1 ≤ 64 by omega); omega
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_srli1_nat_ex (regions := regions) (s := s8)
      (idx := 2324) (rd := .x30) (rs1 := .x30) (a := (pos + v) * (pos + v - 1))
      (by omega) hpc8 dec_2324 hx30_8 hprod_lt (by decide)
    have hx28_9 : s9.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
        ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4))))
    have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s)))))
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 2325) (rd := .x29) (addr := al.as18Base + 96) (by omega) hpc9 dec_2325
      (by rw [hx28_9, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.1 hw_u.2.1 hw_u.2.2 (by decide)
    have hx29_10' : s10.getReg .x29 = BitVec.ofNat 64 u := by
      rw [hx29_10, rdW_of_mem_eq hm9_s]; exact hu_w
    have hx7_10 : s10.getReg .x7 = BitVec.ofNat 64 pos :=
      (hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans
        ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5'))))
    obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_add_nat_ex (regions := regions) (s := s10)
      (idx := 2326) (rd := .x29) (rs1 := .x7) (rs2 := .x29) (a := pos) (b := u)
      (by omega) hpc10 dec_2326 hx7_10 hx29_10' (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx30_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
      (idx := 2327) (rd := .x30) (rs1 := .x30) (rs2 := .x29)
      (a := (pos + v) * (pos + v - 1) / 2) (b := pos + u)
      (by omega) hpc11 dec_2327 ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans hx30_9)) hx29_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_li_nat_ex (regions := regions) (s := s12)
      (idx := 2328) (rd := .x29) (rd_nat := 56) (by omega) hpc12 dec_2328 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ := step_mul_nat_ex (regions := regions) (s := s13)
      (idx := 2329) (rd := .x30) (rs1 := .x30) (rs2 := .x29)
      (a := (pos + v) * (pos + v - 1) / 2 + (pos + u)) (b := 56)
      (by omega) hpc13 dec_2329 ((hr13 .x30 (by decide)).trans hx30_12) hx29_13 (by decide)
    have hregs14 : FPRegs al.bl.lay s14 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr14 r hnr.2.2.2.2).trans ((hr13 r hnr.2.2.2.1).trans ((hr12 r hnr.2.2.2.2).trans
          ((hr11 r hnr.2.2.2.1).trans ((hr10 r hnr.2.2.2.1).trans ((hr9 r hnr.2.2.2.2).trans
            ((hr8 r hnr.2.2.2.2).trans ((hr7 r hnr.2.2.2.1).trans ((hr6 r hnr.2.1).trans (hr5 r hnr.2.2.1)))))))))) hregs4
    obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_nat_ex (regions := regions) (s := s14)
      (idx := 2330) (rd := .x11) (rs1 := .x26) (rs2 := .x30)
      (a := al.bl.lay.muBase) (b := ((pos + v) * (pos + v - 1) / 2 + (pos + u)) * 56)
      (by omega) hpc14 dec_2330 hregs14.hx26 hx30_14 (by decide)
    have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans
        ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans hx28_9)))))
    obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_lui1_addi_add_ex (regions := regions) (s := s15)
      (idx := 2331) (base := al.as18Base) (imm := 2176) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc15 hx28_15 dec_2331 dec_2332 dec_2333
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_li_nat_ex (regions := regions) (s := s16)
      (idx := 2334) (rd := .x12) (rd_nat := 7) (by omega) hpc16 dec_2334 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (regions := regions) (s := s17)
      (idx := 2335) (rd := .x13) (rd_nat := 14) (by omega) hpc17 dec_2335 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
      (idx := 2336) (rd := .x1) (target := lbl_bi_sext) (off := (2090900 : BitVec 21))
      (by omega) hpc18 dec_2336
      (pc_jal_bwd (idx := 2336) (off := 2090900) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm19_s : s19.mem = s.mem :=
      hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans
        (hm12.trans (hm11.trans (hm10.trans hm9_s)))))))))
    have hregs19 : FPRegs al.bl.lay s19 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr19 r hnr.1).trans ((hr18 r hnr.2.2.2.2).trans ((hr17 r hnr.2.2.2.1).trans
          ((hr16 r hnr.2.1).trans (hr15 r hnr.2.2.1))))) hregs14
    have hmu_ok := (al.bl.lay.muAddr_ok (a := pos + v) (b := pos + u) (by omega) (by omega)).toRead
    have hmu_lt_as18 : al.bl.lay.muAddr (pos + v) (pos + u) + 8 * FP_L_MU ≤ al.tmp1Addr := by
      have h1 : al.bl.lay.muAddr (pos + v) (pos + u) + 8 * FP_L_MU ≤ al.bl.lay.sbEnd :=
        lay_muAddr_end_le_sbEnd al.bl.lay (by omega) (by omega)
      unfold AS18Layout.tmp1Addr AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_TMP1 BKZ_EXTRA_WORDS
      omega
    have hmu_addr_eq : al.bl.lay.muBase + ((pos + v) * (pos + v - 1) / 2 + (pos + u)) * 56 =
        al.bl.lay.muAddr (pos + v) (pos + u) := by
      unfold FPLayout.muAddr FPLayout.muTriIdx FP_L_MU; ring
    obtain ⟨s20, r20, hpc20, hr20, hmem20, _, hsext20, _⟩ := run_bi_sext
      (regions := regions) (s := s19) (dst := al.tmp1Addr) (src := al.bl.lay.muAddr (pos + v) (pos + u))
      (Ls := 7) (Ld := 14) (ret := 2337)
      hbuf_t1 hmu_ok (Or.inr (Or.inr hmu_lt_as18)) (by decide) (by decide) (by decide) (by decide) (by omega)
      hpc19 hx1_19
      (by rw [(hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16))]; congr 1)
      (by rw [(hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15))), hmu_addr_eq])
      ((hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans hx12_17))
      ((hr19 .x13 (by decide)).trans hx13_18)
    have hregs20 : FPRegs al.bl.lay s20 := FPRegs.of_sregs (fun r hr => hr20 r (isNotLeafTemp_of_isSReg hr)) hregs19
    have hmem20_pn : MemExcept s s20 (PnVBodyMod al) :=
      (MemExcept.of_mem_eq hm19_s _).trans ((memExcept_of_memOnlyIn hmem20).mono fun a ha => Or.inr ha)
    have ht1_20 : getS s20 al.tmp1Addr FP_L_W = MU (pos + v) (pos + u) := by
      unfold FP_L_W; rw [hsext20 (by decide), getS_of_mem_eq hm19_s]; exact hMU ⟨v, by omega⟩ huv
    -- 2337..2342: as18_get_base; load diffVec[v] into x12; BGE x12, x0, pn_v_pos (2361)
    obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := call_as18_get_base al hk1 (idx := 2337) (by omega) hpc20 dec_2337
      (pc_jal_bwd (idx := 2337) (off := 2095504) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs20
    have hregs21 := fpRegs_of_as18_get_base hr21 hregs20
    obtain ⟨s22, r22, hpc22, hm22, hx5_22, hr22⟩ := step_ld_ex (regions := regions) (s := s21)
      (idx := 2338) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc21 dec_2338
      (by rw [hx28_21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    have hx5_22' : s22.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hx5_22, rdW_of_mem_eq hm21, hmem20.rdW_eq (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by unfold AS18Layout.tmp1Addr OFF_AS18_TMP1; omega), rdW_of_mem_eq hm19_s]; exact hv_w
    obtain ⟨s23, r23, hpc23, hm23, hx5_23, hr23⟩ := step_slli3_nat_ex (regions := regions) (s := s22)
      (idx := 2339) (rd := .x5) (rs1 := .x5) (a := v) (by omega) hpc22 dec_2339 hx5_22' (by unfold AS18_BETA at hm; omega) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_add_nat_ex (regions := regions) (s := s23)
      (idx := 2340) (rd := .x5) (rs1 := .x28) (rs2 := .x5) (a := al.as18Base) (b := 8 * v)
      (by omega) hpc23 dec_2340 ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans hx28_21)) hx5_23 (by decide)
    have hw_dv := (al.diffVec_word_ok (u := v) (by omega)).toRead
    have hdv_eq : al.as18Base + 8 * v + 640 = al.diffVecAddr v := by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; ring
    obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
      (idx := 2341) (rd := .x12) (addr := al.diffVecAddr v) (by omega) hpc24 dec_2341
      (by rw [hx5_24, show (640 : BitVec 12) = BitVec.ofNat 12 640 from rfl, bv64_add_sext12_nat (off := 640) (by decide), hdv_eq])
      hw_dv.1 hw_dv.2.1 hw_dv.2.2 (by decide)
    have hm25_20 : s25.mem = s20.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans hm21)))
    have hx28_25 : s25.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr25 .x28 (by decide)).trans ((hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans hx28_21)))
    have hregs25 : FPRegs al.bl.lay s25 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr25 r hnr.2).trans ((hr24 r hnr.1).trans ((hr23 r hnr.1).trans (hr22 r hnr.1)))) hregs21
    set cv : Int := c ⟨v, by omega⟩
    have hcv_abs : |cv| ≤ 2 ^ 60 := hc_abs ⟨v, by omega⟩
    have hx12_25' : s25.getReg .x12 = BitVec.ofInt 64 cv := by
      rw [hx12_25, rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans hm21))),
        hmem20.rdW_eq (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
          (by unfold AS18Layout.diffVecAddr AS18Layout.tmp1Addr OFF_AS18_DIFF_VEC OFF_AS18_TMP1 AS18_BETA at *; omega),
        rdW_of_mem_eq hm19_s]
      exact hdiff ⟨v, by omega⟩
    have hmu_v_abs : |MU (pos + v) (pos + u)| < (2 : Int) ^ 420 := hMU_abs (pos + v) (pos + u) (by omega) (by omega)
    have hprod_abs : |cv * MU (pos + v) (pos + u)| ≤ (2 : Int) ^ 480 := by
      rw [abs_mul]
      have h1 := mul_le_mul hcv_abs hmu_v_abs.le (abs_nonneg _) (by positivity)
      have h2 : (2 : Int) ^ 60 * (2 : Int) ^ 420 = (2 : Int) ^ 480 := by rw [← pow_add]
      exact h1.trans_eq h2
    have hctr_s25 : getS s25 al.centerAddr FP_L_W = ctr0 := by
      rw [getS_of_mem_eq hm25_20, getS_of_rdW_eq fun i hi =>
        hmem20.rdW_eq (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
          (by unfold AS18Layout.centerAddr AS18Layout.tmp1Addr OFF_AS18_CENTER OFF_AS18_TMP1 FP_L_W at *; omega),
        getS_of_mem_eq hm19_s, hctr]
    have ht1_s25 : getS s25 al.tmp1Addr FP_L_W = MU (pos + v) (pos + u) := by
      rw [getS_of_mem_eq hm25_20, ht1_20]
    have hctr'_abs : |ctr0 + cv * MU (pos + v) (pos + u)| ≤ (1 + ((v + 1) - (u + 1) : Nat)) * (2 : Int) ^ 482 := by
      have htri := abs_add_le ctr0 (cv * MU (pos + v) (pos + u))
      have h480 : (2 : Int) ^ 480 ≤ (2 : Int) ^ 482 := pow_le_pow_right₀ (by decide) (by decide)
      have hstep : ((1 + ((v + 1) - (u + 1) : Nat) : Nat) : Int) = ((1 + (v - (u + 1) : Nat) : Nat) : Int) + 1 := by omega
      set P482 : Int := (2 : Int) ^ 482
      have h1 : |ctr0 + cv * MU (pos + v) (pos + u)| ≤ ((1 + (v - (u + 1) : Nat) : Nat) : Int) * P482 + P482 := by
        calc |ctr0 + cv * MU (pos + v) (pos + u)|
            ≤ |ctr0| + |cv * MU (pos + v) (pos + u)| := htri
          _ ≤ ((1 + (v - (u + 1) : Nat) : Nat) : Int) * P482 + P482 := add_le_add hctr0 (hprod_abs.trans h480)
      rw [show (1 + ((v + 1) - (u + 1) : Nat) : Int) = ((1 + ((v + 1) - (u + 1) : Nat) : Nat) : Int) by push_cast; rfl, hstep, add_mul, one_mul]
      exact h1
    have hctr'_fits : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ ctr0 + cv * MU (pos + v) (pos + u) ∧
        ctr0 + cv * MU (pos + v) (pos + u) < 2 ^ (64 * FP_L_W - 1) := by
      have hv64 : (1 + ((v + 1) - (u + 1) : Nat) : Int) ≤ 64 := by unfold AS18_BETA at hm; omega
      have h1 : |ctr0 + cv * MU (pos + v) (pos + u)| ≤ 64 * (2 : Int) ^ 482 :=
        hctr'_abs.trans (mul_le_mul_of_nonneg_right hv64 (by positivity))
      have h2 : (64 : Int) * (2 : Int) ^ 482 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        have h64 : (64 : Int) * (2 : Int) ^ 482 = (2 : Int) ^ 488 := by
          have : (64 : Int) = (2 : Int) ^ 6 := by decide
          rw [this, ← pow_add]
        rw [h64]; exact pow_lt_pow_right₀ (by decide) (by decide)
      have hlt_abs : |ctr0 + cv * MU (pos + v) (pos + u)| < (2 : Int) ^ (64 * FP_L_W - 1) := lt_of_le_of_lt h1 h2
      exact ⟨(neg_lt_neg hlt_abs).le.trans (neg_abs_le _), lt_of_le_of_lt (le_abs_self _) hlt_abs⟩
    -- Branch at 2342: cv < 0 vs 0 ≤ cv -> both land at 2377 (pn_v_next) with CENTER = ctr0 + cv * MU!
    have hbranch : ∃ sB : State, GuardedRunsLe regions s25 sB 440 500 ∧
        sB.pc = BitVec.ofNat 64 (4096 + 4 * 2377) ∧
        FPRegs al.bl.lay sB ∧
        MemExcept s25 sB (PnVBodyMod al) ∧
        getS sB al.centerAddr FP_L_W = ctr0 + cv * MU (pos + v) (pos + u) := by
      by_cases hneg : cv < 0
      · -- Negative branch: 2342 (not taken) -> 2343..2360 -> 2377
        have hbr25 : execInstrBr s25 (.BGE .x12 .x0 (76 : BitVec 13)) = s25.setPC (BitVec.ofNat 64 (4096 + 4 * 2343)) := by
          have hslt : (BitVec.ofInt 64 cv).slt 0#64 := by
            rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofInt_abs hcv_abs]; simpa
          simp only [execInstrBr, hx12_25', getReg_x0, hslt, not_true_eq_false, ↓reduceIte, hpc25]
          exact congrArg s25.setPC (pc_add4 _)
        obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_bge_ex (regions := regions) (s := s25) (idx := 2342) (target := 2343)
          (by omega) hpc25 dec_2342 hbr25
        set mnat : Nat := (-cv).toNat
        have hmnat_eq : (mnat : Int) = -cv := Int.toNat_of_nonneg (by omega)
        have hmnat_lt : mnat < 2 ^ 63 := by
          have h32 : (2 : Int) ^ 60 < (2 : Int) ^ 63 := by decide
          have : (mnat : Int) ≤ 2 ^ 60 := by rw [hmnat_eq]; linarith [neg_abs_le cv]
          omega
        have hsub_val : (0#64 - BitVec.ofInt 64 cv) = BitVec.ofNat 64 mnat := by
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_sub, BitVec.toInt_zero, zero_sub, bv64_toInt_ofInt_abs hcv_abs,
              bv64_toInt_ofNat_lt hmnat_lt, hmnat_eq]
          rw [Int.bmod_eq_of_le]
          · have : (0 : Int) ≤ (2 ^ 63 : Nat) := by positivity
            simpa using (show -((2 ^ 63 : Nat) : Int) ≤ -cv by omega)
          · have : (2 : Int) ^ 60 < (2 ^ 63 : Nat) := by decide
            simpa using (show -cv < ((2 ^ 63 : Nat) : Int) by linarith [neg_abs_le cv])
        obtain ⟨b2, rb2, hpcb2, hmb2, hx12_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1)
          (idx := 2343) (rd := .x12) (val := BitVec.ofNat 64 mnat) (by omega) hpcb1 dec_2343 rfl
          (by simp) (by simp) ⟨by simp, by simp, by simp⟩
          (by dsimp only [execInstrBr]; rw [getReg_x0, (hrb1 .x12).trans hx12_25', hsub_val]) (by decide)
        obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_lui1_addi_add_ex (regions := regions) (s := b2)
          (idx := 2344) (base := al.as18Base) (imm := 2176) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb2 ((hrb2 .x28 (by decide)).trans ((hrb1 .x28).trans hx28_25))
          dec_2344 dec_2345 dec_2346
        obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_addi_nat_ex (regions := regions) (s := b3)
          (idx := 2347) (rd := .x11) (rs1 := .x10) (a := al.as18Base + 2176) (off := 0) (by omega) hpcb3 dec_2347 hx10_b3 (by decide) (by decide) (by decide)
        obtain ⟨b5, rb5, hpcb5, hmb5, hx13_b5, hrb5⟩ := step_li_nat_ex (regions := regions) (s := b4)
          (idx := 2348) (rd := .x13) (rd_nat := 14) (by omega) hpcb4 dec_2348 (by decide) (by decide) (by decide)
        obtain ⟨b6, rb6, hpcb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (s := b5)
          (idx := 2349) (rd := .x1) (target := lbl_bi_mul_small) (off := (2090784 : BitVec 21))
          (by omega) hpcb5 dec_2349
          (pc_jal_bwd (idx := 2349) (off := 2090784) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmb6_25 : b6.mem = s25.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
        have hregsb6 : FPRegs al.bl.lay b6 :=
          FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hrb6 r hnr.1).trans ((hrb5 r hnr.2.2.2.2).trans ((hrb4 r hnr.2.2.1).trans
              ((hrb3 r hnr.2.1).trans ((hrb2 r hnr.2.2.2.1).trans (hrb1 r)))))) hregs25
        obtain ⟨b7, rb7, hpcb7, hrb7, hmemb7, hmulb7⟩ := run_bi_mul_small
          (regions := regions) (s := b6) (dst := al.tmp1Addr) (pa := al.tmp1Addr) (L2 := 14) (ret := 2350)
          (m := BitVec.ofNat 64 mnat) hbuf_t1 hbuf_t1.toRead (Or.inl rfl) (by decide) (by omega) hpcb6 hx1_b6
          (by rw [(hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))]; congr 1)
          (by rw [(hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans hx11_b4)]; congr 1)
          ((hrb6 .x12 (by decide)).trans ((hrb5 .x12 (by decide)).trans ((hrb4 .x12 (by decide)).trans ((hrb3 .x12 (by decide)).trans hx12_b2))))
          ((hrb6 .x13 (by decide)).trans hx13_b5)
        have hregsb7 : FPRegs al.bl.lay b7 := FPRegs.of_sregs (fun r hr => hrb7 r (isNotLeafTemp_of_isSReg hr)) hregsb6
        have ht1_b7 : getS b7 al.tmp1Addr FP_L_W = (-cv) * MU (pos + v) (pos + u) := by
          have hm_toNat : (BitVec.ofNat 64 mnat).toNat = mnat := by
            have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h480 : (2 : Int) ^ 480 < (2 : Int) ^ (64 * FP_L_W - 1) := pow_lt_pow_right₀ (by decide) (by decide)
          have habs_p : |MU (pos + v) (pos + u) * (-cv)| ≤ (2 : Int) ^ 480 := by
            rw [show MU (pos + v) (pos + u) * (-cv) = -(cv * MU (pos + v) (pos + u)) by ring, abs_neg]; exact hprod_abs
          have hlo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ getS b6 al.tmp1Addr FP_L_W * ((BitVec.ofNat 64 mnat).toNat : Int) := by
            rw [hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]
            exact (neg_lt_neg (lt_of_le_of_lt habs_p h480)).le.trans (neg_abs_le _)
          have hhi : getS b6 al.tmp1Addr FP_L_W * ((BitVec.ofNat 64 mnat).toNat : Int) < 2 ^ (64 * FP_L_W - 1) := by
            rw [hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]
            exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt habs_p h480)
          have hres := getS_mul_small_of_mod (L := FP_L_W) (by decide) hmulb7 hlo hhi
          rw [hres, hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]; ring
        -- 2350..2360: as18_get_base; bi_sub(center, center, tmp1, 14); jal x0, 2377
        obtain ⟨b8, rb8, hpcb8, hmb8, hx28_b8, hrb8⟩ := call_as18_get_base al hk1 (idx := 2350) (by omega) hpcb7 dec_2350
          (pc_jal_bwd (idx := 2350) (off := 2095452) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregsb7
        have hregsb8 := fpRegs_of_as18_get_base hrb8 hregsb7
        obtain ⟨b9, rb9, hpcb9, hmb9, hx10_b9, hrb9⟩ := step_lui1_addi_add_ex (regions := regions) (s := b8)
          (idx := 2351) (base := al.as18Base) (imm := 2064) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb8 hx28_b8 dec_2351 dec_2352 dec_2353
        obtain ⟨b10, rb10, hpcb10, hmb10, hx11_b10, hrb10⟩ := step_addi_nat_ex (regions := regions) (s := b9)
          (idx := 2354) (rd := .x11) (rs1 := .x10) (a := al.as18Base + 2064) (off := 0) (by omega) hpcb9 dec_2354 hx10_b9 (by decide) (by decide) (by decide)
        obtain ⟨b11, rb11, hpcb11, hmb11, hx12_b11, hrb11⟩ := step_lui1_addi_add_ex (regions := regions) (s := b10)
          (idx := 2355) (base := al.as18Base) (imm := 2176) (rd := .x12)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb10
          ((hrb10 .x28 (by decide)).trans ((hrb9 .x28 (by decide)).trans hx28_b8)) dec_2355 dec_2356 dec_2357
        obtain ⟨b12, rb12, hpcb12, hmb12, hx13_b12, hrb12⟩ := step_li_nat_ex (regions := regions) (s := b11)
          (idx := 2358) (rd := .x13) (rd_nat := 14) (by omega) hpcb11 dec_2358 (by decide) (by decide) (by decide)
        obtain ⟨b13, rb13, hpcb13, hmb13, hx1_b13, hrb13⟩ := step_jal_ex (regions := regions) (s := b12)
          (idx := 2359) (rd := .x1) (target := lbl_bi_sub) (off := (2088320 : BitVec 21))
          (by omega) hpcb12 dec_2359
          (pc_jal_bwd (idx := 2359) (off := 2088320) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmb13_7 : b13.mem = b7.mem := hmb13.trans (hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans hmb8))))
        have hregsb13 : FPRegs al.bl.lay b13 :=
          FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hrb13 r hnr.1).trans ((hrb12 r hnr.2.2.2.2).trans ((hrb11 r hnr.2.2.2.1).trans
              ((hrb10 r hnr.2.2.1).trans (hrb9 r hnr.2.1))))) hregsb8
        obtain ⟨b14, rb14, hpcb14, hrb14, hmemb14, hsub14⟩ := run_bi_sub
          (regions := regions) (s := b13) (dst := al.centerAddr) (pa := al.centerAddr) (pb := al.tmp1Addr) (L := 14) (ret := 2360)
          hbuf_ctr hbuf_ctr.toRead hbuf_t1.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by unfold AS18Layout.centerAddr AS18Layout.tmp1Addr OFF_AS18_CENTER OFF_AS18_TMP1; omega)))
          (by decide) (by omega) hpcb13 hx1_b13
          (by rw [(hrb13 .x10 (by decide)).trans ((hrb12 .x10 (by decide)).trans ((hrb11 .x10 (by decide)).trans ((hrb10 .x10 (by decide)).trans hx10_b9)))]; congr 1)
          (by rw [(hrb13 .x11 (by decide)).trans ((hrb12 .x11 (by decide)).trans ((hrb11 .x11 (by decide)).trans hx11_b10))]; congr 1)
          (by rw [(hrb13 .x12 (by decide)).trans ((hrb12 .x12 (by decide)).trans hx12_b11)]; congr 1)
          ((hrb13 .x13 (by decide)).trans hx13_b12)
        obtain ⟨b15, rb15, hpcb15, hmb15, hrb15⟩ := step_j_ex (regions := regions) (s := b14)
          (idx := 2360) (target := 2377) (off := (68 : BitVec 21)) (by omega) hpcb14 dec_2360
          (pc_jal_fwd (idx := 2360) (off := 68) (target := 2377) (by decide) (by omega))
        have hctr_b13 : getS b13 al.centerAddr FP_L_W = ctr0 := by
          rw [getS_of_mem_eq hmb13_7, getS_of_rdW_eq fun i hi =>
            hmemb7.rdW_eq (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
              (by unfold AS18Layout.centerAddr AS18Layout.tmp1Addr OFF_AS18_CENTER OFF_AS18_TMP1 FP_L_W at *; omega),
            getS_of_mem_eq hmb6_25, hctr_s25]
        have hctr_b15 : getS b15 al.centerAddr FP_L_W = ctr0 + cv * MU (pos + v) (pos + u) := by
          rw [getS_of_mem_eq hmb15]
          have hval : getS b13 al.centerAddr FP_L_W - getS b13 al.tmp1Addr FP_L_W = ctr0 + cv * MU (pos + v) (pos + u) := by
            rw [hctr_b13, getS_of_mem_eq hmb13_7, ht1_b7]; ring
          rw [← hval]
          exact getS_sub_of_mod (M := FP_L_W) (by decide) hsub14 (by rw [hval]; exact hctr'_fits.1) (by rw [hval]; exact hctr'_fits.2)
        have hmem_b15 : MemExcept s25 b15 (PnVBodyMod al) :=
          ((MemExcept.of_mem_eq hmb6_25 _).trans ((memExcept_of_memOnlyIn hmemb7).mono fun a ha => Or.inr ha)).trans
          (((MemExcept.of_mem_eq hmb13_7 _).trans ((memExcept_of_memOnlyIn hmemb14).mono fun a ha => Or.inl ha)).trans
            (MemExcept.of_mem_eq hmb15 _))
        have hrun_b := (((((((((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo rb3).thenDo
          (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo rb7).thenDo
          rb8).thenDo rb9).thenDo (GuardedRunsLe.of_exact rb10)).thenDo rb11).thenDo (GuardedRunsLe.of_exact rb12)).thenDo
          (GuardedRunsLe.of_exact rb13)).thenDo rb14 |>.thenDo (GuardedRunsLe.of_exact rb15)
        exact ⟨b15, hrun_b.mono (by omega) (by simp only [instructionCycles]; omega), hpcb15,
          FPRegs.of_sregs (fun r hr => (hrb15 r).trans (hrb14 r (isNotLeafTemp_of_isSReg hr))) hregsb13,
          hmem_b15, hctr_b15⟩
      · -- Non-negative branch: 2342 (taken -> 2361) -> 2361..2376 -> 2377
        have hbr25 : execInstrBr s25 (.BGE .x12 .x0 (76 : BitVec 13)) = s25.setPC (BitVec.ofNat 64 (4096 + 4 * 2361)) := by
          have hge : ¬ (BitVec.ofInt 64 cv).slt 0#64 := by
            rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofInt_abs hcv_abs]; simp; omega
          simp only [execInstrBr, hx12_25', getReg_x0, hge, not_false_eq_true, ↓reduceIte, hpc25]
          exact congrArg s25.setPC (pc_branch_fwd (idx := 2342) (off := 76) (target := 2361) (by decide) (by omega))
        obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_bge_ex (regions := regions) (s := s25) (idx := 2342) (target := 2361)
          (by omega) hpc25 dec_2342 hbr25
        set mnat : Nat := cv.toNat
        have hmnat_eq : (mnat : Int) = cv := Int.toNat_of_nonneg (by omega)
        have hmnat_lt : mnat < 2 ^ 63 := by
          have h32 : (2 : Int) ^ 60 < (2 : Int) ^ 63 := by decide
          have : (mnat : Int) ≤ 2 ^ 60 := by rw [hmnat_eq]; linarith [le_abs_self cv]
          omega
        have hx12_b1 : b1.getReg .x12 = BitVec.ofNat 64 mnat := by
          rw [(hrb1 .x12).trans hx12_25']
          apply BitVec.eq_of_toInt_eq
          rw [bv64_toInt_ofInt_abs hcv_abs, bv64_toInt_ofNat_lt hmnat_lt, hmnat_eq]
        obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_lui1_addi_add_ex (regions := regions) (s := b1)
          (idx := 2361) (base := al.as18Base) (imm := 2176) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb1 ((hrb1 .x28).trans hx28_25)
          dec_2361 dec_2362 dec_2363
        obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_addi_nat_ex (regions := regions) (s := b3)
          (idx := 2364) (rd := .x11) (rs1 := .x10) (a := al.as18Base + 2176) (off := 0) (by omega) hpcb3 dec_2364 hx10_b3 (by decide) (by decide) (by decide)
        obtain ⟨b5, rb5, hpcb5, hmb5, hx13_b5, hrb5⟩ := step_li_nat_ex (regions := regions) (s := b4)
          (idx := 2365) (rd := .x13) (rd_nat := 14) (by omega) hpcb4 dec_2365 (by decide) (by decide) (by decide)
        obtain ⟨b6, rb6, hpcb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (s := b5)
          (idx := 2366) (rd := .x1) (target := lbl_bi_mul_small) (off := (2090716 : BitVec 21))
          (by omega) hpcb5 dec_2366
          (pc_jal_bwd (idx := 2366) (off := 2090716) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmb6_25 : b6.mem = s25.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans hmb1)))
        have hregsb6 : FPRegs al.bl.lay b6 :=
          FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x13 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hrb6 r hnr.1).trans ((hrb5 r hnr.2.2.2).trans ((hrb4 r hnr.2.2.1).trans
              ((hrb3 r hnr.2.1).trans (hrb1 r))))) hregs25
        obtain ⟨b7, rb7, hpcb7, hrb7, hmemb7, hmulb7⟩ := run_bi_mul_small
          (regions := regions) (s := b6) (dst := al.tmp1Addr) (pa := al.tmp1Addr) (L2 := 14) (ret := 2367)
          (m := BitVec.ofNat 64 mnat) hbuf_t1 hbuf_t1.toRead (Or.inl rfl) (by decide) (by omega) hpcb6 hx1_b6
          (by rw [(hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))]; congr 1)
          (by rw [(hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans hx11_b4)]; congr 1)
          ((hrb6 .x12 (by decide)).trans ((hrb5 .x12 (by decide)).trans ((hrb4 .x12 (by decide)).trans ((hrb3 .x12 (by decide)).trans hx12_b1))))
          ((hrb6 .x13 (by decide)).trans hx13_b5)
        have hregsb7 : FPRegs al.bl.lay b7 := FPRegs.of_sregs (fun r hr => hrb7 r (isNotLeafTemp_of_isSReg hr)) hregsb6
        have ht1_b7 : getS b7 al.tmp1Addr FP_L_W = cv * MU (pos + v) (pos + u) := by
          have hm_toNat : (BitVec.ofNat 64 mnat).toNat = mnat := by
            have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h480 : (2 : Int) ^ 480 < (2 : Int) ^ (64 * FP_L_W - 1) := pow_lt_pow_right₀ (by norm_num) (by decide)
          have habs_p : |MU (pos + v) (pos + u) * cv| ≤ (2 : Int) ^ 480 := by rw [mul_comm]; exact hprod_abs
          have hlo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ getS b6 al.tmp1Addr FP_L_W * ((BitVec.ofNat 64 mnat).toNat : Int) := by
            rw [hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]
            exact (neg_lt_neg (lt_of_le_of_lt habs_p h480)).le.trans (neg_abs_le _)
          have hhi : getS b6 al.tmp1Addr FP_L_W * ((BitVec.ofNat 64 mnat).toNat : Int) < 2 ^ (64 * FP_L_W - 1) := by
            rw [hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]
            exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt habs_p h480)
          have hres := getS_mul_small_of_mod (L := FP_L_W) (by decide) hmulb7 hlo hhi
          rw [hres, hm_toNat, hmnat_eq, getS_of_mem_eq hmb6_25, ht1_s25]; ring
        -- 2367..2376: as18_get_base; bi_add(center, center, tmp1, 14) -> 2377
        obtain ⟨b8, rb8, hpcb8, hmb8, hx28_b8, hrb8⟩ := call_as18_get_base al hk1 (idx := 2367) (by omega) hpcb7 dec_2367
          (pc_jal_bwd (idx := 2367) (off := 2095384) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregsb7
        have hregsb8 := fpRegs_of_as18_get_base hrb8 hregsb7
        obtain ⟨b9, rb9, hpcb9, hmb9, hx10_b9, hrb9⟩ := step_lui1_addi_add_ex (regions := regions) (s := b8)
          (idx := 2368) (base := al.as18Base) (imm := 2064) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb8 hx28_b8 dec_2368 dec_2369 dec_2370
        obtain ⟨b10, rb10, hpcb10, hmb10, hx11_b10, hrb10⟩ := step_addi_nat_ex (regions := regions) (s := b9)
          (idx := 2371) (rd := .x11) (rs1 := .x10) (a := al.as18Base + 2064) (off := 0) (by omega) hpcb9 dec_2371 hx10_b9 (by decide) (by decide) (by decide)
        obtain ⟨b11, rb11, hpcb11, hmb11, hx12_b11, hrb11⟩ := step_lui1_addi_add_ex (regions := regions) (s := b10)
          (idx := 2372) (base := al.as18Base) (imm := 2176) (rd := .x12)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpcb10
          ((hrb10 .x28 (by decide)).trans ((hrb9 .x28 (by decide)).trans hx28_b8)) dec_2372 dec_2373 dec_2374
        obtain ⟨b12, rb12, hpcb12, hmb12, hx13_b12, hrb12⟩ := step_li_nat_ex (regions := regions) (s := b11)
          (idx := 2375) (rd := .x13) (rd_nat := 14) (by omega) hpcb11 dec_2375 (by decide) (by decide) (by decide)
        obtain ⟨b13, rb13, hpcb13, hmb13, hx1_b13, hrb13⟩ := step_jal_ex (regions := regions) (s := b12)
          (idx := 2376) (rd := .x1) (target := lbl_bi_add) (off := (2088180 : BitVec 21))
          (by omega) hpcb12 dec_2376
          (pc_jal_bwd (idx := 2376) (off := 2088180) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmb13_7 : b13.mem = b7.mem := hmb13.trans (hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans hmb8))))
        have hregsb13 : FPRegs al.bl.lay b13 :=
          FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hrb13 r hnr.1).trans ((hrb12 r hnr.2.2.2.2).trans ((hrb11 r hnr.2.2.2.1).trans
              ((hrb10 r hnr.2.2.1).trans (hrb9 r hnr.2.1))))) hregsb8
        obtain ⟨b14, rb14, hpcb14, hrb14, hmemb14, hadd14⟩ := run_bi_add
          (regions := regions) (s := b13) (dst := al.centerAddr) (pa := al.centerAddr) (pb := al.tmp1Addr) (L := 14) (ret := 2377)
          hbuf_ctr hbuf_ctr.toRead hbuf_t1.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by unfold AS18Layout.centerAddr AS18Layout.tmp1Addr OFF_AS18_CENTER OFF_AS18_TMP1; omega)))
          (by decide) (by omega) hpcb13 hx1_b13
          (by rw [(hrb13 .x10 (by decide)).trans ((hrb12 .x10 (by decide)).trans ((hrb11 .x10 (by decide)).trans ((hrb10 .x10 (by decide)).trans hx10_b9)))]; congr 1)
          (by rw [(hrb13 .x11 (by decide)).trans ((hrb12 .x11 (by decide)).trans ((hrb11 .x11 (by decide)).trans hx11_b10))]; congr 1)
          (by rw [(hrb13 .x12 (by decide)).trans ((hrb12 .x12 (by decide)).trans hx12_b11)]; congr 1)
          ((hrb13 .x13 (by decide)).trans hx13_b12)
        have hctr_b13 : getS b13 al.centerAddr FP_L_W = ctr0 := by
          rw [getS_of_mem_eq hmb13_7, getS_of_rdW_eq fun i hi =>
            hmemb7.rdW_eq (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
              (by unfold AS18Layout.centerAddr AS18Layout.tmp1Addr OFF_AS18_CENTER OFF_AS18_TMP1 FP_L_W at *; omega),
            getS_of_mem_eq hmb6_25, hctr_s25]
        have hctr_b14 : getS b14 al.centerAddr FP_L_W = ctr0 + cv * MU (pos + v) (pos + u) := by
          have hval : getS b13 al.centerAddr 14 + getS b13 al.tmp1Addr 14 = ctr0 + cv * MU (pos + v) (pos + u) := by
            show getS b13 al.centerAddr FP_L_W + getS b13 al.tmp1Addr FP_L_W = _
            rw [hctr_b13, getS_of_mem_eq hmb13_7, ht1_b7]
          have hlo14 : -(2 ^ (64 * 14 - 1) : Int) ≤ getS b13 al.centerAddr 14 + getS b13 al.tmp1Addr 14 := by
            rw [hval]; exact hctr'_fits.1
          have hhi14 : getS b13 al.centerAddr 14 + getS b13 al.tmp1Addr 14 < (2 ^ (64 * 14 - 1) : Int) := by
            rw [hval]; exact hctr'_fits.2
          have hres := getS_add_of_nat_mod (M := 14) (by decide) hadd14 hlo14 hhi14
          show getS b14 al.centerAddr 14 = _; rw [hres, hval]
        have hmem_b14 : MemExcept s25 b14 (PnVBodyMod al) :=
          ((MemExcept.of_mem_eq hmb6_25 _).trans ((memExcept_of_memOnlyIn hmemb7).mono fun a ha => Or.inr ha)).trans
          ((MemExcept.of_mem_eq hmb13_7 _).trans ((memExcept_of_memOnlyIn hmemb14).mono fun a ha => Or.inl ha))
        have hrun_b := ((((((((((((GuardedRunsLe.of_exact rb1).thenDo rb3).thenDo
          (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo rb7).thenDo
          rb8).thenDo rb9).thenDo (GuardedRunsLe.of_exact rb10)).thenDo rb11).thenDo (GuardedRunsLe.of_exact rb12)).thenDo
          (GuardedRunsLe.of_exact rb13)).thenDo rb14
        exact ⟨b14, hrun_b.mono (by omega) (by omega), hpcb14,
          FPRegs.of_sregs (fun r hr => hrb14 r (isNotLeafTemp_of_isSReg hr)) hregsb13,
          hmem_b14, hctr_b14⟩
    obtain ⟨sB, rB, hpcB, hregsB, hmemB, hctrB⟩ := hbranch
    -- 2377..2381: as18_get_base; v += 1; jal x0, 2316
    obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := call_as18_get_base al hk1 (idx := 2377) (by omega) hpcB dec_2377
      (pc_jal_bwd (idx := 2377) (off := 2095344) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregsB
    have hregs26 := fpRegs_of_as18_get_base hr26 hregsB
    obtain ⟨s27, r27, hpc27, hm27, hx5_27, hr27⟩ := step_ld_ex (regions := regions) (s := s26)
      (idx := 2378) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc26 dec_2378
      (by rw [hx28_26, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    have hmemB_s : MemExcept s sB (PnVBodyMod al) :=
      hmem20_pn.trans ((MemExcept.of_mem_eq hm25_20 _).trans hmemB)
    have hdisj := projNormMod_disjoint_range al
    have hv_sB : rdW sB (al.as18Base + OFF_AS18_V) = BitVec.ofNat 64 v := by
      rw [hmemB_s _ (by unfold AS18Layout.as18Base OFF_AS18_V AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2)
            · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER OFF_AS18_V at h1; omega
            · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_V at h2; omega)]
      exact hv_w
    obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_addi_nat_ex (regions := regions) (s := s27)
      (idx := 2379) (rd := .x5) (rs1 := .x5) (a := v) (off := 1) (by omega) hpc27 dec_2379
      (by rw [hx5_27, rdW_of_mem_eq hm26]; exact hv_sB) (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (regions := regions) (s := s28)
      (idx := 2380) (addr := al.as18Base + 104) (by omega) hpc28 dec_2380
      (by rw [(hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans hx28_26),
              show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.1 hw_v.2.1 hw_v.2.2
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (regions := regions) (s := s29)
      (idx := 2381) (target := 2316) (off := (2096892 : BitVec 21)) (by omega) hpc29 dec_2381
      (pc_jal_bwd (idx := 2381) (off := 2096892) (target := 2316) (by decide) (by decide) (by omega) (by omega))
    have hmem30_B : MemExcept sB s30 (PnVMod al) :=
      (MemExcept.of_mem_eq (hm28.trans (hm27.trans hm26)) _).trans
      ((memExcept_of_sd fun a ha hne => hfr29 a ha hne).mono (fun a ha => by rw [ha]; exact Or.inl rfl) |>.trans
        (MemExcept.of_mem_eq hm30 _))
    have hmem30_s : MemExcept s s30 (PnVMod al) := (hmemB_s.mono fun _ h => Or.inr h).trans hmem30_B
    have hmem30_pn : MemExcept s s30 (ProjNormMod al) := hmem30_s.mono fun _ h => pnVMod_subset_projNormMod al h
    have hregs30 : FPRegs al.bl.lay s30 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr30 r).trans ((hr29 r).trans ((hr28 r hnr).trans (hr27 r hnr)))) hregs26
    -- Recurse on rem'
    obtain ⟨sf, rf, hpcf, hregsf, hx28f, hmemf, hctrf⟩ := ih (v + 1) s30 (ctr0 + cv * MU (pos + v) (pos + u))
      (by omega) (by omega) hctr'_abs hpc30 hregs30
      (by rw [hmem30_pn _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega))]; exact hpos)
      (by rw [hmem30_pn _ (by unfold AS18Layout.as18Base OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega))]; exact hm_w)
      (by rw [hmem30_s _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h0 | h1 | h2)
                · unfold OFF_AS18_U OFF_AS18_V at h0; omega
                · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER OFF_AS18_U at h1; omega
                · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_U at h2; omega)]
          exact hu_w)
      (by unfold OFF_AS18_V; rw [rdW_of_mem_eq hm30, hwr29, hx5_28])
      (fun w => by
        rw [hmem30_pn _ (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
          (hdisj.2.2 _ (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; omega) (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC OFF_AS18_NORM_ACC AS18_BETA at *; omega))]
        exact hdiff w)
      (fun w hw => by
        rw [getS_of_rdW_eq fun i hi =>
          hmem30_pn _ (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega); have := lay_sbEnd_lt_pow64 al; omega)
            (hdisj.1 _ (by have := lay_bBase_le_muAddr al.bl.lay (pos + w.val) (pos + u); omega)
              (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega); unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
        exact hMU w hw)
      (by rw [getS_of_mem_eq hm30, getS_of_rdW_eq fun i hi =>
            hfr29 _ (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
              (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega),
            getS_of_mem_eq (hm28.trans (hm27.trans hm26)), hctrB])
    have hsum_split : (∑ w : Fin m, if v ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0) =
        cv * MU (pos + v) (pos + u) + ∑ w : Fin m, if v + 1 ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0 := by
      have h1 : ∀ w : Fin m, (if v ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0) =
          (if w = ⟨v, by omega⟩ then c w * MU (pos + w.val) (pos + u) else 0) +
          (if v + 1 ≤ w.val then c w * MU (pos + w.val) (pos + u) else 0) := fun w => by
        by_cases heq : w = ⟨v, by omega⟩
        · subst heq; simp
        · have hne : w.val ≠ v := fun h => heq (Fin.ext h)
          by_cases hle : v ≤ w.val
          · have hge : v + 1 ≤ w.val := by omega
            simp [heq, hle, hge]
          · have hng : ¬ (v + 1 ≤ w.val) := by omega
            simp [heq, hle, hng]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; rfl
    have hrun_step := ((((((((((((((((((((((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
      r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
      r20).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
      (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo rB).thenDo r26).thenDo
      (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo
      (GuardedRunsLe.of_exact r30)).thenDo rf
    refine ⟨sf, hrun_step.mono (by omega) (by omega), hpcf, hregsf, hx28f, hmem30_s.trans hmemf, ?_⟩
    rw [hctrf, hsum_split]; ring

-- =====================================================================
-- 5. Outer `u`-Loop (`2293..2432`) & Full `run_as18_proj_norm` (`2285..2434`)
-- =====================================================================

/-- Tighter footprint for `pn_u_loop` (never touches `OFF_AS18_RA_SUB`). -/
private def PnUMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_U ∨
  a = al.as18Base + OFF_AS18_V ∨
  InRange a al.normAccAddr (al.normAccAddr + 8 * FP_L_W) ∨
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
  InRange a al.tmp2Addr (al.tmp2Addr + 16 * FP_L_W) ∨
  MulsHdr al.bl.lay.sb a ∨
  InRange a (al.bl.lay.tb + 9 * (8 * FP_L_W)) (al.bl.lay.tb + 11 * (8 * FP_L_W))

private theorem pnUMod_subset_projNormMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : PnUMod al a) : ProjNormMod al a :=
  Or.inr h

private theorem pnVMod_subset_pnUMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : PnVMod al a) : PnUMod al a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

set_option maxHeartbeats 800000 in
/-- Outer `u`-loop (`2293..2432`): accumulates `∑_{j=u}^{m-1} as18Term MU D pos m c j` into `NORM_ACC`. -/
private theorem pn_u_loop {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat} {c : Fin m → Int}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420)
    (hD_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600)
    (hc_abs : ∀ v : Fin m, |c v| ≤ 2 ^ 60) :
    ∀ (rem u : Nat) (s : State) (acc0 : Int),
      u + rem = m →
      0 ≤ acc0 → acc0 ≤ (u : Int) * (2 : Int) ^ 808 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2293) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u →
      (∀ w : Fin m, rdW s (al.diffVecAddr w.val) = BitVec.ofInt 64 (c w)) →
      (∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      getS s al.normAccAddr FP_L_W = acc0 →
      ∃ sf : State, GuardedRunsLe regions s sf (14 + rem * 50000) (16 + rem * 55000) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2433) ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        MemExcept s sf (PnUMod al) ∧
        getS sf al.normAccAddr FP_L_W =
          acc0 + ∑ w : Fin m, if u ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0 := by
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_m   := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u   := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  have hw_v   := al.hdr_word_ok (w := 13) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_acc := al.normAcc_ok
  have hbuf_ctr := al.center_ok
  have hbuf_t1  := al.tmp1_ok
  have hbuf_t2  := al.tmp2_ok
  have hbuf_t2_hi : BufOk regions (al.tmp2Addr + 48) 14 true := by
    have h := al.tmp2_ok.sub (off := 6) (n := 14) (by unfold FP_L_W; omega)
    simpa only [show 8 * 6 = 48 from rfl] using h
  have hbuf_ctr_hi : BufOk regions (al.centerAddr + 48) 8 true := by
    have h := al.center_ok.sub (off := 6) (n := 8) (by unfold FP_L_W; omega)
    simpa only [show 8 * 6 = 48 from rfl] using h
  have hhdr := al.bl.lay.hdr_ok
  have hsa : BufOk regions (al.bl.lay.tb + 9 * (8 * FP_L_W)) FP_L_W true := by
    have h := al.bl.lay.slot_ok (idx := 9) (w := 1) (by omega)
    simpa only [FPLayout.slot, one_mul] using h
  have hsb : BufOk regions (al.bl.lay.tb + 10 * (8 * FP_L_W)) FP_L_W true := by
    have h := al.bl.lay.slot_ok (idx := 10) (w := 1) (by omega)
    simpa only [FPLayout.slot, one_mul] using h
  have htb_lt_as18 : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
    have h1 : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by
      unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
    have h2 : al.bl.lay.bBase ≤ al.bl.lay.sbEnd := by
      unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
        FPLayout.btmpBase; omega
    unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega
  have hsb_lt_as18 : al.bl.lay.sb + 256 ≤ al.as18Base := by
    have h1 : al.bl.lay.sb + 256 = al.bl.lay.tb := rfl
    omega
  have hdisj := projNormMod_disjoint_range al
  intro rem
  induction rem with
  | zero =>
    intro u s acc0 hum hacc_nn hacc_le hpc hregs hpos hm_w hu_w hdiff hMU hD hacc
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2293) (by omega) hpc dec_2293
      (pc_jal_bwd (idx := 2293) (off := 2095680) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2294) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2294
      (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2295) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2295
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 u := by rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hu_w
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 m := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hm_w
    have hbr3 : execInstrBr s3 (.BGE .x5 .x6 (548 : BitVec 13)) = s3.setPC (BitVec.ofNat 64 (4096 + 4 * 2433)) := by
      have hge : ¬ (BitVec.ofNat 64 u).slt (BitVec.ofNat 64 m) := by
        rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega),
            bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega)]; omega
      simp only [execInstrBr, hx5_3, hx6_3', hge, not_false_eq_true, ↓reduceIte, hpc3]
      exact congrArg s3.setPC (pc_branch_fwd (idx := 2296) (off := 548) (target := 2433) (by decide) (by omega))
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3) (idx := 2296) (target := 2433)
      (by omega) hpc3 dec_2296 hbr3
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hsum0 : (∑ w : Fin m, if u ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => if_neg (by omega)
    have hrun := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4))
    refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
      FPRegs.of_sregs (fun r hr => (hr4 r).trans ((hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1,
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
      MemExcept.of_mem_eq hm4_s _,
      by rw [getS_of_mem_eq hm4_s, hacc, hsum0, add_zero]⟩
  | succ rem' ih =>
    intro u s acc0 hum hacc_nn hacc_le hpc hregs hpos hm_w hu_w hdiff hMU hD hacc
    -- 2293..2296: BGE not taken (u < m)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2293) (by omega) hpc dec_2293
      (pc_jal_bwd (idx := 2293) (off := 2095680) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2294) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2294
      (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2295) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2295
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 u := by rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hu_w
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 m := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hm_w
    have hbr3 : execInstrBr s3 (.BGE .x5 .x6 (548 : BitVec 13)) = s3.setPC (BitVec.ofNat 64 (4096 + 4 * 2297)) := by
      have hlt : (BitVec.ofNat 64 u).slt (BitVec.ofNat 64 m) := by
        rw [BitVec.slt_iff_toInt_lt, bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega),
            bv64_toInt_ofNat_lt (by unfold AS18_BETA at hm; omega)]; omega
      simp only [execInstrBr, hx5_3, hx6_3', hlt, not_true_eq_false, ↓reduceIte, hpc3]
      exact congrArg s3.setPC (pc_add4 _)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3) (idx := 2296) (target := 2297)
      (by omega) hpc3 dec_2296 hbr3
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r hr => (hr4 r).trans ((hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    -- 2297..2301: bi_zero(center, 14)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_lui1_addi_add_ex (regions := regions) (s := s4)
      (idx := 2297) (base := al.as18Base) (imm := 2064) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc4 hx28_4 dec_2297 dec_2298 dec_2299
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_li_nat_ex (regions := regions) (s := s5)
      (idx := 2300) (rd := .x11) (rd_nat := 14) (by omega) hpc5 dec_2300 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6)
      (idx := 2301) (rd := .x1) (target := lbl_bi_zero) (off := (2088312 : BitVec 21))
      (by omega) hpc6 dec_2301
      (pc_jal_bwd (idx := 2301) (off := 2088312) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s)))
    have hregs7 : FPRegs al.bl.lay s7 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr7 r hnr.1).trans ((hr6 r hnr.2.2).trans (hr5 r hnr.2.1))) hregs4
    obtain ⟨s8, r8, hpc8, hr8, hmem8, hzero8⟩ := run_bi_zero
      (regions := regions) (s := s7) (dst := al.centerAddr) (L := 14) (ret := 2302)
      hbuf_ctr (by decide) (by omega) hpc7 hx1_7
      (by rw [(hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)]; congr 1)
      ((hr7 .x11 (by decide)).trans hx11_6)
    have hregs8 : FPRegs al.bl.lay s8 := FPRegs.of_sregs (fun r hr => hr8 r (isNotLeafTemp_of_isSReg hr)) hregs7
    -- 2302..2311: as18_get_base; load diffVec[u]; bi_set_i64(center + 48, diffVec[u], 8)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := call_as18_get_base al hk1 (idx := 2302) (by omega) hpc8 dec_2302
      (pc_jal_bwd (idx := 2302) (off := 2095644) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs8
    have hregs9 := fpRegs_of_as18_get_base hr9 hregs8
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 2303) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc9 dec_2303
      (by rw [hx28_9, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hx5_10' : s10.getReg .x5 = BitVec.ofNat 64 u := by
      rw [hx5_10, rdW_of_mem_eq hm9, hmem8.rdW_eq (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega), rdW_of_mem_eq hm7_s]; exact hu_w
    obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_slli3_nat_ex (regions := regions) (s := s10)
      (idx := 2304) (rd := .x6) (rs1 := .x5) (a := u) (by omega) hpc10 dec_2304 hx5_10' (by unfold AS18_BETA at hm; omega) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx6_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
      (idx := 2305) (rd := .x6) (rs1 := .x28) (rs2 := .x6) (a := al.as18Base) (b := 8 * u)
      (by omega) hpc11 dec_2305 ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans hx28_9)) hx6_11 (by decide)
    have hw_du := (al.diffVec_word_ok (u := u) (by omega)).toRead
    have hdu_eq : al.as18Base + 8 * u + 640 = al.diffVecAddr u := by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; ring
    obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
      (idx := 2306) (rd := .x11) (addr := al.diffVecAddr u) (by omega) hpc12 dec_2306
      (by rw [hx6_12, show (640 : BitVec 12) = BitVec.ofNat 12 640 from rfl, bv64_add_sext12_nat (off := 640) (by decide), hdu_eq])
      hw_du.1 hw_du.2.1 hw_du.2.2 (by decide)
    have hx28_13 : s13.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans hx28_9)))
    obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_lui1_addi_add_ex (regions := regions) (s := s13)
      (idx := 2307) (base := al.as18Base) (imm := 2112) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc13 hx28_13 dec_2307 dec_2308 dec_2309
    obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_li_nat_ex (regions := regions) (s := s14)
      (idx := 2310) (rd := .x12) (rd_nat := 8) (by omega) hpc14 dec_2310 (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
      (idx := 2311) (rd := .x1) (target := lbl_bi_set_i64) (off := (2088344 : BitVec 21))
      (by omega) hpc15 dec_2311
      (pc_jal_bwd (idx := 2311) (off := 2088344) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm16_8 : s16.mem = s8.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9))))))
    have hregs16 : FPRegs al.bl.lay s16 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr16 r hnr.1).trans ((hr15 r hnr.2.2.2.2.2).trans ((hr14 r hnr.2.2.2.1).trans
          ((hr13 r hnr.2.2.2.2.1).trans ((hr12 r hnr.2.2.1).trans ((hr11 r hnr.2.2.1).trans (hr10 r hnr.2.1))))))) hregs9
    have hx11_16 : s16.getReg .x11 = BitVec.ofInt 64 (c ⟨u, by omega⟩) := by
      rw [(hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans hx11_13)),
          rdW_of_mem_eq (hm12.trans (hm11.trans (hm10.trans hm9))),
          hmem8.rdW_eq (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
            (by unfold AS18Layout.diffVecAddr AS18Layout.centerAddr OFF_AS18_DIFF_VEC OFF_AS18_CENTER AS18_BETA at *; omega),
          rdW_of_mem_eq hm7_s]
      exact hdiff ⟨u, by omega⟩
    obtain ⟨s17, r17, hpc17, hr17, hmem17, hset17⟩ := run_bi_set_i64
      (regions := regions) (s := s16) (dst := al.centerAddr + 48) (L := 8) (ret := 2312)
      (val := BitVec.ofInt 64 (c ⟨u, by omega⟩)) hbuf_ctr_hi (by decide) (by decide) (by omega) hpc16 hx1_16
      (by rw [(hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)]; congr 1)
      hx11_16 ((hr16 .x12 (by decide)).trans hx12_15)
    have hregs17 : FPRegs al.bl.lay s17 := FPRegs.of_sregs (fun r hr => hr17 r (isNotLeafTemp_of_isSReg hr)) hregs16
    have hctr_17 : getS s17 al.centerAddr FP_L_W = c ⟨u, by omega⟩ * (2 : Int) ^ FP_P := by
      have hlo6 : getU s17 al.centerAddr 6 = 0 := by
        rw [getU_of_rdW_eq fun i hi => hmem17.rdW_eq (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by omega),
            getU_of_mem_eq hm16_8]
        have hsplit := getU_split s8 al.centerAddr 6 8
        rw [show 6 + 8 = 14 from rfl, hzero8] at hsplit; omega
      have hres := getS_center_init hlo6 hset17
      have htoInt : (BitVec.ofInt 64 (c ⟨u, by omega⟩)).toInt = c ⟨u, by omega⟩ :=
        bv64_toInt_ofInt_abs (hc_abs ⟨u, by omega⟩)
      rwa [htoInt] at hres
    -- 2312..2315: as18_get_base; v = u + 1
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := call_as18_get_base al hk1 (idx := 2312) (by omega) hpc17 dec_2312
      (pc_jal_bwd (idx := 2312) (off := 2095604) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs17
    have hregs18 := fpRegs_of_as18_get_base hr18 hregs17
    have hmem17_s : MemExcept s s17 (PnVMod al) :=
      ((MemExcept.of_mem_eq hm7_s _).trans ((memExcept_of_memOnlyIn hmem8).mono fun a ha => Or.inr (Or.inl ha))).trans
      ((MemExcept.of_mem_eq hm16_8 _).trans ((memExcept_of_memOnlyIn hmem17).mono fun a ha =>
        Or.inr (Or.inl (by unfold InRange at ha ⊢; omega))))
    obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 2313) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc18 dec_2313
      (by rw [hx28_18, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hx5_19' : s19.getReg .x5 = BitVec.ofNat 64 u := by
      rw [hx5_19, rdW_of_mem_eq hm18, hmem17_s _ (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h0 | h1 | h2)
            · unfold OFF_AS18_V at h0; omega
            · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER at h1; omega
            · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 at h2; omega)]
      exact hu_w
    obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_addi_nat_ex (regions := regions) (s := s19)
      (idx := 2314) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (by omega) hpc19 dec_2314 hx5_19' (by decide) (by decide) (by decide)
    obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
      (idx := 2315) (addr := al.as18Base + 104) (by omega) hpc20 dec_2315
      (by rw [(hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans hx28_18),
              show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (off := 104) (by decide)])
      hw_v.1 hw_v.2.1 hw_v.2.2
    have hmem21_s : MemExcept s s21 (PnVMod al) :=
      hmem17_s.trans ((MemExcept.of_mem_eq (hm20.trans (hm19.trans hm18)) _).trans
        ((memExcept_of_sd fun a ha hne => hfr21 a ha hne).mono fun a ha => by rw [ha]; exact Or.inl rfl))
    have hmem21_pn : MemExcept s s21 (ProjNormMod al) := hmem21_s.mono fun _ h => pnVMod_subset_projNormMod al h
    have hregs21 : FPRegs al.bl.lay s21 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr21 r).trans ((hr20 r hnr).trans (hr19 r hnr))) hregs18
    -- Call pn_v_loop (2316..2381) -> 2382!
    have hctr0_abs : |c ⟨u, by omega⟩ * (2 : Int) ^ FP_P| ≤ (1 + (u + 1 - (u + 1) : Nat)) * (2 : Int) ^ 482 := by
      have h1 : |c ⟨u, by omega⟩ * (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 60 * (2 : Int) ^ 384 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : Int) < (2 : Int) ^ FP_P)]
        exact mul_le_mul_of_nonneg_right (hc_abs ⟨u, by omega⟩) (by positivity)
      have h2 : (2 : Int) ^ 60 * (2 : Int) ^ 384 ≤ (2 : Int) ^ 482 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by decide)
      simpa using h1.trans h2
    obtain ⟨s22, r22, hpc22, hregs22, hx28_22, hmem22, hctr22⟩ := pn_v_loop al hk1 hstop hm (by omega) hMU_abs hc_abs
      rem' (u + 1) s21 (c ⟨u, by omega⟩ * (2 : Int) ^ FP_P) (by omega) (by omega) hctr0_abs hpc21 hregs21
      (by rw [hmem21_pn _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega))]; exact hpos)
      (by rw [hmem21_pn _ (by unfold AS18Layout.as18Base OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega))]; exact hm_w)
      (by rw [hmem21_s _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h0 | h1 | h2)
                · unfold OFF_AS18_U OFF_AS18_V at h0; omega
                · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER OFF_AS18_U at h1; omega
                · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_U at h2; omega)]; exact hu_w)
      (by unfold OFF_AS18_V; rw [hwr21, hx5_20])
      (fun w => by
        rw [hmem21_pn _ (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
          (hdisj.2.2 _ (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; omega) (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC OFF_AS18_NORM_ACC AS18_BETA at *; omega))]
        exact hdiff w)
      (fun w hw => by
        rw [getS_of_rdW_eq fun i hi =>
          hmem21_pn _ (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega); have := lay_sbEnd_lt_pow64 al; omega)
            (hdisj.1 _ (by have := lay_bBase_le_muAddr al.bl.lay (pos + w.val) (pos + u); omega)
              (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega); unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
        exact hMU (pos + w.val) (pos + u) (by omega) (by omega))
      (by rw [getS_of_rdW_eq fun i hi => hfr21 _ (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
            (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega),
            getS_of_mem_eq (hm20.trans (hm19.trans hm18)), hctr_17])
    have hmem22_s : MemExcept s s22 (PnVMod al) := hmem21_s.trans hmem22
    have hctr22_eq : getS s22 al.centerAddr FP_L_W = as18Center MU pos m c u (by omega) := by
      rw [hctr22]; unfold as18Center
      refine congrArg (c ⟨u, by omega⟩ * (2 : Int) ^ FP_P + ·) (Finset.sum_congr rfl fun w _ => ?_)
      have hiff : (u + 1 ≤ w.val) ↔ (u < w.val) := by omega
      simp only [hiff]
    set ctr_u := as18Center MU pos m c u (by omega)
    have hctr_u_abs : |ctr_u| ≤ (2 : Int) ^ 488 :=
      as18Center_abs_le hstop hm (by omega) hMU_abs hc_abs
    -- 2382..2392: bi_mul_s(tmp2, center, center, 14)
    obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_lui1_addi_add_ex (regions := regions) (s := s22)
      (idx := 2382) (base := al.as18Base) (imm := 2288) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc22 hx28_22 dec_2382 dec_2383 dec_2384
    obtain ⟨s24, r24, hpc24, hm24, hx11_24, hr24⟩ := step_lui1_addi_add_ex (regions := regions) (s := s23)
      (idx := 2385) (base := al.as18Base) (imm := 2064) (rd := .x11)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc23 ((hr23 .x28 (by decide)).trans hx28_22) dec_2385 dec_2386 dec_2387
    obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_addi_nat_ex (regions := regions) (s := s24)
      (idx := 2388) (rd := .x12) (rs1 := .x11) (a := al.as18Base + 2064) (off := 0) (by omega) hpc24 dec_2388 hx11_24 (by decide) (by decide) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx13_26, hr26⟩ := step_li_nat_ex (regions := regions) (s := s25)
      (idx := 2389) (rd := .x13) (rd_nat := 14) (by omega) hpc25 dec_2389 (by decide) (by decide) (by decide)
    have hregs26 : FPRegs al.bl.lay s26 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr26 r hnr.2.2.2).trans ((hr25 r hnr.2.2.1).trans ((hr24 r hnr.2.1).trans (hr23 r hnr.1)))) hregs22
    obtain ⟨s27, r27, hpc27, hm27, _, hr27⟩ := step_addi_nat_ex (regions := regions) (s := s26)
      (idx := 2390) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc26 dec_2390 hregs26.hx9 (by decide) (by decide) (by decide)
    obtain ⟨s28, r28, hpc28, hm28, _, hr28⟩ := step_addi_nat_ex (regions := regions) (s := s27)
      (idx := 2391) (rd := .x15) (rs1 := .x9) (a := FP_L_W) (off := 256) (by omega) hpc27 dec_2391 ((hr27 .x9 (by decide)).trans hregs26.hx9) (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (regions := regions) (s := s28)
      (idx := 2392) (rd := .x1) (target := lbl_bi_mul_s) (off := (2088660 : BitVec 21))
      (by omega) hpc28 dec_2392
      (pc_jal_bwd (idx := 2392) (off := 2088660) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm29_22 : s29.mem = s22.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans hm23)))))
    have hregs29 : FPRegs al.bl.lay s29 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x14 ∧ r ≠ .x15 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr29 r hnr.1).trans ((hr28 r hnr.2.2).trans (hr27 r hnr.2.1))) hregs26
    obtain ⟨s30, r30, hpc30, hr30, hmem30, hmul30⟩ := run_bi_mul_s
      (regions := regions) (s := s29) (dst := al.tmp2Addr) (pa := al.centerAddr) (pb := al.centerAddr)
      (L := 14) (sb := al.bl.lay.sb) (tb := al.bl.lay.tb) (ret := 2393)
      hbuf_t2 hbuf_ctr.toRead hbuf_ctr.toRead hsa hsb hhdr (by decide) (by decide) (by omega)
      (Or.inr (by unfold AS18Layout.tmp2Addr OFF_AS18_TMP2 FP_L_W at *; omega))
      (Or.inl (by unfold AS18Layout.centerAddr OFF_AS18_CENTER FP_L_W at *; omega))
      (Or.inl (by unfold AS18Layout.centerAddr OFF_AS18_CENTER FP_L_W at *; omega))
      (Or.inl (by unfold AS18Layout.centerAddr OFF_AS18_CENTER FP_L_W at *; omega))
      (Or.inr (by unfold FPLayout.tb; omega))
      (Or.inr (by unfold FPLayout.tb; omega))
      (Or.inr (by unfold AS18Layout.tmp2Addr OFF_AS18_TMP2; omega))
      (Or.inr (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega))
      (Or.inr (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega))
      hpc29 hx1_29
      (by rw [(hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans hx10_23)))))]; congr 1)
      (by rw [(hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans hx11_24))))]; congr 1)
      (by rw [(hr29 .x12 (by decide)).trans ((hr28 .x12 (by decide)).trans ((hr27 .x12 (by decide)).trans ((hr26 .x12 (by decide)).trans hx12_25)))]; congr 1)
      ((hr29 .x13 (by decide)).trans ((hr28 .x13 (by decide)).trans ((hr27 .x13 (by decide)).trans hx13_26)))
      hregs29.hx18 hregs29.hx21 hregs29.hx22
    have hregs30 : FPRegs al.bl.lay s30 := FPRegs.of_sregs (fun r hr => hr30 r (isCalleeSaved_of_isSReg hr)) hregs29
    have hsq30 : getS s30 (al.tmp2Addr + 48) 14 = (ctr_u * ctr_u) / (2 : Int) ^ FP_P := by
      have hmul' : getS s30 al.tmp2Addr 28 = ctr_u * ctr_u := by
        have h28 : getS s30 al.tmp2Addr (2 * 14) = getS s29 al.centerAddr 14 * getS s29 al.centerAddr 14 := hmul30
        have hc29 : getS s29 al.centerAddr 14 = ctr_u := by
          show getS s29 al.centerAddr FP_L_W = _; rw [getS_of_mem_eq hm29_22, hctr22_eq]
        rw [hc29] at h28; exact h28
      have hlt : getS s30 al.tmp2Addr 28 < (2 : Int) ^ (64 * 19 + 63) := by
        rw [hmul']
        have h1 : ctr_u * ctr_u ≤ (2 : Int) ^ 976 := by
          have h := mul_le_mul hctr_u_abs hctr_u_abs (abs_nonneg _) (by positivity)
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg ctr_u), ← pow_add] at h; exact h
        have h2 : (2 : Int) ^ 976 < (2 : Int) ^ (64 * 19 + 63) :=
          pow_lt_pow_right₀ (by norm_num) (by decide)
        exact lt_of_le_of_lt h1 h2
      rw [getS_hi14_of_nonneg (by rw [hmul']; exact mul_self_nonneg ctr_u) hlt, hmul']
    -- 2393..2401: bi_copy(tmp1, tmp2 + 48, 14)
    obtain ⟨s31, r31, hpc31, hm31, hx28_31, hr31⟩ := call_as18_get_base al hk1 (idx := 2393) (by omega) hpc30 dec_2393
      (pc_jal_bwd (idx := 2393) (off := 2095280) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs30
    have hregs31 := fpRegs_of_as18_get_base hr31 hregs30
    obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_lui1_addi_add_ex (regions := regions) (s := s31)
      (idx := 2394) (base := al.as18Base) (imm := 2176) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc31 hx28_31 dec_2394 dec_2395 dec_2396
    obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_lui1_addi_add_ex (regions := regions) (s := s32)
      (idx := 2397) (base := al.as18Base) (imm := 2336) (rd := .x11)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc32 ((hr32 .x28 (by decide)).trans hx28_31) dec_2397 dec_2398 dec_2399
    obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_li_nat_ex (regions := regions) (s := s33)
      (idx := 2400) (rd := .x12) (rd_nat := 14) (by omega) hpc33 dec_2400 (by decide) (by decide) (by decide)
    obtain ⟨s35, r35, hpc35, hm35, hx1_35, hr35⟩ := step_jal_ex (regions := regions) (s := s34)
      (idx := 2401) (rd := .x1) (target := lbl_bi_copy) (off := (2087944 : BitVec 21))
      (by omega) hpc34 dec_2401
      (pc_jal_bwd (idx := 2401) (off := 2087944) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm35_30 : s35.mem = s30.mem := hm35.trans (hm34.trans (hm33.trans (hm32.trans hm31)))
    have hregs35 : FPRegs al.bl.lay s35 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr35 r hnr.1).trans ((hr34 r hnr.2.2.2).trans ((hr33 r hnr.2.2.1).trans (hr32 r hnr.2.1)))) hregs31
    obtain ⟨s36, r36, hpc36, hr36, hmem36, hcp36, _⟩ := run_bi_copy
      (regions := regions) (s := s35) (dst := al.tmp1Addr) (src := al.tmp2Addr + 48) (L := 14) (ret := 2402)
      hbuf_t1 hbuf_t2_hi.toRead
      (Or.inr (Or.inl (by unfold AS18Layout.tmp1Addr AS18Layout.tmp2Addr OFF_AS18_TMP1 OFF_AS18_TMP2; omega)))
      (by decide) (by omega) hpc35 hx1_35
      (by rw [(hr35 .x10 (by decide)).trans ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans hx10_32))]; congr 1)
      (by rw [(hr35 .x11 (by decide)).trans ((hr34 .x11 (by decide)).trans hx11_33)]; congr 1)
      ((hr35 .x12 (by decide)).trans hx12_34)
    have hregs36 : FPRegs al.bl.lay s36 := FPRegs.of_sregs (fun r hr => hr36 r (isNotLeafTemp_of_isSReg hr)) hregs35
    have ht1_36 : getS s36 al.tmp1Addr FP_L_W = (ctr_u * ctr_u) / (2 : Int) ^ FP_P := by
      have hU : getU s36 al.tmp1Addr 14 = getU s30 (al.tmp2Addr + 48) 14 := by
        rw [hcp36, getU_of_mem_eq hm35_30]
      show getS s36 al.tmp1Addr 14 = _
      rw [getS_eq_of_getU_eq hU, hsq30]
    have hmem36_s : MemExcept s s36 (PnUMod al) :=
      (hmem22_s.mono fun _ h => pnVMod_subset_pnUMod al h).trans
      (((MemExcept.of_mem_eq hm29_22 _).trans (hmem30.mono fun a ha => by
        rcases ha with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))))) |>.trans
      ((MemExcept.of_mem_eq hm35_30 _).trans ((memExcept_of_memOnlyIn hmem36).mono fun a ha =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))
    have hmem36_pn : MemExcept s s36 (ProjNormMod al) := hmem36_s.mono fun _ h => pnUMod_subset_projNormMod al h
    -- 2402..2418: bi_mul_s(tmp2, tmp1, &D[pos+u], 14)
    obtain ⟨s37, r37, hpc37, hm37, hx28_37, hr37⟩ := call_as18_get_base al hk1 (idx := 2402) (by omega) hpc36 dec_2402
      (pc_jal_bwd (idx := 2402) (off := 2095244) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs36
    have hregs37 := fpRegs_of_as18_get_base hr37 hregs36
    obtain ⟨s38, r38, hpc38, hm38, hx5_38, hr38⟩ := step_ld_ex (regions := regions) (s := s37)
      (idx := 2403) (rd := .x5) (addr := al.as18Base + 56) (by omega) hpc37 dec_2403
      (by rw [hx28_37, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)])
      hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
    obtain ⟨s39, r39, hpc39, hm39, hx6_39, hr39⟩ := step_ld_ex (regions := regions) (s := s38)
      (idx := 2404) (rd := .x6) (addr := al.as18Base + 96) (by omega) hpc38 dec_2404
      (by rw [(hr38 .x28 (by decide)).trans hx28_37, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hx5_39 : s39.getReg .x5 = BitVec.ofNat 64 pos := by
      rw [hr39 .x5 (by decide), hx5_38, rdW_of_mem_eq hm37,
          hmem36_pn _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by omega) (by omega))]
      exact hpos
    have hu_36 : rdW s36 (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u := by
      rw [hmem36.rdW_eq (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_U; omega),
          rdW_of_mem_eq hm35_30,
          hmem30 _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h1 | h2 | h3)
                · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 OFF_AS18_U at h1; omega
                · unfold MulsHdr InRange OFF_AS18_U at h2; rcases h2 with h2 | h2 | h2 | h2 <;> omega
                · unfold InRange OFF_AS18_U at h3; unfold FP_L_W at htb_lt_as18; omega),
          rdW_of_mem_eq hm29_22,
          hmem22_s _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h0 | h1 | h2)
                · unfold OFF_AS18_U OFF_AS18_V at h0; omega
                · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER OFF_AS18_U at h1; omega
                · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 OFF_AS18_U at h2; omega)]
      exact hu_w
    have hx6_39' : s39.getReg .x6 = BitVec.ofNat 64 u := by
      rw [hx6_39, rdW_of_mem_eq (hm38.trans hm37)]; exact hu_36
    obtain ⟨s40, r40, hpc40, hm40, hx5_40, hr40⟩ := step_add_nat_ex (regions := regions) (s := s39)
      (idx := 2405) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos) (b := u)
      (by omega) hpc39 dec_2405 hx5_39 hx6_39' (by decide)
    obtain ⟨s41, r41, hpc41, hm41, hx6_41, hr41⟩ := step_li_nat_ex (regions := regions) (s := s40)
      (idx := 2406) (rd := .x6) (rd_nat := 112) (by omega) hpc40 dec_2406 (by decide) (by decide) (by decide)
    obtain ⟨s42, r42, hpc42, hm42, hx5_42, hr42⟩ := step_mul_nat_ex (regions := regions) (s := s41)
      (idx := 2407) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos + u) (b := 112)
      (by omega) hpc41 dec_2407 ((hr41 .x5 (by decide)).trans hx5_40) hx6_41 (by decide)
    have hregs42 : FPRegs al.bl.lay s42 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr42 r hnr.1).trans ((hr41 r hnr.2).trans ((hr40 r hnr.1).trans ((hr39 r hnr.2).trans (hr38 r hnr.1))))) hregs37
    obtain ⟨s43, r43, hpc43, hm43, hx12_43, hr43⟩ := step_add_nat_ex (regions := regions) (s := s42)
      (idx := 2408) (rd := .x12) (rs1 := .x23) (rs2 := .x5) (a := al.bl.lay.dBase) (b := (pos + u) * 112)
      (by omega) hpc42 dec_2408 hregs42.hx23 hx5_42 (by decide)
    have hx28_43 : s43.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr43 .x28 (by decide)).trans ((hr42 .x28 (by decide)).trans ((hr41 .x28 (by decide)).trans
        ((hr40 .x28 (by decide)).trans ((hr39 .x28 (by decide)).trans ((hr38 .x28 (by decide)).trans hx28_37)))))
    obtain ⟨s44, r44, hpc44, hm44, hx11_44, hr44⟩ := step_lui1_addi_add_ex (regions := regions) (s := s43)
      (idx := 2409) (base := al.as18Base) (imm := 2176) (rd := .x11)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc43 hx28_43 dec_2409 dec_2410 dec_2411
    obtain ⟨s45, r45, hpc45, hm45, hx10_45, hr45⟩ := step_lui1_addi_add_ex (regions := regions) (s := s44)
      (idx := 2412) (base := al.as18Base) (imm := 2288) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc44 ((hr44 .x28 (by decide)).trans hx28_43) dec_2412 dec_2413 dec_2414
    obtain ⟨s46, r46, hpc46, hm46, hx13_46, hr46⟩ := step_li_nat_ex (regions := regions) (s := s45)
      (idx := 2415) (rd := .x13) (rd_nat := 14) (by omega) hpc45 dec_2415 (by decide) (by decide) (by decide)
    have hregs46 : FPRegs al.bl.lay s46 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr46 r hnr.2.2.2).trans ((hr45 r hnr.1).trans ((hr44 r hnr.2.1).trans (hr43 r hnr.2.2.1)))) hregs42
    obtain ⟨s47, r47, hpc47, hm47, _, hr47⟩ := step_addi_nat_ex (regions := regions) (s := s46)
      (idx := 2416) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc46 dec_2416 hregs46.hx9 (by decide) (by decide) (by decide)
    obtain ⟨s48, r48, hpc48, hm48, _, hr48⟩ := step_addi_nat_ex (regions := regions) (s := s47)
      (idx := 2417) (rd := .x15) (rs1 := .x9) (a := FP_L_W) (off := 256) (by omega) hpc47 dec_2417 ((hr47 .x9 (by decide)).trans hregs46.hx9) (by decide) (by decide) (by decide)
    obtain ⟨s49, r49, hpc49, hm49, hx1_49, hr49⟩ := step_jal_ex (regions := regions) (s := s48)
      (idx := 2418) (rd := .x1) (target := lbl_bi_mul_s) (off := (2088556 : BitVec 21))
      (by omega) hpc48 dec_2418
      (pc_jal_bwd (idx := 2418) (off := 2088556) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm49_36 : s49.mem = s36.mem :=
      hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans
        (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37)))))))))))
    have hregs49 : FPRegs al.bl.lay s49 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x14 ∧ r ≠ .x15 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr49 r hnr.1).trans ((hr48 r hnr.2.2).trans (hr47 r hnr.2.1))) hregs46
    have hr_ok := (al.bl.lay.dAddr_ok (j := pos + u) (by omega)).toRead
    have hr_addr_eq : al.bl.lay.dBase + (pos + u) * 112 = al.bl.lay.dAddr (pos + u) := by
      unfold FPLayout.dAddr FP_L_W; ring
    have hr_ge_tb : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.dAddr (pos + u) := by
      have h1 : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by
        unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
      have h2 := lay_bBase_le_rAddr al.bl.lay (j := pos + u)
      omega
    have hr_ge_sb : al.bl.lay.sb + 256 ≤ al.bl.lay.dAddr (pos + u) := by
      have : al.bl.lay.sb + 256 = al.bl.lay.tb := rfl
      omega
    obtain ⟨s50, r50, hpc50, hr50, hmem50, hmul50⟩ := run_bi_mul_s
      (regions := regions) (s := s49) (dst := al.tmp2Addr) (pa := al.tmp1Addr) (pb := al.bl.lay.dAddr (pos + u))
      (L := 14) (sb := al.bl.lay.sb) (tb := al.bl.lay.tb) (ret := 2419)
      hbuf_t2 hbuf_t1.toRead hr_ok hsa hsb hhdr (by decide) (by decide) (by omega)
      (Or.inr (by unfold AS18Layout.tmp2Addr OFF_AS18_TMP2 FP_L_W at *; omega))
      (Or.inl (by unfold AS18Layout.tmp1Addr OFF_AS18_TMP1 FP_L_W at *; omega))
      (Or.inl (by unfold FP_L_W at *; omega))
      (Or.inl (by unfold FP_L_W at *; omega))
      (Or.inr (by unfold FPLayout.tb; omega))
      (Or.inr (by unfold FPLayout.tb; omega))
      (Or.inr (by unfold AS18Layout.tmp2Addr OFF_AS18_TMP2; omega))
      (Or.inr (by unfold AS18Layout.tmp1Addr OFF_AS18_TMP1; omega))
      (Or.inr hr_ge_sb)
      hpc49 hx1_49
      (by rw [(hr49 .x10 (by decide)).trans ((hr48 .x10 (by decide)).trans ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans hx10_45)))]; congr 1)
      (by rw [(hr49 .x11 (by decide)).trans ((hr48 .x11 (by decide)).trans ((hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans ((hr45 .x11 (by decide)).trans hx11_44))))]; congr 1)
      (by rw [(hr49 .x12 (by decide)).trans ((hr48 .x12 (by decide)).trans ((hr47 .x12 (by decide)).trans ((hr46 .x12 (by decide)).trans ((hr45 .x12 (by decide)).trans ((hr44 .x12 (by decide)).trans hx12_43))))), hr_addr_eq])
      ((hr49 .x13 (by decide)).trans ((hr48 .x13 (by decide)).trans ((hr47 .x13 (by decide)).trans hx13_46)))
      hregs49.hx18 hregs49.hx21 hregs49.hx22
    have hregs50 : FPRegs al.bl.lay s50 := FPRegs.of_sregs (fun r hr => hr50 r (isCalleeSaved_of_isSReg hr)) hregs49
    have hDu_49 : getS s49 (al.bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u) := by
      rw [getS_of_mem_eq hm49_36, getS_of_rdW_eq fun i hi =>
        hmem36_pn _ (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := pos + u) (by omega); have := lay_sbEnd_lt_pow64 al; omega)
          (hdisj.1 _ (by have := lay_bBase_le_rAddr al.bl.lay (j := pos + u); omega)
            (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := pos + u) (by omega); unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
      exact hD (pos + u) (by omega)
    have hterm50 : getS s50 (al.tmp2Addr + 48) 14 = as18Term MU D pos m c u (by omega) := by
      have hmul' : getS s50 al.tmp2Addr 28 = ((ctr_u * ctr_u) / (2 : Int) ^ FP_P) * D (pos + u) := by
        have h28 : getS s50 al.tmp2Addr (2 * 14) = getS s49 al.tmp1Addr 14 * getS s49 (al.bl.lay.dAddr (pos + u)) 14 := hmul50
        have ha49 : getS s49 al.tmp1Addr 14 = (ctr_u * ctr_u) / (2 : Int) ^ FP_P := by
          show getS s49 al.tmp1Addr FP_L_W = _; rw [getS_of_mem_eq hm49_36, ht1_36]
        have hb49 : getS s49 (al.bl.lay.dAddr (pos + u)) 14 = D (pos + u) := hDu_49
        rw [ha49, hb49] at h28; exact h28
      have hDu_b := hD_bounds (pos + u) (by omega)
      have hq1_nn : 0 ≤ (ctr_u * ctr_u) / (2 : Int) ^ FP_P := Int.ediv_nonneg (mul_self_nonneg _) (two_pow_pos_int FP_P).le
      have hq1_le : (ctr_u * ctr_u) / (2 : Int) ^ FP_P ≤ (2 : Int) ^ 592 := by
        have h1 : ctr_u * ctr_u ≤ (2 : Int) ^ 976 := by
          have := mul_le_mul hctr_u_abs hctr_u_abs (abs_nonneg _) (two_pow_pos_int 488).le
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg ctr_u), ← pow_add] at this; exact this
        exact int_ediv_le_two_pow (a := 976) (b := 592) (c := FP_P) rfl h1
      have hlt : getS s50 al.tmp2Addr 28 < (2 : Int) ^ (64 * 19 + 63) := by
        rw [hmul']
        have h1 : ((ctr_u * ctr_u) / (2 : Int) ^ FP_P) * D (pos + u) ≤ (2 : Int) ^ 1192 := by
          have := mul_le_mul hq1_le hDu_b.2.le hDu_b.1 (two_pow_pos_int 592).le
          rwa [← pow_add] at this
        have h2 : (2 : Int) ^ 1192 < (2 : Int) ^ (64 * 19 + 63) := two_pow_lt_int (by decide)
        exact lt_of_le_of_lt h1 h2
      rw [getS_hi14_of_nonneg (by rw [hmul']; exact mul_nonneg hq1_nn hDu_b.1) hlt, hmul']; rfl
    have hterm_le : as18Term MU D pos m c u (by omega) ≤ (2 : Int) ^ 808 := by
      unfold as18Term
      have hDu_b := hD_bounds (pos + u) (by omega)
      have hq1_le : (ctr_u * ctr_u) / (2 : Int) ^ FP_P ≤ (2 : Int) ^ 592 := by
        have h1 : ctr_u * ctr_u ≤ (2 : Int) ^ 976 := by
          have := mul_le_mul hctr_u_abs hctr_u_abs (abs_nonneg _) (two_pow_pos_int 488).le
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg ctr_u), ← pow_add] at this; exact this
        exact int_ediv_le_two_pow (a := 976) (b := 592) (c := FP_P) rfl h1
      have hprod : ((ctr_u * ctr_u) / (2 : Int) ^ FP_P) * D (pos + u) ≤ (2 : Int) ^ 1192 := by
        have := mul_le_mul hq1_le hDu_b.2.le hDu_b.1 (two_pow_pos_int 592).le
        rwa [← pow_add] at this
      exact int_ediv_le_two_pow (a := 1192) (b := 808) (c := FP_P) rfl hprod
    -- 2419..2427: bi_add(normAcc, normAcc, tmp2 + 48, 14)
    obtain ⟨s51, r51, hpc51, hm51, hx28_51, hr51⟩ := call_as18_get_base al hk1 (idx := 2419) (by omega) hpc50 dec_2419
      (pc_jal_bwd (idx := 2419) (off := 2095176) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs50
    have hregs51 := fpRegs_of_as18_get_base hr51 hregs50
    obtain ⟨s52, r52, hpc52, hm52, hx10_52, hr52⟩ := step_li_nat_ex (regions := regions) (s := s51)
      (idx := 2420) (rd := .x10) (rd_nat := 1952) (by omega) hpc51 dec_2420 (by decide) (by decide) (by decide)
    obtain ⟨s53, r53, hpc53, hm53, hx10_53, hr53⟩ := step_add_nat_ex (regions := regions) (s := s52)
      (idx := 2421) (rd := .x10) (rs1 := .x28) (rs2 := .x10) (a := al.as18Base) (b := 1952)
      (by omega) hpc52 dec_2421 ((hr52 .x28 (by decide)).trans hx28_51) hx10_52 (by decide)
    obtain ⟨s54, r54, hpc54, hm54, hx11_54, hr54⟩ := step_addi_nat_ex (regions := regions) (s := s53)
      (idx := 2422) (rd := .x11) (rs1 := .x10) (a := al.as18Base + 1952) (off := 0) (by omega) hpc53 dec_2422 hx10_53 (by decide) (by decide) (by decide)
    obtain ⟨s55, r55, hpc55, hm55, hx12_55, hr55⟩ := step_lui1_addi_add_ex (regions := regions) (s := s54)
      (idx := 2423) (base := al.as18Base) (imm := 2336) (rd := .x12)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc54
      ((hr54 .x28 (by decide)).trans ((hr53 .x28 (by decide)).trans ((hr52 .x28 (by decide)).trans hx28_51))) dec_2423 dec_2424 dec_2425
    obtain ⟨s56, r56, hpc56, hm56, hx13_56, hr56⟩ := step_li_nat_ex (regions := regions) (s := s55)
      (idx := 2426) (rd := .x13) (rd_nat := 14) (by omega) hpc55 dec_2426 (by decide) (by decide) (by decide)
    obtain ⟨s57, r57, hpc57, hm57, hx1_57, hr57⟩ := step_jal_ex (regions := regions) (s := s56)
      (idx := 2427) (rd := .x1) (target := lbl_bi_add) (off := (2087976 : BitVec 21))
      (by omega) hpc56 dec_2427
      (pc_jal_bwd (idx := 2427) (off := 2087976) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm57_50 : s57.mem = s50.mem := hm57.trans (hm56.trans (hm55.trans (hm54.trans (hm53.trans (hm52.trans hm51)))))
    have hregs57 : FPRegs al.bl.lay s57 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr57 r hnr.1).trans ((hr56 r hnr.2.2.2.2).trans ((hr55 r hnr.2.2.2.1).trans
          ((hr54 r hnr.2.2.1).trans ((hr53 r hnr.2.1).trans (hr52 r hnr.2.1)))))) hregs51
    obtain ⟨s58, r58, hpc58, hr58, hmem58, hadd58⟩ := run_bi_add
      (regions := regions) (s := s57) (dst := al.normAccAddr) (pa := al.normAccAddr) (pb := al.tmp2Addr + 48) (L := 14) (ret := 2428)
      hbuf_acc hbuf_acc.toRead hbuf_t2_hi.toRead (Or.inl rfl)
      (Or.inr (Or.inl (by unfold AS18Layout.normAccAddr AS18Layout.tmp2Addr OFF_AS18_NORM_ACC OFF_AS18_TMP2; omega)))
      (by decide) (by omega) hpc57 hx1_57
      (by rw [(hr57 .x10 (by decide)).trans ((hr56 .x10 (by decide)).trans ((hr55 .x10 (by decide)).trans ((hr54 .x10 (by decide)).trans hx10_53)))]; congr 1)
      (by rw [(hr57 .x11 (by decide)).trans ((hr56 .x11 (by decide)).trans ((hr55 .x11 (by decide)).trans hx11_54))]; congr 1)
      (by rw [(hr57 .x12 (by decide)).trans ((hr56 .x12 (by decide)).trans hx12_55)]; congr 1)
      ((hr57 .x13 (by decide)).trans hx13_56)
    have hregs58 : FPRegs al.bl.lay s58 := FPRegs.of_sregs (fun r hr => hr58 r (isNotLeafTemp_of_isSReg hr)) hregs57
    -- Show normAcc was unchanged up to s57!
    have hacc_57 : getS s57 al.normAccAddr FP_L_W = acc0 := by
      have h50_s : getS s50 al.normAccAddr FP_L_W = getS s al.normAccAddr FP_L_W :=
        getS_of_rdW_eq fun i hi => by
          rw [hmem50 _ (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
                (by rintro (h1 | h2 | h3)
                    · unfold InRange AS18Layout.normAccAddr AS18Layout.tmp2Addr OFF_AS18_NORM_ACC OFF_AS18_TMP2 at h1; unfold FP_L_W at hi; omega
                    · unfold MulsHdr InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h2; rcases h2 with h2 | h2 | h2 | h2 <;> omega
                    · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h3; unfold FP_L_W at htb_lt_as18; omega),
              rdW_of_mem_eq hm49_36,
              hmem36.rdW_eq (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
                (by unfold AS18Layout.normAccAddr AS18Layout.tmp1Addr OFF_AS18_NORM_ACC OFF_AS18_TMP1 FP_L_W at *; omega),
              rdW_of_mem_eq hm35_30,
              hmem30 _ (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
                (by rintro (h1 | h2 | h3)
                    · unfold InRange AS18Layout.normAccAddr AS18Layout.tmp2Addr OFF_AS18_NORM_ACC OFF_AS18_TMP2 at h1; unfold FP_L_W at hi; omega
                    · unfold MulsHdr InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h2; rcases h2 with h2 | h2 | h2 | h2 <;> omega
                    · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h3; unfold FP_L_W at htb_lt_as18; omega),
              rdW_of_mem_eq hm29_22,
              hmem22_s _ (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
                (by rintro (h0 | h1 | h2)
                    · unfold AS18Layout.normAccAddr OFF_AS18_NORM_ACC OFF_AS18_V at h0; omega
                    · unfold InRange AS18Layout.normAccAddr AS18Layout.centerAddr OFF_AS18_NORM_ACC OFF_AS18_CENTER at h1; unfold FP_L_W at hi; omega
                    · unfold InRange AS18Layout.normAccAddr AS18Layout.tmp1Addr OFF_AS18_NORM_ACC OFF_AS18_TMP1 at h2; unfold FP_L_W at hi; omega)]
      rw [getS_of_mem_eq hm57_50, h50_s, hacc]
    have hacc'_nn : 0 ≤ acc0 + as18Term MU D pos m c u (by omega) :=
      add_nonneg hacc_nn (as18Term_nonneg (by omega) (hD_bounds (pos + u) (by omega)).1)
    have hacc'_le : acc0 + as18Term MU D pos m c u (by omega) ≤ ((u + 1 : Nat) : Int) * (2 : Int) ^ 808 := by
      have hu1 : ((u + 1 : Nat) : Int) * (2 : Int) ^ 808 = (u : Int) * (2 : Int) ^ 808 + (2 : Int) ^ 808 :=
        (fun P : Int => by push_cast; ring) ((2 : Int) ^ 808)
      rw [hu1]; exact add_le_add hacc_le hterm_le
    have hacc58 : getS s58 al.normAccAddr FP_L_W = acc0 + as18Term MU D pos m c u (by omega) := by
      have hval : getS s57 al.normAccAddr 14 + getS s57 (al.tmp2Addr + 48) 14 =
          acc0 + as18Term MU D pos m c u (by omega) := by
        have h1 : getS s57 al.normAccAddr 14 = acc0 := hacc_57
        rw [h1, getS_of_mem_eq hm57_50, hterm50]
      have hhi : acc0 + as18Term MU D pos m c u (by omega) < (2 : Int) ^ (64 * 14 - 1) := by
        have hu64 : ((u + 1 : Nat) : Int) ≤ 64 := by unfold AS18_BETA at hm; omega
        have h1 : ((u + 1 : Nat) : Int) * (2 : Int) ^ 808 ≤ 64 * (2 : Int) ^ 808 :=
          mul_le_mul_of_nonneg_right hu64 (two_pow_pos_int 808).le
        have h2 : (64 : Int) * (2 : Int) ^ 808 < (2 : Int) ^ (64 * 14 - 1) := by
          have : (64 : Int) * (2 : Int) ^ 808 = (2 : Int) ^ 814 := by
            have h6 : (64 : Int) = (2 : Int) ^ 6 := by decide
            rw [h6, ← pow_add]
          rw [this]; exact two_pow_lt_int (by decide)
        exact lt_of_le_of_lt (hacc'_le.trans h1) h2
      have hlo58 : -(2 ^ (64 * 14 - 1) : Int) ≤ getS s57 al.normAccAddr 14 + getS s57 (al.tmp2Addr + 48) 14 := by
        rw [hval]; exact (neg_nonpos.mpr (two_pow_pos_int (64 * 14 - 1)).le).trans hacc'_nn
      have hhi58 : getS s57 al.normAccAddr 14 + getS s57 (al.tmp2Addr + 48) 14 < (2 ^ (64 * 14 - 1) : Int) := by
        rw [hval]; exact hhi
      have hres := getS_add_of_nat_mod (M := 14) (by decide) hadd58 hlo58 hhi58
      show getS s58 al.normAccAddr 14 = _; rw [hres, hval]
    -- 2428..2432: as18_get_base; u += 1; jal x0, 2293
    obtain ⟨s59, r59, hpc59, hm59, hx28_59, hr59⟩ := call_as18_get_base al hk1 (idx := 2428) (by omega) hpc58 dec_2428
      (pc_jal_bwd (idx := 2428) (off := 2095140) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs58
    have hregs59 := fpRegs_of_as18_get_base hr59 hregs58
    obtain ⟨s60, r60, hpc60, hm60, hx5_60, hr60⟩ := step_ld_ex (regions := regions) (s := s59)
      (idx := 2429) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc59 dec_2429
      (by rw [hx28_59, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hu_58 : rdW s58 (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u := by
      rw [hmem58.rdW_eq (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.normAccAddr OFF_AS18_NORM_ACC OFF_AS18_U; omega),
          rdW_of_mem_eq hm57_50,
          hmem50 _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h1 | h2 | h3)
                · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 OFF_AS18_U at h1; omega
                · unfold MulsHdr InRange OFF_AS18_U at h2; rcases h2 with h2 | h2 | h2 | h2 <;> omega
                · unfold InRange OFF_AS18_U at h3; unfold FP_L_W at htb_lt_as18; omega),
          rdW_of_mem_eq hm49_36,
          hu_36]
    obtain ⟨s61, r61, hpc61, hm61, hx5_61, hr61⟩ := step_addi_nat_ex (regions := regions) (s := s60)
      (idx := 2430) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (by omega) hpc60 dec_2430
      (by rw [hx5_60, rdW_of_mem_eq hm59]; exact hu_58) (by decide) (by decide) (by decide)
    obtain ⟨s62, r62, hpc62, hwr62, hfr62, hr62⟩ := step_sd_ex (regions := regions) (s := s61)
      (idx := 2431) (addr := al.as18Base + 96) (by omega) hpc61 dec_2431
      (by rw [(hr61 .x28 (by decide)).trans ((hr60 .x28 (by decide)).trans hx28_59),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
      hw_u.1 hw_u.2.1 hw_u.2.2
    obtain ⟨s63, r63, hpc63, hm63, hr63⟩ := step_j_ex (regions := regions) (s := s62)
      (idx := 2432) (target := 2293) (off := (2096596 : BitVec 21)) (by omega) hpc62 dec_2432
      (pc_jal_bwd (idx := 2432) (off := 2096596) (target := 2293) (by decide) (by decide) (by omega) (by omega))
    have hmem63_36 : MemExcept s36 s63 (PnUMod al) :=
      ((MemExcept.of_mem_eq hm49_36 _).trans (hmem50.mono fun a ha => by
        rcases ha with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))))) |>.trans
      (((MemExcept.of_mem_eq hm57_50 _).trans ((memExcept_of_memOnlyIn hmem58).mono fun a ha => Or.inr (Or.inr (Or.inl ha)))).trans
      ((MemExcept.of_mem_eq (hm61.trans (hm60.trans hm59)) _).trans
        (((memExcept_of_sd fun a ha hne => hfr62 a ha hne).mono fun a ha => by rw [ha]; exact Or.inl rfl).trans
          (MemExcept.of_mem_eq hm63 _))))
    have hmem63_s : MemExcept s s63 (PnUMod al) := hmem36_s.trans hmem63_36
    have hmem63_pn : MemExcept s s63 (ProjNormMod al) := hmem63_s.mono fun _ h => pnUMod_subset_projNormMod al h
    have hregs63 : FPRegs al.bl.lay s63 :=
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr63 r).trans ((hr62 r).trans ((hr61 r hnr).trans (hr60 r hnr)))) hregs59
    -- Recurse on rem'
    obtain ⟨sf, rf, hpcf, hregsf, hx28f, hmemf, haccf⟩ := ih (u + 1) s63 (acc0 + as18Term MU D pos m c u (by omega))
      (by omega) hacc'_nn hacc'_le hpc63 hregs63
      (by rw [hmem63_pn _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega))]; exact hpos)
      (by rw [hmem63_pn _ (by unfold AS18Layout.as18Base OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega))]; exact hm_w)
      (by unfold OFF_AS18_U; rw [rdW_of_mem_eq hm63, hwr62, hx5_61])
      (fun w => by
        rw [hmem63_pn _ (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
          (hdisj.2.2 _ (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; omega) (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC OFF_AS18_NORM_ACC AS18_BETA at *; omega))]
        exact hdiff w)
      (fun a b ha hb => by
        rw [getS_of_rdW_eq fun i hi =>
          hmem63_pn _ (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := a) (b := b) ha hb; have := lay_sbEnd_lt_pow64 al; omega)
            (hdisj.1 _ (by have := lay_bBase_le_muAddr al.bl.lay a b; omega)
              (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := a) (b := b) ha hb; unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
        exact hMU a b ha hb)
      (fun j hj => by
        rw [getS_of_rdW_eq fun i hi =>
          hmem63_pn _ (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := j) hj; have := lay_sbEnd_lt_pow64 al; omega)
            (hdisj.1 _ (by have := lay_bBase_le_rAddr al.bl.lay j; omega)
              (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := j) hj; unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
        exact hD j hj)
      (by rw [getS_of_mem_eq hm63, getS_of_rdW_eq fun i hi =>
            hfr62 _ (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
              (by unfold AS18Layout.normAccAddr OFF_AS18_NORM_ACC; omega),
            getS_of_mem_eq (hm61.trans (hm60.trans hm59)), hacc58])
    have hsum_split : (∑ w : Fin m, if u ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0) =
        as18Term MU D pos m c u (by omega) +
        ∑ w : Fin m, if u + 1 ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0 := by
      have h1 : ∀ w : Fin m, (if u ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0) =
          (if w = ⟨u, by omega⟩ then as18Term MU D pos m c w.val w.isLt else 0) +
          (if u + 1 ≤ w.val then as18Term MU D pos m c w.val w.isLt else 0) := fun w => by
        by_cases heq : w = ⟨u, by omega⟩
        · subst heq; simp
        · have hne : w.val ≠ u := fun h => heq (Fin.ext h)
          by_cases hle : u ≤ w.val
          · have hge : u + 1 ≤ w.val := by omega
            simp [heq, hle, hge]
          · have hng : ¬ (u + 1 ≤ w.val) := by omega
            simp [heq, hle, hng]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hrun_a := ((((((((((((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      r8).thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo r18).thenDo
      (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo r22
    have hrun_b := ((((((((((((((((((((hrun_a.thenDo r23).thenDo r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo
      (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo r30).thenDo r31).thenDo r32).thenDo r33).thenDo
      (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo r36).thenDo r37).thenDo
      (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo
      (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)
    have hrun_step := ((((((((((((((((((((hrun_b.thenDo r44).thenDo r45).thenDo (GuardedRunsLe.of_exact r46)).thenDo
      (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49)).thenDo
      r50).thenDo r51).thenDo (GuardedRunsLe.of_exact r52)).thenDo (GuardedRunsLe.of_exact r53)).thenDo
      (GuardedRunsLe.of_exact r54)).thenDo r55).thenDo (GuardedRunsLe.of_exact r56)).thenDo
      (GuardedRunsLe.of_exact r57)).thenDo r58).thenDo r59).thenDo (GuardedRunsLe.of_exact r60)).thenDo
      (GuardedRunsLe.of_exact r61)).thenDo (GuardedRunsLe.of_exact r62)).thenDo (GuardedRunsLe.of_exact r63)).thenDo rf
    clear hctr_u_abs hterm_le hacc_le hacc'_le hadd58 hmul30 hmul50 hctr0_abs
    have hrem_le : rem' ≤ 44 := by unfold AS18_BETA at hm; omega
    refine ⟨sf, hrun_step.mono (by omega) (by omega), hpcf, hregsf, hx28f, hmem63_s.trans hmemf, ?_⟩
    rw [haccf, hsum_split]; ring

/-- Full certified `as18_proj_norm` (`2285..2434`): computes `as18ProjNorm MU D pos m c` into
`al.normAccAddr` (14 words, Q384), preserving `FPRegs` and all memory outside `ProjNormMod al`. -/
theorem run_as18_proj_norm {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {MU : Nat → Nat → Int} {D : Nat → Int} {pos m ret : Nat} {c : Fin m → Int} {s : State}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| < (2 : Int) ^ 420)
    (hD_bounds : ∀ j < k, 0 ≤ D j ∧ D j < (2 : Int) ^ 600)
    (hc_abs : ∀ v : Fin m, |c v| ≤ 2 ^ 60)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_proj_norm))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s)
    (hpos : rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos)
    (hm_w : rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m)
    (hdiff : ∀ w : Fin m, rdW s (al.diffVecAddr w.val) = BitVec.ofInt 64 (c w))
    (hMU : ∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b)
    (hD : ∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) :
    ∃ sf : State, GuardedRunsLe regions s sf (150 + m * 50000) (160 + m * 55000) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (ProjNormMod al) ∧
      getS sf al.normAccAddr FP_L_W = as18ProjNorm MU D pos m c := by
  have hlt_as18 := al.has18_lt
  have hw_ra := al.hdr_word_ok (w := 1) (by unfold AS18_HDR_WORDS; omega)
  have hw_u  := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_acc := al.normAcc_ok
  have hdisj := projNormMod_disjoint_range al
  -- 2285..2292: save ra; bi_zero(normAcc, 14); u = 0
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2285) (by omega) hpc dec_2285
    (pc_jal_bwd (idx := 2285) (off := 2095712) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2286) (addr := al.as18Base + 8) (by omega) hpc1 dec_2286
    (by rw [hx28_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide)])
    hw_ra.1 hw_ra.2.1 hw_ra.2.2
  have hra_2 : rdW s2 (al.as18Base + 8) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
    (idx := 2287) (rd := .x10) (rd_nat := 1952) (by omega) hpc2 dec_2287 (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_add_nat_ex (regions := regions) (s := s3)
    (idx := 2288) (rd := .x10) (rs1 := .x28) (rs2 := .x10) (a := al.as18Base) (b := 1952)
    (by omega) hpc3 dec_2288 ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1)) hx10_3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_li_nat_ex (regions := regions) (s := s4)
    (idx := 2289) (rd := .x11) (rd_nat := 14) (by omega) hpc4 dec_2289 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 2290) (rd := .x1) (target := lbl_bi_zero) (off := (2088356 : BitVec 21))
    (by omega) hpc5 dec_2290
    (pc_jal_bwd (idx := 2290) (off := 2088356) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm6_2 : s6.mem = s2.mem := hm6.trans (hm5.trans (hm4.trans hm3))
  have hregs6 : FPRegs al.bl.lay s6 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr6 r hnr.1).trans ((hr5 r hnr.2.2).trans ((hr4 r hnr.2.1).trans ((hr3 r hnr.2.1).trans (hr2 r))))) hregs1
  obtain ⟨s7, r7, hpc7, hr7, hmem7, hzero7⟩ := run_bi_zero
    (regions := regions) (s := s6) (dst := al.normAccAddr) (L := 14) (ret := 2291)
    hbuf_acc (by decide) (by omega) hpc6 hx1_6
    (by rw [(hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4)]; congr 1)
    ((hr6 .x11 (by decide)).trans hx11_5)
  have hregs7 : FPRegs al.bl.lay s7 := FPRegs.of_sregs (fun r hr => hr7 r (isNotLeafTemp_of_isSReg hr)) hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := call_as18_get_base al hk1 (idx := 2291) (by omega) hpc7 dec_2291
    (pc_jal_bwd (idx := 2291) (off := 2095688) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs7
  have hregs8 := fpRegs_of_as18_get_base hr8 hregs7
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 2292) (addr := al.as18Base + 96) (by omega) hpc8 dec_2292
    (by rw [hx28_8, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (off := 96) (by decide)])
    hw_u.1 hw_u.2.1 hw_u.2.2
  have hmem9_s : MemExcept s s9 (ProjNormMod al) :=
    ((MemExcept.of_mem_eq hm1 _).trans
      ((memExcept_of_sd fun a ha hne => hfr2 a ha hne).mono fun a ha => by rw [ha]; exact Or.inl rfl)).trans
    (((MemExcept.of_mem_eq hm6_2 _).trans ((memExcept_of_memOnlyIn hmem7).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inl ha))))).trans
      ((MemExcept.of_mem_eq hm8 _).trans
        ((memExcept_of_sd fun a ha hne => hfr9 a ha hne).mono fun a ha => by rw [ha]; exact Or.inr (Or.inl rfl))))
  have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
  have hacc9 : getS s9 al.normAccAddr FP_L_W = 0 := by
    have hU : getU s9 al.normAccAddr FP_L_W = 0 := by
      rw [getU_of_rdW_eq fun i hi => hfr9 _ (by unfold AS18Layout.normAccAddr AS18Layout.as18Base OFF_AS18_NORM_ACC AS18_EXTRA_WORDS AS18_HDR_WORDS FP_L_W at *; omega)
            (by unfold AS18Layout.normAccAddr OFF_AS18_NORM_ACC; omega),
          getU_of_mem_eq hm8]
      exact hzero7
    exact getS_eq_zero_of_getU_eq_zero hU
  -- Call pn_u_loop (2293..2432) -> 2433!
  obtain ⟨s10, r10, hpc10, hregs10, hx28_10, hmem10, hacc10⟩ := pn_u_loop al hk1 hstop hm hMU_abs hD_bounds hc_abs
    m 0 s9 0 (by omega) le_rfl (by simp) hpc9 hregs9
    (by rw [hmem9_s _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_POS; omega) (by unfold OFF_AS18_POS; omega))]; exact hpos)
    (by rw [hmem9_s _ (by unfold AS18Layout.as18Base OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (hdisj.2.1 _ (by unfold OFF_AS18_M; omega) (by unfold OFF_AS18_M; omega))]; exact hm_w)
    (by unfold OFF_AS18_U; rw [hwr9, getReg_x0])
    (fun w => by
      rw [hmem9_s _ (by unfold AS18Layout.diffVecAddr AS18Layout.as18Base OFF_AS18_DIFF_VEC AS18_EXTRA_WORDS AS18_HDR_WORDS AS18_BETA at *; omega)
        (hdisj.2.2 _ (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC; omega) (by unfold AS18Layout.diffVecAddr OFF_AS18_DIFF_VEC OFF_AS18_NORM_ACC AS18_BETA at *; omega))]
      exact hdiff w)
    (fun a b ha hb => by
      rw [getS_of_rdW_eq fun i hi =>
        hmem9_s _ (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := a) (b := b) ha hb; have := lay_sbEnd_lt_pow64 al; omega)
          (hdisj.1 _ (by have := lay_bBase_le_muAddr al.bl.lay a b; omega)
            (by have := lay_muAddr_end_le_sbEnd al.bl.lay (a := a) (b := b) ha hb; unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
      exact hMU a b ha hb)
    (fun j hj => by
      rw [getS_of_rdW_eq fun i hi =>
        hmem9_s _ (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := j) hj; have := lay_sbEnd_lt_pow64 al; omega)
          (hdisj.1 _ (by have := lay_bBase_le_rAddr al.bl.lay j; omega)
            (by have := lay_rAddr_end_le_sbEnd al.bl.lay (j := j) hj; unfold BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega))]
      exact hD j hj)
    hacc9
  -- 2433..2434: load ra; ret
  obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 2433) (rd := .x1) (addr := al.as18Base + 8) (by omega) hpc10 dec_2433
    (by rw [hx28_10, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide)])
    hw_ra.toRead.1 hw_ra.toRead.2.1 hw_ra.toRead.2.2 (by decide)
  have hx1_11' : s11.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hx1_11, hmem10 _ (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
      (by rintro (h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7)
          · unfold OFF_AS18_U at h0; omega
          · unfold OFF_AS18_V at h1; omega
          · unfold InRange AS18Layout.normAccAddr OFF_AS18_NORM_ACC at h2; omega
          · unfold InRange AS18Layout.centerAddr OFF_AS18_CENTER at h3; omega
          · unfold InRange AS18Layout.tmp1Addr OFF_AS18_TMP1 at h4; omega
          · unfold InRange AS18Layout.tmp2Addr OFF_AS18_TMP2 at h5; omega
          · unfold MulsHdr InRange at h6; have : al.bl.lay.sb + 256 ≤ al.as18Base := by
              have h1 : al.bl.lay.sb + 256 ≤ al.bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
              have h2 : al.bl.lay.bBase ≤ al.bl.lay.sbEnd := by
                unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega
              unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega
            rcases h6 with h6 | h6 | h6 | h6 <;> omega
          · unfold InRange at h7; have : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.as18Base := by
              have h1 : al.bl.lay.tb + 11 * (8 * FP_L_W) ≤ al.bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb FP_L_W; omega
              have h2 : al.bl.lay.bBase ≤ al.bl.lay.sbEnd := by
                unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega
              unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega
            omega),
        hfr9 _ (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by omega),
        rdW_of_mem_eq hm8,
        hmem7.rdW_eq (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by unfold AS18Layout.normAccAddr OFF_AS18_NORM_ACC; omega),
        rdW_of_mem_eq hm6_2]
    exact hra_2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s11)
    (idx := 2434) (target := ret) (by omega) hpc11 dec_2434 hx1_11' hret
  have hmemf_s : MemExcept s sf (ProjNormMod al) :=
    hmem9_s.trans ((hmem10.mono fun _ h => pnUMod_subset_projNormMod al h).trans (MemExcept.of_mem_eq (hmf.trans hm11) _))
  have hrun := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    r7).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10).thenDo
    (GuardedRunsLe.of_exact r11) |>.thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf,
    FPRegs.of_sregs (fun r hr => (hrf r).trans (hr11 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs10,
    hmemf_s, ?_⟩
  rw [getS_of_mem_eq (hmf.trans hm11), hacc10, zero_add]
  unfold as18ProjNorm
  exact Finset.sum_congr rfl fun w _ => by simp

end HermiteSVP.Gen
