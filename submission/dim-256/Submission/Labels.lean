import Submission.LLLMathGen3
import Submission.BigIntMul

section _mod_Submission_FPDualMath

/-!
# Exact Inverse-Cholesky Math & Dual-Block `BlockStep` Bridge (`FPDualMath`)

Pure real/integer mathematics for Fixed-Point Dual-BKZ (100% parameter-invariant):
1. `fpDualLInv`, `fpDualMU`, `fpDualD`: exact fixed-point table matching `fp_dual_setup (2016..2356)`.
2. Growth bound `|fpDualLInv MU a i j| ≤ (8/5)^(i - j) * 2^P` under LLL size-reduction (`|MU| ≤ (3/5)*2^P`).
3. 5-line forward-substitution backward error `w_approx - w_exact = Δ * w_exact`, proving
   `(1 - η_d) * ‖y_dual(x)‖^2 ≤ fpRho_dual(x) / (gsSq(a+K-1) * 2^P) ≤ (1 + η_d) * ‖y_dual(x)‖^2`
   simultaneously for ALL `x : Nat → Int`.
4. 10-line Cauchy-Schwarz lower bound `1 ≤ ‖y_dual(bestX)‖^2 * gsSq(R', a + K - 1)` from
   `run_fp_euclid_dual`'s dual-pairing postcondition (`⟨y_dual, R'[a+r]⟩ = 0` for `r < K-1`, `= g ≠ 0` for `r = K-1`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical FourierTransform
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- 1. Fixed-Point Reversed Inverse Cholesky Table (`fpDualLInv`, `fpDualMU`, `fpDualD`)
-- =====================================================================

/-- Exact fixed-point strictly-lower inverse `L_inv[i][j]` (`j < i`) computed by `fp_dual_setup`. -/
def fpDualLInv (MU : Nat → Nat → Int) (a i j : Nat) : Int :=
  if h : j < i then
    -(MU (a + i) (a + j) +
      ∑ t ∈ (Finset.Ico (j + 1) i).attach,
        (fpDualLInv MU a i t.1 * MU (a + t.1) (a + j)) / (2 : Int) ^ FP_P)
  else 0
termination_by i - j
decreasing_by
  have ht := Finset.mem_Ico.mp t.2
  omega

theorem fpDualLInv_eq {MU : Nat → Nat → Int} {a i j : Nat} (hj : j < i) :
    fpDualLInv MU a i j =
      -(MU (a + i) (a + j) +
        ∑ t ∈ Finset.Ico (j + 1) i, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P) := by
  rw [fpDualLInv, dif_pos hj]
  rw [Finset.sum_attach (Finset.Ico (j + 1) i)
    (fun t => (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P)]

/-- Reversed lower-triangular dual matrix stored at `dual_MU[m, t]` (`t < m < DBKZ_K`). -/
def fpDualMU (MU : Nat → Nat → Int) (a m t : Nat) : Int :=
  fpDualLInv MU a (DBKZ_K - 1 - t) (DBKZ_K - 1 - m)

/-- Reversed scaled reciprocal diagonal stored at `dual_D[r]` (`r < DBKZ_K`). -/
def fpDualD (D : Nat → Int) (a r : Nat) : Int :=
  (D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P) / D (a + (DBKZ_K - 1 - r))

-- =====================================================================
-- 2. Growth Bound (`|fpDualLInv| ≤ (8/5)^(i - j) * 2^P`) & Residual Bound
-- =====================================================================

/-- Under LLL size-reduction (`|MU| ≤ (11/20) * 2^P`) and `10 * DBKZ_K ≤ 2^P`, every entry of
`fpDualLInv` satisfies `|fpDualLInv MU a i j| ≤ (8/5)^(i - j) * 2^P` (actually `< (8/5)^(i - j) * 2^P`). -/
theorem fpDualLInv_abs_le {MU : Nat → Nat → Int} {a : Nat}
    (hmu : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ FP_P)
    (hPK : (20 * DBKZ_K : ℝ) ≤ (2 : ℝ) ^ FP_P) :
    ∀ i < DBKZ_K, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (2 : ℝ) ^ FP_P := by
  intro i hi
  -- Abstract `P2I = (2 : Int) ^ FP_P` as an opaque variable so Lean never unfolds `2^384`!
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2p : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) FP_P
  have hP_cast : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2p
  rw [hP_cast] at hmu hPK ⊢
  -- Strong induction on d = i - j
  suffices h : ∀ d, 1 ≤ d → d ≤ i →
      (|(fpDualLInv MU a i (i - d) : ℝ)|) ≤ ((8 / 5 : ℝ) ^ d - 1) * (P2I : ℝ) by
    intro j hj
    have hd := h (i - j) (by omega) (by omega)
    rwa [show i - (i - j) = j by omega] at hd
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hdi
    set j := i - d
    have hj : j < i := by omega
    rw [fpDualLInv_eq hj, Int.cast_neg, abs_neg, ← hP2I_eq]
    have htri : |((MU (a + i) (a + j) +
        ∑ t ∈ Finset.Ico (j + 1) i, (fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ)| ≤
        |(MU (a + i) (a + j) : ℝ)| +
        ∑ t ∈ Finset.Ico (j + 1) i,
          |(((fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ)| := by
      push_cast
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have hdiv_le : ∀ x : Int, |(((x / P2I : Int) : ℝ))| ≤ |(x : ℝ)| / (P2I : ℝ) + 1 := fun x => by
      have hdm := Int.mul_ediv_add_emod x P2I
      have hrm0 := Int.emod_nonneg x h2p.ne'
      have hrm1 := Int.emod_lt_of_pos x h2p
      have hmul : P2I * (x / P2I) = x - x % P2I := by linarith
      have hI : P2I * |x / P2I| ≤ |x| + P2I := by
        have hEq : P2I * |x / P2I| = |x - x % P2I| :=
          calc P2I * |x / P2I| = |P2I| * |x / P2I| := by rw [abs_of_pos h2p]
            _ = |P2I * (x / P2I)| := (abs_mul _ _).symm
            _ = |x - x % P2I| := by rw [hmul]
        rw [hEq]
        have hsub := abs_sub x (x % P2I)
        have hrm_abs : |x % P2I| < P2I := by
          rw [abs_of_nonneg hrm0]; exact hrm1
        linarith
      have habs : (P2I : ℝ) * |((x / P2I : Int) : ℝ)| ≤ |(x : ℝ)| + (P2I : ℝ) := by
        have hR := (Int.cast_le (R := ℝ)).mpr hI
        simpa only [Int.cast_mul, Int.cast_abs, Int.cast_add] using hR
      rw [div_add_one hP_pos.ne', le_div_iff₀ hP_pos]; linarith
    have hsum_le : ∑ t ∈ Finset.Ico (j + 1) i,
          |(((fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ)| ≤
        ∑ t ∈ Finset.Ico (j + 1) i,
          ((11 / 20 : ℝ) * ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) + 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      have ht2 := (Finset.mem_Ico.mp ht).2
      have hstep1 := hdiv_le (fpDualLInv MU a i t * MU (a + t) (a + j))
      have hlt_d : i - t < d := by omega
      have hih := ih (i - t) hlt_d (by omega) (by omega)
      rw [show i - (i - t) = t by omega] at hih
      have hmt := hmu t (by omega) j (by omega)
      have hmul_abs : |((fpDualLInv MU a i t * MU (a + t) (a + j) : Int) : ℝ)| =
          |(fpDualLInv MU a i t : ℝ)| * |(MU (a + t) (a + j) : ℝ)| := by
        rw [Int.cast_mul, abs_mul]
      have hprod : |(fpDualLInv MU a i t : ℝ)| * |(MU (a + t) (a + j) : ℝ)| ≤
          (((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ)) * ((11 / 20 : ℝ) * (P2I : ℝ)) :=
        mul_le_mul hih hmt (abs_nonneg _) (by
          have h1 : (1 : ℝ) ≤ (8 / 5 : ℝ) ^ (i - t) := one_le_pow₀ (by norm_num)
          exact mul_nonneg (sub_nonneg.mpr h1) hP_pos.le)
      have hdiv_prod : |((fpDualLInv MU a i t * MU (a + t) (a + j) : Int) : ℝ)| / (P2I : ℝ) ≤
          (11 / 20 : ℝ) * ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := by
        rw [hmul_abs, div_le_iff₀ hP_pos]; linarith
      linarith
    -- Geometric sum: ∑_{r=1}^{d-1} (8/5)^r = (5/3) * ((8/5)^d - 8/5)
    have hgeom : ∑ t ∈ Finset.Ico (j + 1) i, (8 / 5 : ℝ) ^ (i - t) =
        (5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ d - 8 / 5) := by
      have hbij : ∑ t ∈ Finset.Ico (j + 1) i, (8 / 5 : ℝ) ^ (i - t) =
          ∑ r ∈ Finset.Ico 1 d, (8 / 5 : ℝ) ^ r := by
        refine Finset.sum_bij (fun t _ => i - t) (fun t ht => by
          have := Finset.mem_Ico.mp ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun t1 ht1 t2 ht2 h => by
            have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
          (fun r hr => ⟨i - r, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hr; omega,
            by have := Finset.mem_Ico.mp hr; omega⟩, by have := Finset.mem_Ico.mp hr; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hfull := geom_sum_eq (x := (8 / 5 : ℝ)) (by norm_num) d
      have hsplit : ∑ r ∈ Finset.range d, (8 / 5 : ℝ) ^ r =
          (8 / 5 : ℝ) ^ 0 + ∑ r ∈ Finset.Ico 1 d, (8 / 5 : ℝ) ^ r := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd1]
      rw [pow_zero] at hsplit
      have hden : (8 / 5 : ℝ) - 1 = 3 / 5 := by norm_num
      rw [hden] at hfull
      linarith
    have hsum_eval : ∑ t ∈ Finset.Ico (j + 1) i,
          ((11 / 20 : ℝ) * ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) + 1) ≤
        ((11 / 20 : ℝ) * ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ d - 8 / 5)) * (P2I : ℝ)) + (DBKZ_K : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : ((Finset.Ico (j + 1) i).card : ℝ) ≤ (DBKZ_K : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (j + 1) ≤ DBKZ_K)
      have hsub : ∑ t ∈ Finset.Ico (j + 1) i, (11 / 20 : ℝ) * ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) ≤
          ∑ t ∈ Finset.Ico (j + 1) i, (11 / 20 : ℝ) * (8 / 5 : ℝ) ^ (i - t) * (P2I : ℝ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hP_pos.le
      have hfac : ∑ t ∈ Finset.Ico (j + 1) i, (11 / 20 : ℝ) * (8 / 5 : ℝ) ^ (i - t) * (P2I : ℝ) =
          (11 / 20 : ℝ) * (∑ t ∈ Finset.Ico (j + 1) i, (8 / 5 : ℝ) ^ (i - t)) * (P2I : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac, hgeom] at hsub
      linarith
    have hmu_ij := hmu i hi j hj
    have hpow_ge : (8 / 5 : ℝ) ≤ (8 / 5 : ℝ) ^ d := by
      calc (8 / 5 : ℝ) = (8 / 5 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (8 / 5 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have hK_eps : (DBKZ_K : ℝ) ≤ (1 / 20 : ℝ) * (P2I : ℝ) := by linarith
    have hfinal_alg :
        (11 / 20 : ℝ) * (P2I : ℝ) +
        ((11 / 20 : ℝ) * ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ d - 8 / 5)) * (P2I : ℝ)) + (1 / 20 : ℝ) * (P2I : ℝ) ≤
        ((8 / 5 : ℝ) ^ d - 1) * (P2I : ℝ) := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hpow_ge]) hP_pos.le
    linarith

/-- Residual identity for `fpDualLInv`: writing `l̂ i j = fpDualLInv / 2^P` and `μ̂ i j = MU / 2^P`,
`|l̂ i j + μ̂ i j + ∑_{t=j+1}^{i-1} l̂ i t * μ̂ t j| ≤ K / 2^P`. -/
theorem fpDualLInv_residual {MU : Nat → Nat → Int} {a i j : Nat} (hi : i < DBKZ_K) (hj : j < i) :
    |(fpDualLInv MU a i j : ℝ) / (2 : ℝ) ^ FP_P + (MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ FP_P +
      ∑ t ∈ Finset.Ico (j + 1) i,
        ((fpDualLInv MU a i t : ℝ) / (2 : ℝ) ^ FP_P) * ((MU (a + t) (a + j) : ℝ) / (2 : ℝ) ^ FP_P)| ≤
      (DBKZ_K : ℝ) / (2 : ℝ) ^ FP_P := by
  rw [fpDualLInv_eq hj]
  obtain ⟨P2I, hP2I_eq⟩ : ∃ x : Int, x = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2p : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) FP_P
  have hP_cast : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2p
  rw [← hP2I_eq, hP_cast]
  have hsum_err : ∀ t : Nat,
      |((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + j) : ℝ) / (P2I : ℝ)) -
        (((fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ) / (P2I : ℝ)| ≤
      1 / (P2I : ℝ) := fun t => by
    set x := fpDualLInv MU a i t * MU (a + t) (a + j)
    have hdm := Int.mul_ediv_add_emod x P2I
    have hrm0 := Int.emod_nonneg x h2p.ne'
    have hrm1 := Int.emod_lt_of_pos x h2p
    have hdiff : ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + j) : ℝ) / (P2I : ℝ)) -
        (((x / P2I : Int) : ℝ) / (P2I : ℝ)) =
        ((x % P2I : Int) : ℝ) / ((P2I : ℝ) * (P2I : ℝ)) := by
      have hR : (x : ℝ) = (P2I : ℝ) * ((x / P2I : Int) : ℝ) + ((x % P2I : Int) : ℝ) := by
        exact_mod_cast hdm.symm
      have hxR : (x : ℝ) = (fpDualLInv MU a i t : ℝ) * (MU (a + t) (a + j) : ℝ) := by simp [x]
      field_simp [hP_pos.ne']; linarith
    rw [hdiff, abs_div, abs_of_pos (mul_pos hP_pos hP_pos)]
    have hrm_R : |((x % P2I : Int) : ℝ)| ≤ (P2I : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hrm0)]; exact_mod_cast hrm1.le
    rw [div_le_div_iff₀ (mul_pos hP_pos hP_pos) hP_pos]
    have hmul_le := mul_le_mul_of_nonneg_right hrm_R hP_pos.le
    linarith
  have hcancel :
      ((-(MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) i,
          (fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I) : Int) : ℝ) / (P2I : ℝ) +
        (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (j + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + j) : ℝ) / (P2I : ℝ)) =
      ∑ t ∈ Finset.Ico (j + 1) i,
        (((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + j) : ℝ) / (P2I : ℝ)) -
          (((fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ) / (P2I : ℝ)) := by
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hcancel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.Ico (j + 1) i,
        |((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + j) : ℝ) / (P2I : ℝ)) -
          (((fpDualLInv MU a i t * MU (a + t) (a + j)) / P2I : Int) : ℝ) / (P2I : ℝ)|
      ≤ ∑ _t ∈ Finset.Ico (j + 1) i, (1 / (P2I : ℝ)) := Finset.sum_le_sum fun t _ => hsum_err t
    _ = ((Finset.Ico (j + 1) i).card : ℝ) / (P2I : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (DBKZ_K : ℝ) / (P2I : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP_pos.le
        rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (j + 1) ≤ DBKZ_K)

-- =====================================================================
-- 3. Forward Substitution `fwdSub` & 5-Line Dual Perturbation Identity
-- =====================================================================

/-- Exact forward substitution solving `L * w = u` for unit lower-triangular `L`. -/
noncomputable def fwdSub (L : Nat → Nat → ℝ) (u : Nat → ℝ) (s : Nat) : ℝ :=
  u s - ∑ j ∈ (Finset.range s).attach, L s j.1 * fwdSub L u j.1
termination_by s
decreasing_by exact Finset.mem_range.mp j.2

theorem fwdSub_spec (L : Nat → Nat → ℝ) (u : Nat → ℝ) (s : Nat) :
    fwdSub L u s + ∑ j ∈ Finset.range s, L s j * fwdSub L u j = u s := by
  rw [fwdSub, Finset.sum_attach (Finset.range s) (fun j => L s j * fwdSub L u j)]
  ring

/-- **5-Line Perturbation Identity:** For ANY strictly lower-triangular `L_hat`, `L` and ANY `u`:
`(u_i + ∑_{j < i} L_hat i j * u_j) - fwdSub L u i =
   ∑_{l < i} (L_hat i l + L i l + ∑_{t ∈ Ico (l+1) i} L_hat i t * L t l) * fwdSub L u l`. -/
theorem dual_perturbation_identity (L_hat L : Nat → Nat → ℝ) (u : Nat → ℝ) (i : Nat) :
    (u i + ∑ j ∈ Finset.range i, L_hat i j * u j) - fwdSub L u i =
      ∑ l ∈ Finset.range i,
        (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u l := by
  set w := fwdSub L u
  have hu_eq : ∀ s, u s = w s + ∑ l ∈ Finset.range s, L s l * w l := fun s => (fwdSub_spec L u s).symm
  have h1 : u i - w i = ∑ l ∈ Finset.range i, L i l * w l := by rw [hu_eq i]; ring
  have h2 : ∑ j ∈ Finset.range i, L_hat i j * u j =
      ∑ j ∈ Finset.range i, L_hat i j * w j +
      ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range j, L_hat i j * L j l * w l := by
    have hterm : ∀ j, L_hat i j * u j = L_hat i j * w j + ∑ l ∈ Finset.range j, L_hat i j * L j l * w l := fun j => by
      rw [hu_eq j, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range j, L_hat i j * L j l * w l =
      ∑ l ∈ Finset.range i, (∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * w l := by
    have hpad1 : ∀ j ∈ Finset.range i,
        ∑ l ∈ Finset.range j, L_hat i j * L j l * w l =
        ∑ l ∈ Finset.range i, if l < j then L_hat i j * L j l * w l else 0 := fun j hj => by
      have hji := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext l; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hpad1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli := Finset.mem_range.mp hl
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [show (u i + ∑ j ∈ Finset.range i, L_hat i j * u j) - w i =
        (u i - w i) + ∑ j ∈ Finset.range i, L_hat i j * u j by ring,
      h1, h2, hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

-- =====================================================================
-- 4. Bridge `GramCore.vol` / `gsSq` <-> `LLLMathGen2.bD` / `gsSqQ` + Dual Cauchy-Schwarz
-- =====================================================================

/-- Exact equality between `GramCore.intVol (rowToCol R) m` and `LLLMathGen.bD (gramMat R) m`. -/
theorem intVol_rowToCol_eq_bD {k m : Nat} (R : Fin k → Fin k → ℤ) (hm : m ≤ k) :
    intVol (rowToCol R) m = bD (gramMat R) m := by
  unfold intVol bD gramMat lead colGram rowToCol
  rw [dif_pos hm, dif_pos hm]
  refine congrArg (Matrix.det (n := Fin m) (R := ℤ)) ?_
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- Exact equality between `GramCore.vol (rowToCol R) m` and `(LLLMathGen.bD (gramMat R) m : ℝ)`. -/
theorem vol_rowToCol_eq_bD {k m : Nat} (R : Fin k → Fin k → ℤ) (hm : m ≤ k) :
    vol (rowToCol R) m = (bD (gramMat R) m : ℝ) := by
  unfold vol; rw [intVol_rowToCol_eq_bD R hm]

/-- Exact equality between `GramCore.gsSq (rowToCol R) j` and `(LLLMathGen2.gsSqQ R j hj : ℝ)`. -/
theorem gsSq_rowToCol_eq_gsSqQ {k j : Nat} (R : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of R).det ≠ 0) (hj : j < k) :
    gsSq (rowToCol R) j = (gsSqQ R j hj : ℝ) := by
  unfold gsSq
  rw [vol_rowToCol_eq_bD R (by omega), vol_rowToCol_eq_bD R (by omega),
      gsSqQ_eq_bD_div R hdet hj]
  push_cast; rfl

/-- **10-Line Dual-Pairing Cauchy-Schwarz Bound:**
If `R' : Fin k → Fin k → ℤ` has `det R' ≠ 0`, and `y : Fin k → ℝ` satisfies:
- `⟨y, R'[j]⟩ = 0` for all `j < a + K - 1`, and
- `⟨y, R'[a + K - 1]⟩ = g` with `g : ℤ, g ≠ 0`,
then `1 ≤ (∑ c : Fin k, y c ^ 2) * gsSq (rowToCol R') (a + K - 1)`! -/
theorem one_le_dualNormSq_mul_gsSq_last {k a K : Nat} {R' : Fin k → Fin k → ℤ}
    {y : Fin k → ℝ} {g : Int}
    (haK : a + K ≤ k) (hK : 1 ≤ K) (hR' : (Matrix.of R').det ≠ 0) (hgnz : g ≠ 0)
    (horth : ∀ j : Fin k, j.val < a + K - 1 → ∑ c : Fin k, y c * (R' j c : ℝ) = 0)
    (hlast : ∑ c : Fin k, y c * (R' ⟨a + K - 1, by omega⟩ c : ℝ) = (g : ℝ)) :
    1 ≤ (∑ c : Fin k, y c ^ 2) * gsSq (rowToCol R') (a + K - 1) := by
  have hidx_lt : a + K - 1 < k := by omega
  obtain ⟨_, _, cvec, hc1, hc0, hbs_eq⟩ := bStar_props R' hR' (a + K - 1) hidx_lt
  set bs : Fin k → ℝ := fun r => (bStar R' (a + K - 1) hidx_lt r : ℝ)
  have hdot_bs : ∑ r : Fin k, y r * bs r = (g : ℝ) := by
    have hbsR : ∀ r : Fin k, bs r = ∑ i : Fin k, (cvec i : ℝ) * (R' i r : ℝ) := fun r => by
      dsimp only [bs]; rw [hbs_eq r]; push_cast; rfl
    simp_rw [hbsR, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ⟨a + K - 1, hidx_lt⟩]
    · simp only [hc1, Rat.cast_one, one_mul]; exact hlast
    · intro i _ hne
      have hfac : ∑ r : Fin k, y r * ((cvec i : ℝ) * (R' i r : ℝ)) =
          (cvec i : ℝ) * ∑ r : Fin k, y r * (R' i r : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hfac]
      have hne_val : i.val ≠ a + K - 1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · rw [horth i hlt, mul_zero]
      · rw [hc0 i hgt, Rat.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) y bs
  have hgs_eq : ∑ r : Fin k, bs r ^ 2 = gsSq (rowToCol R') (a + K - 1) := by
    rw [gsSq_rowToCol_eq_gsSqQ R' hR' hidx_lt]
    unfold gsSqQ gsDot
    push_cast
    exact Finset.sum_congr rfl fun r _ => by dsimp only [bs]; ring
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h1 : (1 : Int) ≤ g ^ 2 := by rcases lt_or_gt_of_ne hgnz with h | h <;> nlinarith
    exact_mod_cast h1
  rw [hdot_bs, hgs_eq] at hcs
  linarith

-- =====================================================================
-- 5. Real-Matrix Cohn-Elkies Theorem (`exists_short_realMatrix_of_cohnElkies`)
--    & Exact Dual Vector `dualVecOfU`
-- =====================================================================

/-- Invertible continuous linear automorphism `x ↦ c • (M *ᵥ x)` on `EuclideanSpace ℝ (Fin K)`
for any nonsingular real matrix `M` and `c ≠ 0`. -/
noncomputable def scaledMatrixEquiv {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K) :=
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let e := (EuclideanSpace.equiv (Fin K) ℝ).toLinearEquiv
  let L_M : (Fin K → ℝ) ≃ₗ[ℝ] (Fin K → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec])
  let A_M : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    e.trans (L_M.trans e.symm)
  let S_c : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin K)) c hc
  (A_M.trans S_c).toContinuousLinearEquiv

private theorem det_scaledMatrixEquiv {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (scaledMatrixEquiv hM hc).toLinearEquiv.toLinearMap.det = c ^ K * M.det := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let e := (EuclideanSpace.equiv (Fin K) ℝ).toLinearEquiv
  let L_M : (Fin K → ℝ) ≃ₗ[ℝ] (Fin K → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec])
  let A_M : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    e.trans (L_M.trans e.symm)
  have hdetAM : A_M.toLinearMap.det = M.det := by
    have hconj : A_M.toLinearMap =
        e.symm.toLinearMap.comp (L_M.toLinearMap.comp e.symm.symm.toLinearMap) := rfl
    rw [hconj, LinearMap.det_conj L_M.toLinearMap e.symm]
    have hLM : L_M.toLinearMap = Matrix.toLin' M := rfl
    rw [hLM, LinearMap.det_toLin']
  let S_c : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin K)) c hc
  have hdetSc : S_c.toLinearMap.det = c ^ K := by
    have hsm : S_c.toLinearMap = c • LinearMap.id := by ext v; rfl
    rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hcomp : (scaledMatrixEquiv hM hc).toLinearEquiv.toLinearMap =
      S_c.toLinearMap.comp A_M.toLinearMap := rfl
  rw [hcomp, LinearMap.det_comp, hdetSc, hdetAM]

private theorem norm_sq_scaledMatrixEquiv {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (z : Fin K → ℤ) :
    ‖scaledMatrixEquiv hM hc (CohnElkies.intVec z)‖ ^ 2 =
      c ^ 2 * ∑ s : Fin K, (∑ r : Fin K, M s r * (z r : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have happ : scaledMatrixEquiv hM hc (CohnElkies.intVec z) s =
      c * ∑ r : Fin K, M s r * (z r : ℝ) := by
    simp [scaledMatrixEquiv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, CohnElkies.intVec]
  rw [happ, Real.norm_eq_abs, sq_abs, mul_pow]

/-- **Universal Real-Matrix Cohn-Elkies Existence Theorem:**
For ANY nonsingular real matrix `M : Matrix (Fin K) (Fin K) ℝ` (`0 < K`), any Cohn-Elkies witness
`w : CohnElkiesWitness K`, and any `H > w.hermiteFactor`, there exists a nonzero integer vector
`z : Fin K → ℤ` with `‖M * z‖^2 < H^2 * |det M|^(2 / K)`! -/
theorem exists_short_realMatrix_of_cohnElkies {K : ℕ} (hK : 0 < K)
    (w : CohnElkies.CohnElkiesWitness K) {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.det ≠ 0)
    {H : ℝ} (hH : w.hermiteFactor < H) :
    ∃ z : Fin K → ℤ, z ≠ 0 ∧
      ∑ s : Fin K, (∑ r : Fin K, M s r * (z r : ℝ)) ^ 2 < H ^ 2 * |M.det| ^ ((2 : ℝ) / (K : ℝ)) := by
  by_contra hnone
  push_neg at hnone
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hH_pos : 0 < H := lt_trans w.hermiteFactor_pos hH
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hM
  set ρ : ℝ := H * |M.det| ^ ((K : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := mul_pos hH_pos (Real.rpow_pos_of_pos hdet_pos _)
  set c : ℝ := w.radius / ρ
  have hc_pos : 0 < c := div_pos w.radius_pos hρ_pos
  have hmin : ∀ z : Fin K → ℤ, z ≠ 0 → w.radius ≤ ‖scaledMatrixEquiv hM hc_pos.ne' (CohnElkies.intVec z)‖ := by
    intro z hz
    have hsq := hnone z hz
    have hρ2 : ρ ^ 2 = H ^ 2 * |M.det| ^ ((2 : ℝ) / (K : ℝ)) := by
      dsimp only [ρ]
      rw [mul_pow, ← Real.rpow_natCast (|M.det| ^ ((K : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
      congr 2; push_cast; ring
    have hnorm_sq : w.radius ^ 2 ≤ ‖scaledMatrixEquiv hM hc_pos.ne' (CohnElkies.intVec z)‖ ^ 2 := by
      rw [norm_sq_scaledMatrixEquiv hM hc_pos.ne' z]
      have h1 : c ^ 2 * ρ ^ 2 = w.radius ^ 2 := by dsimp only [c]; field_simp [hρ_pos.ne']
      nlinarith [sq_nonneg c]
    nlinarith [norm_nonneg (scaledMatrixEquiv hM hc_pos.ne' (CohnElkies.intVec z)), w.radius_pos]
  have hineq := w.det_inv_mul_fourier_zero_le (scaledMatrixEquiv hM hc_pos.ne') hmin
  rw [det_scaledMatrixEquiv hM hc_pos.ne', abs_mul, abs_pow, abs_of_pos hc_pos] at hineq
  have hρK : ρ ^ K = H ^ K * |M.det| := by
    dsimp only [ρ]
    rw [mul_pow, ← Real.rpow_natCast (|M.det| ^ ((K : ℝ)⁻¹)) K, ← Real.rpow_mul hdet_pos.le,
        inv_mul_cancel₀ hK_pos.ne', Real.rpow_one]
  have hcK : c ^ K * |M.det| = w.radius ^ K / H ^ K := by
    dsimp only [c]; rw [div_pow, hρK]; field_simp [hH_pos.ne', hdet_pos.ne']
  rw [hcK, inv_div] at hineq
  have hHK_le : H ^ K ≤ w.hermiteFactor ^ K := by
    have hF_pos := w.fourier_zero_re_pos
    have hfn_pos := w.fn_zero_pos
    have hpow_w : w.hermiteFactor ^ K =
        w.radius ^ K * (w.fn 0 / (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re) := by
      unfold CohnElkies.CohnElkiesWitness.hermiteFactor
      rw [mul_pow,
          ← Real.rpow_natCast ((w.fn 0 / (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re) ^ ((K : ℝ)⁻¹)) K,
          ← Real.rpow_mul (div_pos hfn_pos hF_pos).le, inv_mul_cancel₀ hK_pos.ne', Real.rpow_one]
    rw [hpow_w]
    have h1 : H ^ K * (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re ≤
        w.radius ^ K * w.fn 0 := by
      have hdiv0 : H ^ K * (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re / w.radius ^ K ≤
          w.fn 0 := by
        simpa only [div_mul_eq_mul_div] using hineq
      have hle := (div_le_iff₀ (pow_pos w.radius_pos K)).mp hdiv0
      linarith
    have hdiv : H ^ K ≤
        (w.radius ^ K * w.fn 0) / (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re :=
      (le_div_iff₀ hF_pos).mpr h1
    have h2 : w.radius ^ K * (w.fn 0 / (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re) =
        (w.radius ^ K * w.fn 0) / (𝓕 (CohnElkies.ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin K) → ℂ) 0).re := by
      ring
    rw [h2]; exact hdiv
  have hlt_pow : w.hermiteFactor ^ K < H ^ K := pow_lt_pow_left₀ hH w.hermiteFactor_pos.le hK.ne'
  linarith

/-- Exact dual vector `y_dual(u)` in `span{b*_a, ..., b*_{a+K-1}}` satisfying:
1. `⟨y_dual(u), R[j]⟩ = 0` for all `j < a`,
2. `⟨y_dual(u), R[a + r]⟩ = u r` for all `r < K`,
3. `‖y_dual(u)‖^2 = ∑ s ∈ range K, (fwdSub L u s)^2 / gsSq (rowToCol R) (a + s)`. -/
noncomputable def dualVecOfU {k : Nat} (R : Fin k → Fin k → ℤ) (a K : Nat) (haK : a + K ≤ k)
    (u : Nat → ℝ) : Fin k → ℝ :=
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < K ∧ j < K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let w := fwdSub L u
  fun c =>
    ∑ s ∈ Finset.range K,
      if hs : s < K then
        (w s / (gsSqQ R (a + s) (by omega) : ℝ)) * (bStar R (a + s) (by omega) c : ℝ)
      else 0

theorem dualVecOfU_dot_row {k a K : Nat} {R : Fin k → Fin k → ℤ}
    (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) (u : Nat → ℝ) :
    (∀ j : Fin k, j.val < a → ∑ c : Fin k, dualVecOfU R a K haK u c * (R j c : ℝ) = 0) ∧
    (∀ r (hr : r < K), ∑ c : Fin k, dualVecOfU R a K haK u c * (R ⟨a + r, by omega⟩ c : ℝ) = u r) := by
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < K ∧ j < K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let w := fwdSub L u
  -- Helper: `∑ c, bStar R (a + s) c * R i c` in terms of `gsMuQ` and `gsSqQ`!
  have hdot_bstar : ∀ (s : Nat) (hs : s < K) (i : Nat) (hi : i < k),
      ∑ c : Fin k, (bStar R (a + s) (by omega) c : ℝ) * (R ⟨i, hi⟩ c : ℝ) =
        if i < a + s then 0
        else if i = a + s then (gsSqQ R (a + s) (by omega) : ℝ)
        else (gsMuQ R i (a + s) hi (by omega) : ℝ) * (gsSqQ R (a + s) (by omega) : ℝ) := by
    intro s hs i hi
    have hpos : 0 < gsSqQ R (a + s) (by omega) := (bStar_props R hdet (a + s) (by omega)).2.1
    have hdot_comm : ∑ c : Fin k, (bStar R (a + s) (by omega) c : ℝ) * (R ⟨i, hi⟩ c : ℝ) =
        (gsDot (fun c => (R ⟨i, hi⟩ c : ℚ)) (bStar R (a + s) (by omega)) : ℝ) := by
      unfold gsDot; push_cast; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hdot_comm]
    split_ifs with hlt heq
    · -- i < a + s: R[i] is in span{bStar 0..i}, all orthogonal to bStar (a + s)!
      have horth : gsDot (fun c => (R ⟨i, hi⟩ c : ℚ)) (bStar R (a + s) (by omega)) = 0 := by
        -- Use bStar definition: R[i] = bStar i + ∑_{l < i} gsMuQ i l * bStar l
        have hdecomp : (fun c => (R ⟨i, hi⟩ c : ℚ)) = fun c =>
            bStar R i hi c + ∑ l : Fin i, gsMuQ R i l.val hi (by omega) * bStar R l.val (by omega) c := by
          funext c; conv_lhs => rw [show (R ⟨i, hi⟩ c : ℚ) =
            bStar R i hi c + ∑ l : Fin i, (gsDot (fun r => (R ⟨i, hi⟩ r : ℚ))
              (bStar R l.val (by omega)) / gsDot (bStar R l.val (by omega))
              (bStar R l.val (by omega))) * bStar R l.val (by omega) c by rw [bStar]; ring]
          rfl
        rw [hdecomp]
        have hadd : gsDot (fun c => bStar R i hi c +
            ∑ l : Fin i, gsMuQ R i l.val hi (by omega) * bStar R l.val (by omega) c)
            (bStar R (a + s) (by omega)) =
            gsDot (bStar R i hi) (bStar R (a + s) (by omega)) +
            ∑ l : Fin i, gsMuQ R i l.val hi (by omega) *
              gsDot (bStar R l.val (by omega)) (bStar R (a + s) (by omega)) := by
          unfold gsDot
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hadd, gsDot_comm, (bStar_props R hdet (a + s) (by omega)).1 i hlt, zero_add]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [gsDot_comm, (bStar_props R hdet (a + s) (by omega)).1 l.val (by omega), mul_zero]
      rw [horth]; simp
    · -- i = a + s: dot = gsSqQ
      subst heq
      have hdecomp : (fun c => (R ⟨a + s, hi⟩ c : ℚ)) = fun c =>
          bStar R (a + s) hi c + ∑ l : Fin (a + s), gsMuQ R (a + s) l.val hi (by omega) * bStar R l.val (by omega) c := by
        funext c; conv_lhs => rw [show (R ⟨a + s, hi⟩ c : ℚ) =
          bStar R (a + s) hi c + ∑ l : Fin (a + s), (gsDot (fun r => (R ⟨a + s, hi⟩ r : ℚ))
            (bStar R l.val (by omega)) / gsDot (bStar R l.val (by omega))
            (bStar R l.val (by omega))) * bStar R l.val (by omega) c by rw [bStar]; ring]
        rfl
      have heq_sq : gsDot (fun c => (R ⟨a + s, hi⟩ c : ℚ)) (bStar R (a + s) hi) = gsSqQ R (a + s) hi := by
        rw [hdecomp]
        unfold gsSqQ gsDot
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have hzero : ∑ c : Fin k, ∑ l : Fin (a + s),
            gsMuQ R (a + s) l.val hi (by omega) * bStar R l.val (by omega) c *
              bStar R (a + s) hi c = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ => ?_
          have hfac : ∑ c : Fin k, gsMuQ R (a + s) l.val hi (by omega) *
              bStar R l.val (by omega) c * bStar R (a + s) hi c =
              gsMuQ R (a + s) l.val hi (by omega) *
                gsDot (bStar R (a + s) hi) (bStar R l.val (by omega)) := by
            unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
          rw [hfac, (bStar_props R hdet (a + s) hi).1 l.val l.isLt, mul_zero]
        rw [hzero, add_zero]
      rw [heq_sq]
    · -- i > a + s: by definition of gsMuQ
      have heq_mu : gsDot (fun c => (R ⟨i, hi⟩ c : ℚ)) (bStar R (a + s) (by omega)) =
          gsMuQ R i (a + s) hi (by omega) * gsSqQ R (a + s) (by omega) := by
        have hpos' : gsDot (bStar R (a + s) (by omega)) (bStar R (a + s) (by omega)) ≠ 0 := hpos.ne'
        unfold gsMuQ gsSqQ; exact (div_mul_cancel₀ _ hpos').symm
      rw [heq_mu]; push_cast; rfl
  constructor
  · intro j hj
    unfold dualVecOfU
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsK := Finset.mem_range.mp hs
    simp only [dif_pos hsK]
    have hfac : ∑ c : Fin k, (w s / (gsSqQ R (a + s) (by omega) : ℝ) *
        (bStar R (a + s) (by omega) c : ℝ)) * (R j c : ℝ) =
        (w s / (gsSqQ R (a + s) (by omega) : ℝ)) *
          ∑ c : Fin k, (bStar R (a + s) (by omega) c : ℝ) * (R j c : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, hdot_bstar s hsK j.val j.isLt, if_pos (by omega), mul_zero]
  · intro r hr
    unfold dualVecOfU
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ s ∈ Finset.range K,
        ∑ c : Fin k, (if hs : s < K then w s / (gsSqQ R (a + s) (by omega) : ℝ) *
            (bStar R (a + s) (by omega) c : ℝ) else 0) * (R ⟨a + r, by omega⟩ c : ℝ) =
        if s < r then L r s * w s else if s = r then w r else 0 := fun s hs => by
      have hsK := Finset.mem_range.mp hs
      simp only [dif_pos hsK]
      have hpos : (0 : ℝ) < (gsSqQ R (a + s) (by omega) : ℝ) := by
        exact_mod_cast (bStar_props R hdet (a + s) (by omega)).2.1
      have hfac : ∑ c : Fin k, (w s / (gsSqQ R (a + s) (by omega) : ℝ) *
          (bStar R (a + s) (by omega) c : ℝ)) * (R ⟨a + r, by omega⟩ c : ℝ) =
          (w s / (gsSqQ R (a + s) (by omega) : ℝ)) *
            ∑ c : Fin k, (bStar R (a + s) (by omega) c : ℝ) * (R ⟨a + r, by omega⟩ c : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_bstar s hsK (a + r) (by omega)]
      by_cases hsr : s < r
      · rw [if_neg (by omega), if_neg (by omega), if_pos hsr]
        have hrs : r < K ∧ s < K := ⟨hr, hsK⟩
        simp only [L, dif_pos hrs]; field_simp [hpos.ne']
      · by_cases hseq : s = r
        · subst hseq; rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
          field_simp [hpos.ne']
        · rw [if_pos (by omega), if_neg hsr, if_neg hseq, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ s ∈ Finset.range K, (if s < r then L r s * w s else if s = r then w r else 0) =
        w r + ∑ s ∈ Finset.range r, L r s * w s := by
      have hmem : r ∈ Finset.range K := Finset.mem_range.mpr hr
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
      have hfilt : ((Finset.range K).erase r).filter (· < r) = Finset.range r := by
        ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne := (Finset.mem_erase.mp hs).1
      by_cases hlt : s < r <;> simp [hlt, hne]
    rw [hsplit]
    exact fwdSub_spec L u r

theorem dualVecOfU_normSq {k a K : Nat} {R : Fin k → Fin k → ℤ}
    (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) (u : Nat → ℝ) :
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < K ∧ j < K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    ∑ c : Fin k, dualVecOfU R a K haK u c ^ 2 =
      ∑ s ∈ Finset.range K, fwdSub L u s ^ 2 / gsSq (rowToCol R) (a + s) := by
  intro L
  set w := fwdSub L u
  unfold dualVecOfU
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsK := Finset.mem_range.mp hs
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single s]
  · simp only [dif_pos hsK]
    have hpos : (0 : ℝ) < (gsSqQ R (a + s) (by omega) : ℝ) := by
      exact_mod_cast (bStar_props R hdet (a + s) (by omega)).2.1
    have hfac : ∑ c : Fin k,
        w s / (gsSqQ R (a + s) (by omega) : ℝ) * (bStar R (a + s) (by omega) c : ℝ) *
        (w s / (gsSqQ R (a + s) (by omega) : ℝ) * (bStar R (a + s) (by omega) c : ℝ)) =
        (w s / (gsSqQ R (a + s) (by omega) : ℝ)) ^ 2 *
          (gsSqQ R (a + s) (by omega) : ℝ) := by
      unfold gsSqQ gsDot; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    field_simp [hpos.ne']
  · intro t ht hne
    have htK := Finset.mem_range.mp ht
    simp only [dif_pos hsK, dif_pos htK]
    have hfac : ∑ c : Fin k,
        w s / (gsSqQ R (a + s) (by omega) : ℝ) * (bStar R (a + s) (by omega) c : ℝ) *
        (w t / (gsSqQ R (a + t) (by omega) : ℝ) * (bStar R (a + t) (by omega) c : ℝ)) =
        (w s / (gsSqQ R (a + s) (by omega) : ℝ)) * (w t / (gsSqQ R (a + t) (by omega) : ℝ)) *
          (gsDot (bStar R (a + s) (by omega)) (bStar R (a + t) (by omega)) : ℝ) := by
      unfold gsDot; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [(bStar_props R hdet (a + s) (by omega)).1 (a + t) (by omega), Rat.cast_zero, mul_zero]
    · rw [gsDot_comm, (bStar_props R hdet (a + t) (by omega)).1 (a + s) (by omega), Rat.cast_zero, mul_zero]
  · intro h; exact absurd hs h

end HermiteSVP.Gen

end _mod_Submission_FPDualMath

section _mod_Submission_GenFPDualSetup

/-!
# Verified Fixed-Point Reversed Inverse Cholesky Setup (`GenFPDualSetup`, PC `2016..2356`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
- Computes `dual_MU[m, t] = fpDualMU MU a m t` (`0 ≤ t < m < DBKZ_K`) into `dlay.dualMuAddr m t`,
- Computes `dual_D[r] = fpDualD D a r` (`0 ≤ r < DBKZ_K`) into `dlay.dualDAddr r`,
- Preserves `B`, `D`, `MU`, `DBKZStatic` (`DBKZPtrs`, IO header, `T_ONE`, `dual_T_ONE`),
  and embeds its memory footprint directly into `DBKZLoopMod dlay`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 1. Arithmetic Precondition & Frame Predicate (`DualSetupArithOk`, `DualSetupMod`)
-- =====================================================================

/-- Exact overflow-freedom hypotheses for `fp_dual_setup` on block `[a, a + DBKZ_K)`. -/
structure DualSetupArithOk (MU : Nat → Nat → Int) (D : Nat → Int) (a : Nat) : Prop where
  hPW_pos : 0 < FP_P_WORDS
  hPW_gap : FP_P_WORDS + 2 ≤ FP_L_W
  hP_eq : FP_P = 64 * FP_P_WORDS
  hLMU_pos : 0 < FP_L_MU
  hLMU_le_W : FP_L_MU ≤ FP_L_W
  hLmu_lt : 8 * FP_L_MU < 2048
  hPW_lt : 8 * FP_P_WORDS < 2048
  hLW_lt : FP_L_W < 2 ^ 49
  hMult_lt : 2 * DBKZ_K + 3 < 2048
  hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048
  hK_lt : DBKZ_K < 2048
  hD_pos : ∀ r < DBKZ_K, 0 < D (a + r)
  hD_last_sh : D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P < 2 ^ (64 * (2 * FP_L_W) - 1)
  hDualD_fit : ∀ r < DBKZ_K, fpDualD D a r < 2 ^ (64 * FP_L_W - 1)
  hLInv_fit_MU : ∀ i < DBKZ_K, ∀ j < i,
    |fpDualLInv MU a i j| < 2 ^ (64 * FP_L_MU - 1)
  hProd_fit : ∀ i < DBKZ_K, ∀ j < i, ∀ t, j < t → t < i →
    |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| < 2 ^ (64 * FP_L_W - 1)
  hAcc_fit : ∀ i < DBKZ_K, ∀ j < i, ∀ m, j + 1 ≤ m → m ≤ i →
    |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m,
      (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| < 2 ^ (64 * FP_L_W - 1)

/-- Memory modified by `fp_dual_setup` (strictly disjoint from `DBKZStatic`, `DB_TOURS`, `DB_IDX`, `B`, `D`, `MU`, `eb`, `dualEb`). -/
def DualSetupMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (addr : Nat) : Prop :=
  EnumScratchMod dlay.toEnumLayout addr ∨
  addr = dlay.db ∨
  InRange addr (dlay.db + 24) (dlay.db + 64) ∨
  InRange addr dlay.dualDBase (dlay.dualDBase + DBKZ_K * (8 * FP_L_W)) ∨
  InRange addr dlay.dualMuBase dlay.dualMuEnd

theorem dualSetupMod_to_dbkzLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {addr : Nat}
    (h : DualSetupMod dlay addr) : DBKZLoopMod dlay addr := by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq; have h3 := dlay.dualEb_eq; have h4 := dlay.dbkzEnd_eq
  have hord : dlay.sb + 240 < dlay.slot 20 ∧ dlay.sb + 248 < dlay.slot 20 ∧
      dlay.bBase ≤ dlay.db ∧ dlay.dualBBase ≤ dlay.dualDBase ∧
      dlay.dualDBase + DBKZ_K * (8 * FP_L_W) ≤ dlay.dualEb ∧
      dlay.dualEb ≤ dlay.dbkzEnd ∧ dlay.uBase ≤ dlay.dualMuBase ∧
      dlay.dualMuEnd ≤ dlay.dualSlot 20 := by
    simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, EnumLayout.eb, DBKZLayout.db,
      DBKZLayout.dualBBase, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBStride,
      DBKZLayout.dualRBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualMuBase, DBKZLayout.dualMuEnd,
      DBKZLayout.dualSb, DBKZLayout.dualTb, DBKZLayout.dualSlot, DBKZLayout.dualEb,
      DBKZLayout.uBase, dbkzDualMuWords] at h1 h2 h3 h4 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  unfold DualSetupMod EnumScratchMod InRange at h
  unfold DBKZLoopMod InRange
  rcases h with (h|h|h|h)|h|h|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

-- =====================================================================
-- 2. Cycle Budgets
-- =====================================================================

def cyDualSetupT : Nat :=
  133 + 2 * (7 + 9 * FP_L_W) + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 15 * FP_L_W)

def cyDualSetupJ : Nat :=
  136 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + DBKZ_K * cyDualSetupT

def cyDualSetupD : Nat :=
  112 + (3 + 8 * (2 * FP_L_W)) + 2 * (3 + 8 * FP_L_W) +
  (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W))

def cyDualSetup : Nat :=
  90 + DBKZ_K * (50 + DBKZ_K * cyDualSetupJ) + DBKZ_K * cyDualSetupD

-- =====================================================================
-- 3. Helper Lemmas for Disjointness Inside `fp_dual_setup`
-- =====================================================================

private theorem bv64_slt_of_nat_lt63_ds {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ← bv64_ofInt_natCast, ← bv64_ofInt_natCast,
      bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.ofNat_lt

private theorem mulsHdr_to_enumScratch_ds {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a : Nat}
    (h : MulsHdr dlay.sb a) : EnumScratchMod dlay.toEnumLayout a := by
  unfold MulsHdr InRange at h
  unfold EnumScratchMod InRange
  rcases h with h | h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem cdivMod_to_enumScratch_ds {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a : Nat}
    (h : CdivMod (dlay.slot 4) FP_L_W dlay.sb dlay.tb a) : EnumScratchMod dlay.toEnumLayout a := by
  have hLW_pos : 0 < FP_L_W := by decide
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

private theorem enumScratch_disj_mu {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {i j t : Nat} (hi : i < k) (hj : j < i) (ht : t < FP_L_MU) :
    ¬ EnumScratchMod dlay.toEnumLayout (dlay.muAddr i j + 8 * t) := by
  intro hm
  have hlt := dlay.muAddr_add_lt_sb (a := i) (b := j) hi hj ht
  have hsb : dlay.sb ≤ dlay.eb := by
    have h := dlay.sbEnd_eq
    simp only [EnumLayout.eb]; omega
  unfold EnumScratchMod InRange at hm
  simp only [FPLayout.slot, FPLayout.tb] at hm
  rcases hm with h|h|h|h <;> omega

private theorem enumScratch_disj_d {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {r t : Nat} (hr : r < k) (ht : t < FP_L_W) :
    ¬ EnumScratchMod dlay.toEnumLayout (dlay.dAddr r + 8 * t) := by
  intro hm; unfold EnumScratchMod InRange at hm
  simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at hm
  rcases hm with h|h|h|h <;> omega

private theorem enumScratch_disj_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {off : Nat} (hoff : off < 192) :
    ¬ EnumScratchMod dlay.toEnumLayout (dlay.db + off) := by
  intro hm; have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
  unfold EnumScratchMod InRange at hm
  simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.slot, FPLayout.tb] at he hs hm
  rcases hm with h|h|h|h <;> omega

private theorem enumScratch_disj_dual {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {addr : Nat} (hge : dlay.db ≤ addr) :
    ¬ EnumScratchMod dlay.toEnumLayout addr := by
  intro hm; have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
  unfold EnumScratchMod InRange at hm
  simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.slot, FPLayout.tb] at he hs hm hge
  rcases hm with h|h|h|h <;> omega

private theorem dualMu_ge_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {m t l : Nat} :
    dlay.db ≤ dlay.dualMuAddr m t + 8 * l := by
  simp only [DBKZLayout.dualMuAddr, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase,
    DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
    DBKZLayout.uBase]; omega

private theorem dualMu_disj_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {addr : Nat} (hge : dlay.dualMuBase ≤ addr) :
    ¬ InRange addr dlay.db (dlay.db + 64) := by
  intro h; unfold InRange at h
  have := dlay.dualEb_eq
  simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
    DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at hge
  omega

private theorem dualMu_disj_db_addr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {m t l : Nat} :
    ¬ InRange (dlay.dualMuAddr m t + 8 * l) dlay.db (dlay.db + 64) :=
  dualMu_disj_db dlay (addr := dlay.dualMuAddr m t + 8 * l) (by simp only [DBKZLayout.dualMuAddr]; omega)

private theorem ds_t_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (MU : Nat → Nat → Int) (D : Nat → Int) {a i j : Nat}
    (haK : a + DBKZ_K ≤ k) (hiK : i < DBKZ_K) (hji : j < i)
    (harith : DualSetupArithOk MU D a) :
    ∀ (rem t : Nat) (s : State),
      j + 1 ≤ t → t + rem = i →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_t_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 i →
      rdW s (dlay.db + 48) = BitVec.ofNat 64 j →
      rdW s (dlay.db + 56) = BitVec.ofNat 64 t →
      getS s (dlay.slot 15) FP_L_W =
        MU (a + i) (a + j) +
          ∑ u ∈ Finset.Ico (j + 1) t, (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P →
      (∀ u v, u < DBKZ_K → v < u → getS s (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v)) →
      (∀ u, j < u → u < i →
        getS s (dlay.dualMuAddr (DBKZ_K - 1 - u) (DBKZ_K - 1 - i)) FP_L_MU = fpDualLInv MU a i u) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (16 + rem * cyDualSetupT) (16 + rem * cyDualSetupT) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_store) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨ addr = dlay.db + 56) ∧
        getS sf (dlay.slot 15) FP_L_W =
          MU (a + i) (a + j) +
            ∑ u ∈ Finset.Ico (j + 1) i, (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb6 := dlay.dbHdr_ok.toRead.word (show 6 < 24 by decide)
  have hdb7 := dlay.dbHdr_ok.word (show 7 < 24 by decide)
  have hdb7_rd := dlay.dbHdr_ok.toRead.word (show 7 < 24 by decide)
  have hdb11 := dlay.dbHdr_ok.toRead.word (show 11 < 24 by decide)
  have hslot13 := dlay.slot_ok (idx := 13) (w := 1) (by omega)
  have hslot14 := dlay.slot_ok (idx := 14) (w := 1) (by omega)
  have hslot15 := dlay.slot_ok (idx := 15) (w := 1) (by omega)
  have hslot16 := dlay.slot_ok (idx := 16) (w := 2) (by omega)
  have hslot9 := dlay.slot_ok (idx := 9) (w := 1) (by omega)
  have hslot10 := dlay.slot_ok (idx := 10) (w := 1) (by omega)
  have hLW_pos : 0 < FP_L_W := by have := harith.hLMU_pos; have := harith.hLMU_le_W; omega
  have hdmu_ge_db : dlay.db + 192 ≤ dlay.dualMuBase := by
    simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
      DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.uBase]; omega
  intro rem
  induction rem with
  | zero =>
    intro t s ht1 ht2 hpc hregs hptrs ha_w hi_w hj_w ht_w hacc hMU hDMU
    have hti : t = i := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2087)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2087 dec_2088 dec_2089 dec_2090 dec_2091 dec_2092 dec_2093 dec_2094 dec_2095 dec_2096
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 2097) (addr := dlay.db + 56)
      (by omega) hpc1 dec_2097
      (by rw [hx5_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7_rd.1 hdb7_rd.2.1 hdb7_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2098) (addr := dlay.db + 40)
      (by omega) hpc2 dec_2098
      (by rw [hr2 .x5 (by decide), hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    have hge : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x7) := by
      rw [hr3 .x29 (by decide), hx29_2, rdW_of_mem_eq hm1, ht_w, hx7_3, rdW_of_mem_eq (hm2.trans hm1), hi_w,
          bv64_slt_of_nat_lt63_ds (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2099) (target := lbl_ds_store)
      (by omega) hpc3 dec_2099 (Or.inl ⟨hge, pc_branch_fwd (off := 332) (by decide) (by simp [lbl_ds_store])⟩)
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have r_all : GuardedRunsLe regions s s4 16 16 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    exact ⟨s4, r_all.mono (by omega) (by omega), hpc4,
      FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x29 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 reg).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2).trans (hr1 reg hne_r.1 hne_r.2.1)))) hregs,
      MemExcept.of_mem_eq hm4s _, by rw [getS_of_mem_eq hm4s, hacc, hti]⟩
  | succ rem' ih =>
    intro t s ht1 ht2 hpc hregs hptrs ha_w hi_w hj_w ht_w hacc hMU hDMU
    have hti : t < i := by omega
    have hdm_ok := dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - t) (j := DBKZ_K - 1 - i) (by omega) (by omega)
    have hmu_ok := dlay.muAddr_ok (a := a + t) (b := a + j) (by omega) (by omega)
    -- 2087..2099: calc_db, t < i
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2087)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2087 dec_2088 dec_2089 dec_2090 dec_2091 dec_2092 dec_2093 dec_2094 dec_2095 dec_2096
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 2097) (addr := dlay.db + 56)
      (by omega) hpc1 dec_2097
      (by rw [hx5_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7_rd.1 hdb7_rd.2.1 hdb7_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2098) (addr := dlay.db + 40)
      (by omega) hpc2 dec_2098
      (by rw [hr2 .x5 (by decide), hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    have hlt_ti : BitVec.slt (s3.getReg .x29) (s3.getReg .x7) = true := by
      rw [hr3 .x29 (by decide), hx29_2, rdW_of_mem_eq hm1, ht_w, hx7_3, rdW_of_mem_eq (hm2.trans hm1), hi_w,
          bv64_slt_of_nat_lt63_ds (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2099) (target := 2100)
      (by omega) hpc3 dec_2099 (Or.inr ⟨hlt_ti, rfl⟩)
    -- 2100..2116: sext dual_MU[K-1-t, K-1-i] -> slot 13
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_li_nat_ex (idx := 2100) (rd_nat := DBKZ_K - 1)
      (by omega) hpc4 dec_2100 (by decide) (by decide) (by have := harith.hK_lt; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_sub_nat_ex (idx := 2101) (by omega) hpc5 dec_2101
      hx30_5 ((hr5 .x29 (by decide)).trans ((hr4 .x29).trans ((hr3 .x29 (by decide)).trans (by rw [hx29_2, rdW_of_mem_eq hm1, ht_w]))))
      (by omega) (by omega) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_sub_nat_ex (idx := 2102) (by omega) hpc6 dec_2102
      ((hr6 .x30 (by decide)).trans hx30_5)
      ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7).trans (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hi_w]))))
      (by omega) (by omega) (by decide)
    have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    obtain ⟨s8, r8, hpc8, hm8, hx15_8, hr8⟩ := step_ld_ex (idx := 2103) (addr := dlay.db + 88)
      (by omega) hpc7 dec_2103
      (by rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5, hr3 .x5 (by decide),
              hr2 .x5 (by decide), hx5_1, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hdb11.1 hdb11.2.1 hdb11.2.2 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_mu_tri_addr_ex (idx := 2104)
      (i := DBKZ_K - 1 - t) (j := DBKZ_K - 1 - i) (base := dlay.dualMuBase)
      (rd := .x11) (ri := .x31) (rj := .x30) (tmp := .x14) (base_reg := .x15)
      (by omega) (by omega) (by have := harith.hK_lt; omega) harith.hLmu_lt (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc8
      ((hr8 .x31 (by decide)).trans ((hr7 .x31 (by decide)).trans hx31_6))
      ((hr8 .x30 (by decide)).trans hx30_7) (by rw [hx15_8, rdW_of_mem_eq hm7s, hptrs.hpdmu])
      dec_2104 dec_2105 dec_2106 dec_2107 dec_2108 dec_2109 dec_2110
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧
          reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 reg hne_r.2.2.2.1 hne_r.2.2.2.2.1).trans ((hr8 reg hne_r.2.2.2.2.2.1).trans
        ((hr7 reg hne_r.2.2.2.2.2.2.2.1).trans ((hr6 reg hne_r.2.2.2.2.2.2.2.2).trans
          ((hr5 reg hne_r.2.2.2.2.2.2.2.1).trans ((hr4 reg).trans ((hr3 reg hne_r.2.2.1).trans
            ((hr2 reg hne_r.2.2.2.2.2.2.1).trans (hr1 reg hne_r.1 hne_r.2.1))))))))) hregs
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2111) (slot := 13)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc9 hregs9.hx18 hregs9.hx22
      dec_2111 dec_2112 dec_2113
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (idx := 2114) (rd_nat := FP_L_MU)
      (by omega) hpc10 dec_2114 (by decide) (by decide) (by have := harith.hLmu_lt; omega)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_mv_bv_ex (idx := 2115) (by omega) hpc11 dec_2115
      ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans hregs9.hx9)) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (idx := 2116) (target := lbl_bi_sext)
      (by omega) hpc12 dec_2116 (pc_jal_bwd (off := 2091780) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
    have hm13s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7s)))))
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 reg hne_r.1).trans ((hr12 reg hne_r.2.2.2).trans ((hr11 reg hne_r.2.2.1).trans
        (hr10 reg hne_r.2.1)))) hregs9
    obtain ⟨s14, r14, hpc14, hreg14, hmem14, _, hsext14, _⟩ := run_bi_sext (ret := 2117)
      (by simpa using hslot13) hdm_ok.toRead
      (Or.inr (Or.inl (by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        simp only [DBKZLayout.dualMuAddr, DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.slot, FPLayout.tb] at he hs hdmu_ge_db ⊢
        omega)))
      harith.hLMU_pos hLW_pos (by have := harith.hLmu_lt; omega) (by have := harith.hLW_lt; omega) (by omega)
      hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10)))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9))))
      ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
      ((hr13 .x13 (by decide)).trans hx13_12)
    have hregs14 : FPRegs dlay.toFPLayout s14 := FPRegs.of_leaf hreg14 hregs13
    have hmem_s_14 : MemExcept s s14 (fun addr => InRange addr (dlay.slot 13) (dlay.slot 13 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm13s _).trans (MemExcept.of_memOnlyIn_range hmem14)
    have hsl13_14 : getS s14 (dlay.slot 13) FP_L_W = fpDualLInv MU a i t := by
      rw [hsext14 harith.hLMU_le_W, getS_of_mem_eq hm13s, hDMU t (by omega) hti]
    -- 2117..2144: sext MU[a+t][a+j] -> slot 14
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_calc_db_ex (dlay := dlay) (idx := 2117)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc14 hregs14
      dec_2117 dec_2118 dec_2119 dec_2120 dec_2121 dec_2122 dec_2123 dec_2124 dec_2125 dec_2126
    have hdisj_db_sl : ∀ off < 192, ∀ sl < 20, ¬ InRange (dlay.db + off) (dlay.slot sl) (dlay.slot sl + 8 * FP_L_W) :=
      fun off _ sl hsl h => by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        have hmul : (sl + 1) * (8 * FP_L_W) ≤ 20 * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        have hring : (sl + 1) * (8 * FP_L_W) = sl * (8 * FP_L_W) + 8 * FP_L_W := by ring
        unfold InRange at h; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at he hs h; omega
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 2127) (addr := dlay.db + 24)
      (by omega) hpc15 dec_2127
      (by rw [hx5_15, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx29_17, hr17⟩ := step_ld_ex (idx := 2128) (addr := dlay.db + 56)
      (by omega) hpc16 dec_2128
      (by rw [hr16 .x5 (by decide), hx5_15, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7_rd.1 hdb7_rd.2.1 hdb7_rd.2.2 (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 2129) (addr := dlay.db + 48)
      (by omega) hpc17 dec_2129
      (by rw [hr17 .x5 (by decide), hr16 .x5 (by decide), hx5_15,
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6.1 hdb6.2.1 hdb6.2.2 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx30_19, hr19⟩ := step_add_nat_ex (idx := 2130) (by omega) hpc18 dec_2130
      (by rw [hr18 .x7 (by decide), hr17 .x7 (by decide), hx7_16, rdW_of_mem_eq hm15,
              hmem_s_14 _ (by omega) (hdisj_db_sl 24 (by omega) 13 (by omega)), ha_w])
      (by rw [hr18 .x29 (by decide), hx29_17, rdW_of_mem_eq (hm16.trans hm15),
              hmem_s_14 _ (by omega) (hdisj_db_sl 56 (by omega) 13 (by omega)), ht_w]) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx31_20, hr20⟩ := step_add_nat_ex (idx := 2131) (by omega) hpc19 dec_2131
      (by rw [hr19 .x7 (by decide), hr18 .x7 (by decide), hr17 .x7 (by decide), hx7_16, rdW_of_mem_eq hm15,
              hmem_s_14 _ (by omega) (hdisj_db_sl 24 (by omega) 13 (by omega)), ha_w])
      (by rw [hr19 .x28 (by decide), hx28_18, rdW_of_mem_eq (hm17.trans (hm16.trans hm15)),
              hmem_s_14 _ (by omega) (hdisj_db_sl 48 (by omega) 13 (by omega)), hj_w]) (by decide)
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 reg hne_r.2.2.2.2.2.2).trans ((hr19 reg hne_r.2.2.2.2.2.1).trans ((hr18 reg hne_r.2.2.2.1).trans
        ((hr17 reg hne_r.2.2.2.2.1).trans ((hr16 reg hne_r.2.2.1).trans (hr15 reg hne_r.1 hne_r.2.1)))))) hregs14
    obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_mu_tri_addr_ex (idx := 2132)
      (i := a + t) (j := a + j) (base := dlay.muStore)
      (rd := .x11) (ri := .x30) (rj := .x31) (tmp := .x14) (base_reg := .x26)
      (by omega) (by omega) (by omega) harith.hLmu_lt (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc20
      ((hr20 .x30 (by decide)).trans hx30_19) hx31_20 hregs20.hx26
      dec_2132 dec_2133 dec_2134 dec_2135 dec_2136 dec_2137 dec_2138
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x11 ∧ reg ≠ .x14 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hr21 reg hne_r.1 hne_r.2) hregs20
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2139) (slot := 14)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22
      dec_2139 dec_2140 dec_2141
    obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := step_li_nat_ex (idx := 2142) (rd_nat := FP_L_MU)
      (by omega) hpc22 dec_2142 (by decide) (by decide) (by have := harith.hLmu_lt; omega)
    obtain ⟨s24, r24, hpc24, hm24, hx13_24, hr24⟩ := step_mv_bv_ex (idx := 2143) (by omega) hpc23 dec_2143
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (idx := 2144) (target := lbl_bi_sext)
      (by omega) hpc24 dec_2144 (pc_jal_bwd (off := 2091668) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
    have hm25_14 : s25.mem = s14.mem :=
      hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))))))))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 reg hne_r.1).trans ((hr24 reg hne_r.2.2.2).trans ((hr23 reg hne_r.2.2.1).trans
        (hr22 reg hne_r.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hreg26, hmem26, _, hsext26, _⟩ := run_bi_sext (ret := 2145)
      (by simpa using hslot14) hmu_ok.toRead
      (Or.inr (Or.inr (by
        have h1 := dlay.muAddr_add_le_sb (a := a + t) (b := a + j) (by omega) (by omega) (le_refl FP_L_MU)
        simp only [FPLayout.slot, FPLayout.tb] at h1 ⊢
        omega)))
      harith.hLMU_pos hLW_pos (by have := harith.hLmu_lt; omega) (by have := harith.hLW_lt; omega) (by omega)
      hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans hx11_21))))
      ((hr25 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans hx12_23))
      ((hr25 .x13 (by decide)).trans hx13_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_leaf hreg26 hregs25
    have hsl14_26 : getS s26 (dlay.slot 14) FP_L_W = MU (a + t) (a + j) := by
      rw [hsext26 harith.hLMU_le_W, getS_of_mem_eq hm25_14]
      refine (getS_congr fun l hl => hmem_s_14 _ (by
        have := (hmu_ok.word hl).1; unfold MEMORY_BYTES at this; omega) (by
          have hlt := dlay.muAddr_add_lt_sb (a := a + t) (b := a + j) (by omega) (by omega) hl
          unfold InRange; simp only [FPLayout.slot, FPLayout.tb] at hlt ⊢; omega)).trans
        (hMU t j (by omega) (by omega))
    have hsl13_26 : getS s26 (dlay.slot 13) FP_L_W = fpDualLInv MU a i t := by
      have h1 : getS s26 (dlay.slot 13) FP_L_W = getS s25 (dlay.slot 13) FP_L_W :=
        hmem26.getS_eq (by have := hslot13.lt_pow64; simp at this; omega) (Or.inl (by simp [FPLayout.slot]; omega))
      rw [h1, getS_of_mem_eq hm25_14, hsl13_14]
    -- 2145..2155: bi_mul_s(slot 16, slot 13, slot 14, L_W)
    obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2145) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc26 hregs26.hx18 hregs26.hx22
      dec_2145 dec_2146 dec_2147
    obtain ⟨s28, r28, hpc28, hm28, hx11_28, hr28⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2148) (slot := 13)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc27
      ((hr27 .x18 (by decide)).trans hregs26.hx18) ((hr27 .x22 (by decide)).trans hregs26.hx22)
      dec_2148 dec_2149 dec_2150
    obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2151) (slot := 14)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc28
      ((hr28 .x18 (by decide)).trans ((hr27 .x18 (by decide)).trans hregs26.hx18))
      ((hr28 .x22 (by decide)).trans ((hr27 .x22 (by decide)).trans hregs26.hx22))
      dec_2151 dec_2152 dec_2153
    obtain ⟨s30, r30, hpc30, hm30, hx13_30, hr30⟩ := step_mv_bv_ex (idx := 2154) (by omega) hpc29 dec_2154
      ((hr29 .x9 (by decide)).trans ((hr28 .x9 (by decide)).trans ((hr27 .x9 (by decide)).trans hregs26.hx9))) (by decide)
    obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 2155) (target := lbl_bi_mul_s)
      (by omega) hpc30 dec_2155 (pc_jal_bwd (off := 2089608) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
    have hm31_26 : s31.mem = s26.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27)))
    have hregs31 : FPRegs dlay.toFPLayout s31 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg hne_r.1).trans ((hr30 reg hne_r.2.2.2.2).trans ((hr29 reg hne_r.2.2.2.1).trans
        ((hr28 reg hne_r.2.2.1).trans (hr27 reg hne_r.2.1))))) hregs26
    obtain ⟨s32, r32, hpc32, hreg32, hmem32, hmul32⟩ := run_bi_mul_s (ret := 2156)
      (dst := dlay.slot 16) (pa := dlay.slot 13) (pb := dlay.slot 14) (L := FP_L_W) (sb := dlay.sb) (tb := dlay.tb)
      hslot16 (by simpa using hslot13.toRead) (by simpa using hslot14.toRead)
      (by simpa [FPLayout.slot] using hslot9) (by simpa [FPLayout.slot] using hslot10) dlay.hdr_ok
      hLW_pos (by have := harith.hLW_lt; omega) (by omega)
      (Or.inr (by simp [FPLayout.slot]; omega)) (Or.inl (by simp [FPLayout.slot]; omega))
      (Or.inl (by simp [FPLayout.slot]; omega)) (Or.inl (by simp [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      hpc31 hx1_31
      ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans hx10_27))))
      ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans hx11_28)))
      ((hr31 .x12 (by decide)).trans ((hr30 .x12 (by decide)).trans hx12_29))
      ((hr31 .x13 (by decide)).trans hx13_30) hregs31.hx18 hregs31.hx21 hregs31.hx22
    have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_calleeSaved hreg32 hregs31
    have hmul_val : getS s32 (dlay.slot 16) (2 * FP_L_W) = fpDualLInv MU a i t * MU (a + t) (a + j) := by
      rw [hmul32, getS_of_mem_eq hm31_26, getS_of_mem_eq hm31_26, hsl13_26, hsl14_26]
    have hslice_val : getS s32 (dlay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
        (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
      have hfit := harith.hProd_fit i hiK j hji t (by omega) hti
      rw [harith.hP_eq] at hfit ⊢
      have h1 := getS_slice_ediv (s := s32) (s' := s32) (dst := dlay.slot 16 + 8 * FP_P_WORDS)
        (src := dlay.slot 16) (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W)
        hLW_pos (by have := harith.hPW_gap; omega) (fun _ _ => rfl)
        (by rw [hmul_val]; exact (abs_lt.mp hfit).1.le) (by rw [hmul_val]; exact (abs_lt.mp hfit).2)
      rwa [hmul_val] at h1
    have hsl15_32 : getS s32 (dlay.slot 15) FP_L_W =
        MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) t, (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P := by
      have hdisj_32 : ∀ l < FP_L_W, ¬ (InRange (dlay.slot 15 + 8 * l) (dlay.slot 16) (dlay.slot 16 + 16 * FP_L_W) ∨
          MulsHdr dlay.sb (dlay.slot 15 + 8 * l) ∨
          InRange (dlay.slot 15 + 8 * l) (dlay.tb + 9 * (8 * FP_L_W)) (dlay.tb + 11 * (8 * FP_L_W))) := fun l hl hm => by
        unfold MulsHdr InRange at hm; simp only [FPLayout.slot, FPLayout.tb] at hm
        rcases hm with h|(h|h|h)|h <;> omega
      have h1 : getS s32 (dlay.slot 15) FP_L_W = getS s26 (dlay.slot 15) FP_L_W := by
        rw [← getS_of_mem_eq hm31_26]
        exact getS_congr fun l hl => hmem32 _ (by
          have := ((by simpa using hslot15 : BufOk regions (dlay.slot 15) FP_L_W true).word hl).1
          unfold MEMORY_BYTES at this; omega) (hdisj_32 l hl)
      have h2 : getS s26 (dlay.slot 15) FP_L_W = getS s14 (dlay.slot 15) FP_L_W := by
        rw [← getS_of_mem_eq hm25_14]
        exact hmem26.getS_eq (by have := hslot15.lt_pow64; simp at this; omega) (Or.inr (by simp [FPLayout.slot]; omega))
      have h3 : getS s14 (dlay.slot 15) FP_L_W = getS s (dlay.slot 15) FP_L_W :=
        getS_congr fun l hl => hmem_s_14 _ (by
          have := ((by simpa using hslot15 : BufOk regions (dlay.slot 15) FP_L_W true).word hl).1
          unfold MEMORY_BYTES at this; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
      rw [h1, h2, h3, hacc]
    -- 2156..2167: bi_add(slot 15, slot 15, slot 16 + 8*P_words, L_W)
    obtain ⟨s33, r33, hpc33, hm33, hx12_33, hr33⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2156) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc32 hregs32.hx18 hregs32.hx22
      dec_2156 dec_2157 dec_2158
    obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_addi_nat_ex (idx := 2159) (off := 8 * FP_P_WORDS)
      (by omega) hpc33 dec_2159 hx12_33 (by decide) (by decide) harith.hPW_lt
    obtain ⟨s35, r35, hpc35, hm35, hx10_35, hr35⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2160) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc34
      ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans hregs32.hx18))
      ((hr34 .x22 (by decide)).trans ((hr33 .x22 (by decide)).trans hregs32.hx22))
      dec_2160 dec_2161 dec_2162
    obtain ⟨s36, r36, hpc36, hm36, hx11_36, hr36⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2163) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc35
      ((hr35 .x18 (by decide)).trans ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans hregs32.hx18)))
      ((hr35 .x22 (by decide)).trans ((hr34 .x22 (by decide)).trans ((hr33 .x22 (by decide)).trans hregs32.hx22)))
      dec_2163 dec_2164 dec_2165
    obtain ⟨s37, r37, hpc37, hm37, hx13_37, hr37⟩ := step_mv_bv_ex (idx := 2166) (by omega) hpc36 dec_2166
      ((hr36 .x9 (by decide)).trans ((hr35 .x9 (by decide)).trans ((hr34 .x9 (by decide)).trans ((hr33 .x9 (by decide)).trans hregs32.hx9))))
      (by decide)
    obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (idx := 2167) (target := lbl_bi_add)
      (by omega) hpc37 dec_2167 (pc_jal_bwd (off := 2089016) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hm38_32 : s38.mem = s32.mem := hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))
    have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr38 reg hne_r.1).trans ((hr37 reg hne_r.2.2.2.2).trans ((hr36 reg hne_r.2.2.1).trans
        ((hr35 reg hne_r.2.1).trans ((hr34 reg hne_r.2.2.2.1).trans (hr33 reg hne_r.2.2.2.1)))))) hregs32
    have hslice_ok : BufOk regions (dlay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
      (hslot16.sub (off := FP_P_WORDS) (n := FP_L_W) (by have := harith.hPW_gap; omega)).toRead
    obtain ⟨s39, r39, hpc39, hreg39, hmem39, hadd39⟩ := run_bi_add (ret := 2168)
      (by simpa using hslot15) (by simpa using hslot15.toRead) hslice_ok
      (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega)))
      (by have := harith.hLW_lt; omega) (by omega) hpc38 hx1_38
      ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans hx10_35)))
      ((hr38 .x11 (by decide)).trans ((hr37 .x11 (by decide)).trans hx11_36))
      ((hr38 .x12 (by decide)).trans ((hr37 .x12 (by decide)).trans ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans hx12_34))))
      ((hr38 .x13 (by decide)).trans hx13_37)
    have hregs39 : FPRegs dlay.toFPLayout s39 := FPRegs.of_leaf hreg39 hregs38
    have hacc_next : getS s39 (dlay.slot 15) FP_L_W =
        MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (t + 1),
          (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P := by
      have hfit := harith.hAcc_fit i hiK j hji (t + 1) (by omega) (by omega)
      have hsum_step : MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (t + 1),
            (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P =
          (MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) t,
            (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P) +
            (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
        rw [Finset.sum_Ico_succ_top ht1]; ring
      have h1 := getS_add_of_bi_add hLW_pos hadd39
        (by rw [getS_of_mem_eq hm38_32, getS_of_mem_eq hm38_32, hsl15_32, hslice_val, ← hsum_step]; exact (abs_lt.mp hfit).1.le)
        (by rw [getS_of_mem_eq hm38_32, getS_of_mem_eq hm38_32, hsl15_32, hslice_val, ← hsum_step]; exact (abs_lt.mp hfit).2)
      rw [getS_of_mem_eq hm38_32, getS_of_mem_eq hm38_32, hsl15_32, hslice_val, ← hsum_step] at h1; exact h1
    -- Consolidate MemExcept s s39 into EnumScratchMod!
    have hmem_s_39 : MemExcept s s39 (EnumScratchMod dlay.toEnumLayout) := by
      have hm14_e : MemExcept s s14 (EnumScratchMod dlay.toEnumLayout) :=
        hmem_s_14.mono fun addr h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
      have hm26_e : MemExcept s14 s26 (EnumScratchMod dlay.toEnumLayout) :=
        ((MemExcept.of_mem_eq hm25_14 _).trans (MemExcept.of_memOnlyIn_range hmem26)).mono fun addr h =>
          Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
      have hm32_e : MemExcept s26 s32 (EnumScratchMod dlay.toEnumLayout) :=
        ((MemExcept.of_mem_eq hm31_26 _).trans hmem32).mono fun addr h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
          · exact mulsHdr_to_enumScratch_ds dlay h
          · exact Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
      have hm39_e : MemExcept s32 s39 (EnumScratchMod dlay.toEnumLayout) :=
        ((MemExcept.of_mem_eq hm38_32 _).trans (MemExcept.of_memOnlyIn_range hmem39)).mono fun addr h =>
          Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
      exact ((hm14_e.trans hm26_e).trans hm32_e).trans hm39_e
    -- 2168..2181: calc_db, t += 1, J ds_t_lp
    obtain ⟨s40, r40, hpc40, hm40, hx5_40, hr40⟩ := step_calc_db_ex (dlay := dlay) (idx := 2168)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc39 hregs39
      dec_2168 dec_2169 dec_2170 dec_2171 dec_2172 dec_2173 dec_2174 dec_2175 dec_2176 dec_2177
    obtain ⟨s41, r41, hpc41, hm41, hx29_41, hr41⟩ := step_ld_ex (idx := 2178) (addr := dlay.db + 56)
      (by omega) hpc40 dec_2178
      (by rw [hx5_40, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7_rd.1 hdb7_rd.2.1 hdb7_rd.2.2 (by decide)
    obtain ⟨s42, r42, hpc42, hm42, hx29_42, hr42⟩ := step_addi_nat_ex (idx := 2179) (off := 1)
      (by omega) hpc41 dec_2179
      (by rw [hx29_41, rdW_of_mem_eq hm40, hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega)), ht_w])
      (by decide) rfl (by decide)
    obtain ⟨s43, r43, hpc43, hsd43_eq, hsd43_ne, hr43⟩ := step_sd_ex (idx := 2180) (addr := dlay.db + 56)
      (by omega) hpc42 dec_2180
      (by rw [hr42 .x5 (by decide), hr41 .x5 (by decide), hx5_40,
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7.1 hdb7.2.1 hdb7.2.2
    obtain ⟨s44, r44, hpc44, hm44, hr44⟩ := step_j_ex (idx := 2181) (target := lbl_ds_t_lp)
      (by omega) hpc43 dec_2181 (pc_jal_bwd (off := 2096776) (by decide) (by decide) (by omega) (by simp [lbl_ds_t_lp]))
    have hregs44 : FPRegs dlay.toFPLayout s44 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr44 reg).trans ((hr43 reg).trans ((hr42 reg hne_r.2.2).trans ((hr41 reg hne_r.2.2).trans
        (hr40 reg hne_r.1 hne_r.2.1))))) hregs39
    have hmem_39_44 : MemExcept s39 s44 (fun addr => addr = dlay.db + 56) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm44, hsd43_ne addr ha hne, rdW_of_mem_eq (hm42.trans (hm41.trans hm40))]
    have hmem_s_44 : MemExcept s s44 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨ addr = dlay.db + 56) :=
      (hmem_s_39.mono fun _ h => Or.inl h).trans (hmem_39_44.mono fun _ h => Or.inr h)
    have hptrs44 : DBKZPtrs dlay s44 := {
      hpu := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpu),
      hpdsb := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpdsb),
      hpdd := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpdd),
      hpdmu := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpdmu),
      hpdeb := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpdeb),
      hpeb0 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hpeb0),
      hs0 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs0),
      hs3 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs3),
      hs4 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs4),
      hs5 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs5),
      hs6 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs6),
      hs7 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs7),
      hs8 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs8),
      hs9 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs9),
      hs10 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs10),
      hs11 := (hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hptrs.hs11)
    }
    have hacc44 : getS s44 (dlay.slot 15) FP_L_W =
        MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (t + 1),
          (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P := by
      refine (getS_congr fun l hl => hmem_39_44 _ (by
        have := ((by simpa using hslot15 : BufOk regions (dlay.slot 15) FP_L_W true).word hl).1
        unfold MEMORY_BYTES at this; omega) (by
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.slot, FPLayout.tb] at he hs ⊢; omega)).trans hacc_next
    have hMU44 : ∀ u v, u < DBKZ_K → v < u → getS s44 (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v) :=
      fun u v hu hv => by
        refine (getS_congr fun l hl => hmem_s_44 _ (by
          have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · exact enumScratch_disj_mu dlay (by omega) (by omega) hl h
            · have he := dlay.enumEnd_eq
              have htri : (a + u) * (a + u - 1) / 2 + (a + v) < k * (k - 1) / 2 := by
                have hle1 : (a + u) * (a + u - 1) / 2 + (a + u) ≤ (a + u + 1) * (a + u) / 2 := by
                  have h2 := Nat.mul_comm (a + u + 1) (a + u)
                  have hev : (a + u) * (a + u - 1) + 2 * (a + u) = (a + u + 1) * (a + u) := by
                    generalize hx : a + u = x at *
                    cases x with
                    | zero => omega
                    | succ m => simp [Nat.add_sub_cancel]; ring
                  omega
                have hle2 : (a + u + 1) * (a + u) ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
                omega
              have hlt_eb : dlay.muAddr (a + u) (a + v) + 8 * l < dlay.eb := by
                have hlt := dlay.muAddr_add_lt_sb (a := a + u) (b := a + v) (by omega) (by omega) hl
                have hsb : dlay.sb ≤ dlay.eb := by
                  have h := dlay.sbEnd_eq; simp only [EnumLayout.eb]; omega
                omega
              simp only [DBKZLayout.db] at h he; omega)).trans (hMU u v hu hv)
    have hDMU44 : ∀ u, j < u → u < i →
        getS s44 (dlay.dualMuAddr (DBKZ_K - 1 - u) (DBKZ_K - 1 - i)) FP_L_MU = fpDualLInv MU a i u := fun u hu1 hu2 => by
      refine (getS_congr fun l hl => hmem_s_44 _ (by
        have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - u) (j := DBKZ_K - 1 - i) (by omega) (by omega)).word hl).1
        unfold MEMORY_BYTES at this; omega) (by
          rintro (h | h)
          · exact enumScratch_disj_dual dlay (dualMu_ge_db dlay) h
          · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega))).trans (hDMU u hu1 hu2)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, haccf⟩ := ih (t + 1) s44 (by omega) (by omega) hpc44 hregs44 hptrs44
      ((hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans ha_w))
      ((hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hi_w))
      ((hmem_39_44 _ (by omega) (by omega)).trans ((hmem_s_39 _ (by omega) (enumScratch_disj_db dlay (by omega))).trans hj_w))
      (by rw [rdW_of_mem_eq hm44, hsd43_eq, hx29_42]) hacc44 hMU44 hDMU44
    have r_iter : GuardedRunsLe regions s s44 cyDualSetupT cyDualSetupT := by
      have r_a : GuardedRunsLe regions s s14 (38 + (7 + 9 * FP_L_W)) (38 + (7 + 9 * FP_L_W)) :=
        ((((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
          (GuardedRunsLe.of_exact r8)).thenDo r9).thenDo r10).thenDo
          ((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12))).thenDo
          (GuardedRunsLe.of_exact r13)).thenDo r14).mono (by have := harith.hLMU_le_W; omega) (by have := harith.hLMU_le_W; omega)
      have r_b : GuardedRunsLe regions s14 s26 (37 + (7 + 9 * FP_L_W)) (37 + (7 + 9 * FP_L_W)) :=
        ((((((((((r15.thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
          (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
          (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo
          ((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24))).thenDo
          (GuardedRunsLe.of_exact r25)).thenDo r26).mono (by have := harith.hLMU_le_W; omega) (by have := harith.hLMU_le_W; omega)
      have r_c : GuardedRunsLe regions s26 s32 (20 + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)))
          (20 + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W))) :=
        (((((r27.thenDo r28).thenDo r29).thenDo (GuardedRunsLe.of_exact r30)).thenDo
          (GuardedRunsLe.of_exact r31)).thenDo r32).mono (by omega) (by omega)
      have r_d : GuardedRunsLe regions s32 s44 (38 + (4 + 15 * FP_L_W)) (38 + (4 + 15 * FP_L_W)) :=
        ((((((((((r33.thenDo (GuardedRunsLe.of_exact r34)).thenDo r35).thenDo r36).thenDo
          (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39).thenDo r40).thenDo
          ((GuardedRunsLe.of_exact r41).thenDo (GuardedRunsLe.of_exact r42))).thenDo
          (GuardedRunsLe.of_exact r43)).thenDo (GuardedRunsLe.of_exact r44)).mono (by omega) (by omega)
      exact (((r_a.thenDo r_b).thenDo r_c).thenDo r_d).mono (by unfold cyDualSetupT; omega) (by unfold cyDualSetupT; omega)
    have hcy_t : (rem' + 1) * cyDualSetupT = rem' * cyDualSetupT + cyDualSetupT := by ring
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem_s_44.trans hmemf, haccf⟩

-- =====================================================================
-- 4. Signed Negation, Left-Shift Copy & Floor-Div Helpers
-- =====================================================================

private theorem getS_neg_of_bi_neg {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (hneg : getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) < getS s src L) :
    getS s' dst L = -getS s src L := by
  have hb_src := getS_bounds s src L hL
  have hb_dst := getS_bounds s' dst L hL
  have hu_lt : getU s src L < 2 ^ (64 * L) := getU_lt_pow64 s src L
  have hmod1 := getS_sub_getU_mod s' dst L
  have hmod2 := getS_sub_getU_mod s src L
  have hmod3 : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hneg]
    by_cases hz : getU s src L = 0
    · simp [hz]
    · have hsub_lt : 2 ^ (64 * L) - getU s src L < 2 ^ (64 * L) := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hnat : (2 ^ (64 * L) - getU s src L) + getU s src L = 2 ^ (64 * L) := Nat.sub_add_cancel hu_lt.le
      have hint : ((2 ^ (64 * L) - getU s src L : Nat) : Int) + (getU s src L : Int) = (2 ^ (64 * L) : Int) := by
        exact_mod_cast hnat
      rw [hint]; exact Int.emod_self
  have hd : (getS s' dst L - (-getS s src L)) % (2 ^ (64 * L) : Int) = 0 := by
    have heq : getS s' dst L - (-getS s src L) =
        (getS s' dst L - (getU s' dst L : Int)) + (getS s src L - (getU s src L : Int)) +
        ((getU s' dst L : Int) + (getU s src L : Int)) := by ring
    rw [heq]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmod1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hmod3
    rw [hq1, hq2, hq3, show (2 ^ (64 * L) : Int) * q1 + (2 ^ (64 * L) : Int) * q2 + (2 ^ (64 * L) : Int) * q3 =
      (2 ^ (64 * L) : Int) * (q1 + q2 + q3) by ring]
    exact Int.mul_emod_right _ _
  exact eq_of_mod_pow64 hL hd hb_dst.1 hb_dst.2 (by omega) (by omega)

private theorem getU_zero_parts {s : State} {ptr a b : Nat}
    (hz : getU s ptr (a + b) = 0) :
    getU s ptr a = 0 ∧ getU s (ptr + 8 * a) b = 0 := by
  have hsp := getU_split s ptr a b
  rw [hz] at hsp
  have hp : 0 < 2 ^ (64 * a) := Nat.two_pow_pos _
  constructor <;> nlinarith

private theorem getS_zero_copy_shift {s1 s2 : State} {dst src sh L : Nat}
    (hL : 0 < L) (hfit : sh + L ≤ 2 * L) (hdst_lt : dst + 8 * (2 * L) ≤ 2 ^ 64)
    (hz : getU s1 dst (2 * L) = 0)
    (hmem : MemOnlyIn s1 s2 (dst + 8 * sh) (dst + 8 * sh + 8 * L))
    (hcp : getS s2 (dst + 8 * sh) L = getS s1 src L)
    (hsrc_pos : 0 < getS s1 src L)
    (hsh_lt : getS s1 src L * (2 : Int) ^ (64 * sh) < 2 ^ (64 * (2 * L) - 1)) :
    getS s2 dst (2 * L) = getS s1 src L * (2 : Int) ^ (64 * sh) := by
  have hz1 : getU s1 dst sh = 0 ∧ getU s1 (dst + 8 * sh) (2 * L - sh) = 0 := by
    have hz' : getU s1 dst (sh + (2 * L - sh)) = 0 := by rwa [Nat.add_sub_cancel' (by omega)]
    exact getU_zero_parts hz'
  have hz2 : getU s1 (dst + 8 * sh + 8 * L) (2 * L - sh - L) = 0 := by
    have hz' : getU s1 (dst + 8 * sh) (L + (2 * L - sh - L)) = 0 := by
      rw [show L + (2 * L - sh - L) = 2 * L - sh by omega]; exact hz1.2
    exact (getU_zero_parts hz').2
  have hlo0 : getU s2 dst sh = 0 := by
    have heq : getU s2 dst sh = getU s1 dst sh := getU_eq_of_rdW_eq fun j hj =>
      hmem.rdW_eq (by omega) (Or.inl (by omega))
    rw [heq, hz1.1]
  have hhi0 : getU s2 (dst + 8 * sh + 8 * L) (2 * L - sh - L) = 0 := by
    have heq : getU s2 (dst + 8 * sh + 8 * L) (2 * L - sh - L) =
        getU s1 (dst + 8 * sh + 8 * L) (2 * L - sh - L) := getU_eq_of_rdW_eq fun j hj =>
      hmem.rdW_eq (by omega) (Or.inr (by omega))
    rw [heq, hz2]
  have hmid_eq : (getU s2 (dst + 8 * sh) L : Int) = getS s1 src L := by
    have hnn : 0 ≤ getS s2 (dst + 8 * sh) L := by omega
    have hlt : getU s2 (dst + 8 * sh) L < 2 ^ (64 * L - 1) := by
      by_contra hge
      have hlt2 : getU s2 (dst + 8 * sh) L < 2 ^ (64 * L) := getU_lt_pow64 _ _ _
      dsimp only [getS] at hnn; rw [if_neg hge] at hnn; omega
    rw [← hcp]; dsimp only [getS]; rw [if_pos hlt]
  have hu_all : getU s2 dst (2 * L) = 2 ^ (64 * sh) * getU s2 (dst + 8 * sh) L := by
    have h1 := getU_split s2 dst sh (2 * L - sh)
    rw [Nat.add_sub_cancel' (by omega), hlo0, zero_add] at h1
    have h2 := getU_split s2 (dst + 8 * sh) L (2 * L - sh - L)
    rw [show L + (2 * L - sh - L) = 2 * L - sh by omega, hhi0, mul_zero, add_zero] at h2
    rw [h1, h2]
  have hu_int : (getU s2 dst (2 * L) : Int) = getS s1 src L * (2 : Int) ^ (64 * sh) := by
    rw [hu_all]; push_cast; rw [hmid_eq]; ring
  have hu_lt : getU s2 dst (2 * L) < 2 ^ (64 * (2 * L) - 1) := by
    have : (getU s2 dst (2 * L) : Int) < (2 ^ (64 * (2 * L) - 1) : Int) := by rw [hu_int]; exact hsh_lt
    exact_mod_cast this
  change (if getU s2 dst (2 * L) < 2 ^ (64 * (2 * L) - 1) then (getU s2 dst (2 * L) : Int)
    else (getU s2 dst (2 * L) : Int) - (2 ^ (64 * (2 * L)) : Nat)) = _
  rw [if_pos hu_lt, hu_int]

private theorem int_ediv_eq_of_bounds {a b q : Int} (hb : 0 < b)
    (h1 : b * q ≤ a) (h2 : a < b * (q + 1)) : a / b = q := by
  have hmod := Int.mul_ediv_add_emod a b
  have hr0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hr1 : a % b < b := Int.emod_lt_of_pos a hb
  have hd1 : b * (a / b) ≤ a := by linarith
  have hd2 : a < b * (a / b + 1) := by linarith
  nlinarith

private theorem step_addi_sub1_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {v : Int}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (4095 : BitVec 12))))
    (hrs1 : s.getReg rs1 = BitVec.ofInt 64 v) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (v - 1) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsext : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  have hadd : BitVec.ofInt 64 v + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (v - 1) := by
    rw [hsext, ← BitVec.ofInt_add, show v + -1 = v - 1 by omega]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofInt 64 (v - 1))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hadd]) hrd
  simpa only [instructionCycles] using h

private theorem muAddr_lt_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {u v l : Nat} (hu : u < k) (hv : v < u) (hl : l < FP_L_MU) :
    dlay.muAddr u v + 8 * l < dlay.db := by
  have hlt := dlay.muAddr_add_lt_sb (a := u) (b := v) hu hv hl
  have he := dlay.enumEnd_eq
  have hs := dlay.sbEnd_eq
  have hsb_db : dlay.sb < dlay.db := by
    simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd] at he hs ⊢
    omega
  omega

private theorem dualMuAddr_lt_dualDBase {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {m t l : Nat}
    (hm : m < DBKZ_K) (ht : t < m) (hl : l < FP_L_MU) :
    dlay.dualMuAddr m t + 8 * l < dlay.dualDBase := by
  have htri : m * (m - 1) / 2 + t < DBKZ_K * (DBKZ_K - 1) / 2 := by
    have hev : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with | zero => omega | succ q => simp [Nat.add_sub_cancel]; ring
    have hle2 : (m + 1) * m ≤ DBKZ_K * (DBKZ_K - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul : (m * (m - 1) / 2 + t + 1) * (8 * FP_L_MU) ≤
      (DBKZ_K * (DBKZ_K - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (m * (m - 1) / 2 + t + 1) * (8 * FP_L_MU) =
      (m * (m - 1) / 2 + t) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  have hEq8 : (8 : Nat) * ((DBKZ_K * (DBKZ_K - 1) / 2) * FP_L_MU) =
      (DBKZ_K * (DBKZ_K - 1) / 2) * (8 * FP_L_MU) := by ring
  have hle : dlay.dualMuAddr m t + 8 * l < dlay.dualMuEnd := by
    simp only [DBKZLayout.dualMuAddr, FPLayout.muTriIdx, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
      dbkzDualMuWords]
    rw [hEq8]
    omega
  have hlt : dlay.dualMuEnd < dlay.dualDBase := by
    simp only [DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, DBKZLayout.dualSb, DBKZLayout.dualDBase,
      DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.uBase,
      DBKZLayout.db, dbkzDualMuWords]
    omega
  omega

-- =====================================================================
-- 5. Middle `j`-Loop (`ds_j_lp`, PC `2045..2231`)
-- =====================================================================

private theorem ds_j_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (MU : Nat → Nat → Int) (D : Nat → Int) {a i : Nat}
    (haK : a + DBKZ_K ≤ k) (hi1 : 1 ≤ i) (hiK : i < DBKZ_K)
    (harith : DualSetupArithOk MU D a) :
    ∀ (rem : Nat) (s : State),
      rem ≤ i →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_j_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 i →
      rdW s (dlay.db + 48) = BitVec.ofInt 64 ((rem : Int) - 1) →
      (∀ u v, u < DBKZ_K → v < u → getS s (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v)) →
      (∀ u, rem ≤ u → u < i →
        getS s (dlay.dualMuAddr (DBKZ_K - 1 - u) (DBKZ_K - 1 - i)) FP_L_MU = fpDualLInv MU a i u) →
      (∀ i' < i, ∀ j' < i',
        getS s (dlay.dualMuAddr (DBKZ_K - 1 - j') (DBKZ_K - 1 - i')) FP_L_MU = fpDualLInv MU a i' j') →
      ∃ sf : State,
        GuardedRunsLe regions s sf (15 + rem * cyDualSetupJ) (15 + rem * cyDualSetupJ) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_i_next) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
          InRange addr (dlay.db + 48) (dlay.db + 64) ∨ InRange addr dlay.dualMuBase dlay.dualMuEnd) ∧
        (∀ i' ≤ i, ∀ j' < i',
          getS sf (dlay.dualMuAddr (DBKZ_K - 1 - j') (DBKZ_K - 1 - i')) FP_L_MU = fpDualLInv MU a i' j') := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by unfold FP_N; decide
  have hLW_pos : 0 < FP_L_W := by unfold FP_L_W; decide
  have hdb_lt := dlay.dbHdr_ok.lt_pow64
  have hdb3_rd := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb6 := dlay.dbHdr_ok.word (show 6 < 24 by decide)
  have hdb6_rd := dlay.dbHdr_ok.toRead.word (show 6 < 24 by decide)
  have hdb7 := dlay.dbHdr_ok.word (show 7 < 24 by decide)
  have hdb11_rd := dlay.dbHdr_ok.toRead.word (show 11 < 24 by decide)
  have hslot15 := dlay.slot_ok (idx := 15) (w := 1) (by omega)
  intro rem
  induction rem with
  | zero =>
    intro s _ hpc hregs hptrs _ _ hj_w _ hDMU_cur hDMU_prev
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2045)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2045 dec_2046 dec_2047 dec_2048 dec_2049 dec_2050 dec_2051 dec_2052 dec_2053 dec_2054
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2055) (addr := dlay.db + 48)
      (by omega) hpc1 dec_2055
      (by rw [hx5_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    have hlt_true : BitVec.slt (s2.getReg .x28) (s2.getReg .x0) = true := by
      rw [hx28_2, rdW_of_mem_eq hm1, hj_w, getReg_x0]; decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := 2056) (target := lbl_ds_i_next)
      (by omega) hpc2 dec_2056 (Or.inl ⟨hlt_true, pc_branch_fwd (off := 704) (by decide) (by simp [lbl_ds_i_next])⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg).trans ((hr2 reg hne_r.2.2).trans (hr1 reg hne_r.1 hne_r.2.1))) hregs
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, MemExcept.of_mem_eq hm3_s _, fun i' hi' j' hj' => ?_⟩
    rw [getS_of_mem_eq hm3_s]
    by_cases heq : i' = i
    · subst heq; exact hDMU_cur j' (by omega) hj'
    · exact hDMU_prev i' (by omega) j' hj'
  | succ j ih =>
    intro s hj_le hpc hregs hptrs ha_w hi_w hj_w hMU hDMU_cur hDMU_prev
    have hj_nat : rdW s (dlay.db + 48) = BitVec.ofNat 64 j := by
      rw [hj_w, show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, bv64_ofInt_natCast]
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2045)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2045 dec_2046 dec_2047 dec_2048 dec_2049 dec_2050 dec_2051 dec_2052 dec_2053 dec_2054
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2055) (addr := dlay.db + 48)
      (by omega) hpc1 dec_2055
      (by rw [hx5_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    have hlt_not : ¬ BitVec.slt (s2.getReg .x28) (s2.getReg .x0) := by
      rw [hx28_2, rdW_of_mem_eq hm1, hj_nat, getReg_x0,
          bv64_slt_of_nat_lt63_ds (by omega) (by decide)]; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := 2056) (target := 2057)
      (by omega) hpc2 dec_2056 (Or.inr ⟨hlt_not, rfl⟩)
    -- 2057..2073: bi_sext(slot 15, muAddr (a+i) (a+j), L_MU, L_W)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_ld_ex (idx := 2057) (addr := dlay.db + 24)
      (by omega) hpc3 dec_2057
      (by rw [hr3 .x5, hr2 .x5 (by decide), hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hdb3_rd.1 hdb3_rd.2.1 hdb3_rd.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 2058) (addr := dlay.db + 40)
      (by omega) hpc4 dec_2058
      (by rw [hr4 .x5 (by decide), hr3 .x5, hr2 .x5 (by decide), hx5_1,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_add_nat_ex (idx := 2059) (by omega) hpc5 dec_2059
      (by rw [hr5 .x29 (by decide), hx29_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), ha_w])
      (by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hi_w]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (idx := 2060) (by omega) hpc6 dec_2060
      (by rw [hr6 .x29 (by decide), hr5 .x29 (by decide), hx29_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), ha_w])
      (by rw [hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28, hx28_2, rdW_of_mem_eq hm1, hj_nat])
      (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg hne_r.2.2.2.2.2.2).trans ((hr6 reg hne_r.2.2.2.2.2.1).trans ((hr5 reg hne_r.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg).trans ((hr2 reg hne_r.2.2.2.1).trans
          (hr1 reg hne_r.1 hne_r.2.1))))))) hregs
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_mu_tri_addr_ex (idx := 2061)
      (i := a + i) (j := a + j) (base := dlay.muStore)
      (rd := .x11) (ri := .x30) (rj := .x31) (tmp := .x14) (base_reg := .x26)
      (by omega) (by omega) (by omega) harith.hLmu_lt (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc7
      ((hr7 .x30 (by decide)).trans hx30_6) hx31_7 hregs7.hx26
      dec_2061 dec_2062 dec_2063 dec_2064 dec_2065 dec_2066 dec_2067
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x11 ∧ reg ≠ .x14 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hr8 reg hne_r.1 hne_r.2) hregs7
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2068) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc8 hregs8.hx18 hregs8.hx22
      dec_2068 dec_2069 dec_2070
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 2071) (rd_nat := FP_L_MU)
      (by omega) hpc9 dec_2071 (by decide) (by decide) (by have := harith.hLmu_lt; omega)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_mv_bv_ex (idx := 2072) (by omega) hpc10 dec_2072
      ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans hregs8.hx9)) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2073) (target := lbl_bi_sext)
      (by omega) hpc11 dec_2073 (pc_jal_bwd (off := 2091952) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg hne_r.1).trans ((hr11 reg hne_r.2.2.2).trans ((hr10 reg hne_r.2.2.1).trans
        (hr9 reg hne_r.2.1)))) hregs8
    have hmu_ok := dlay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13, _⟩ := run_bi_sext (ret := 2074)
      (by simpa using hslot15) hmu_ok.toRead
      (Or.inr (Or.inr (by
        have h1 := dlay.muAddr_add_le_sb (a := a + i) (b := a + j) (by omega) (by omega) (le_refl FP_L_MU)
        simp only [FPLayout.slot, FPLayout.tb] at h1 ⊢
        omega)))
      harith.hLMU_pos hLW_pos (by have := harith.hLmu_lt; omega) (by have := harith.hLW_lt; omega) (by omega)
      hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9)))
      ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))))
      ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
      ((hr12 .x13 (by decide)).trans hx13_11)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_leaf hreg13 hregs12
    have hmem_s_13 : MemExcept s s13 (EnumScratchMod dlay.toEnumLayout) :=
      ((MemExcept.of_mem_eq hm12_s _).trans (MemExcept.of_memOnlyIn_range hmem13)).mono fun addr h =>
        Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
    -- 2074..2086: calc_db, db+56 := j + 1
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_calc_db_ex (dlay := dlay) (idx := 2074)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc13 hregs13
      dec_2074 dec_2075 dec_2076 dec_2077 dec_2078 dec_2079 dec_2080 dec_2081 dec_2082 dec_2083
    obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 2084) (addr := dlay.db + 48)
      (by omega) hpc14 dec_2084
      (by rw [hx5_14, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_addi_nat_ex (idx := 2085) (off := 1)
      (by omega) hpc15 dec_2085
      (by rw [hx28_15, rdW_of_mem_eq hm14, hmem_s_13 _ (by omega) (enumScratch_disj_db dlay (by omega)), hj_nat])
      (by decide) rfl (by decide)
    obtain ⟨s17, r17, hpc17, hsd17_eq, hsd17_ne, hr17⟩ := step_sd_ex (idx := 2086) (addr := dlay.db + 56)
      (by omega) hpc16 dec_2086
      (by rw [hr16 .x5 (by decide), hr15 .x5 (by decide), hx5_14,
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hdb7.1 hdb7.2.1 hdb7.2.2
    have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 reg).trans ((hr16 reg hne_r.2.2).trans ((hr15 reg hne_r.2.2).trans
        (hr14 reg hne_r.1 hne_r.2.1)))) hregs13
    have hmem_13_17 : MemExcept s13 s17 (fun addr => addr = dlay.db + 56) := fun addr ha hne => by
      rw [hsd17_ne addr ha hne, rdW_of_mem_eq (hm16.trans (hm15.trans hm14))]
    have hmem_s_17 : MemExcept s s17 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨ addr = dlay.db + 56) :=
      (hmem_s_13.mono fun _ h => Or.inl h).trans (hmem_13_17.mono fun _ h => Or.inr h)
    have hptrs17 : DBKZPtrs dlay s17 := {
      hpu := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpu,
      hpdsb := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpdsb,
      hpdd := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpdd,
      hpdmu := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpdmu,
      hpdeb := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpdeb,
      hpeb0 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hpeb0,
      hs0 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs0,
      hs3 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs3,
      hs4 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs4,
      hs5 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs5,
      hs6 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs6,
      hs7 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs7,
      hs8 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs8,
      hs9 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs9,
      hs10 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs10,
      hs11 := (hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hptrs.hs11
    }
    have hsl15_17 : getS s17 (dlay.slot 15) FP_L_W =
        MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (j + 1),
          (fpDualLInv MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ FP_P := by
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      have h1 : getS s17 (dlay.slot 15) FP_L_W = getS s13 (dlay.slot 15) FP_L_W :=
        getS_congr fun l hl => hmem_13_17 _ (by
          have := ((by simpa using hslot15 : BufOk regions (dlay.slot 15) FP_L_W true).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at he hs ⊢; omega)
      rw [h1, hsext13 harith.hLMU_le_W, getS_of_mem_eq hm12_s, hMU i j hiK (by omega)]
    -- Call ds_t_loop
    obtain ⟨s18, r18, hpc18, hregs18, hmem18, hacc18⟩ := ds_t_loop dlay hkK MU D haK hiK (by omega) harith
      (i - (j + 1)) (j + 1) s17 le_rfl (by omega) hpc17 hregs17 hptrs17
      ((hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans ha_w)
      ((hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hi_w)
      ((hmem_s_17 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega)).trans hj_nat)
      (by rw [hsd17_eq, hx28_16]) hsl15_17
      (fun u v hu hv => (getS_congr fun l hl => hmem_s_17 _ (by
          have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · exact enumScratch_disj_mu dlay (by omega) (by omega) hl h
            · have := muAddr_lt_db dlay (by omega : a + u < k) (by omega : a + v < a + u) hl; omega)).trans
        (hMU u v hu hv))
      (fun u hu1 hu2 => (getS_congr fun l hl => hmem_s_17 _ (by
          have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - u) (j := DBKZ_K - 1 - i) (by omega) (by omega)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · exact enumScratch_disj_dual dlay (dualMu_ge_db dlay) h
            · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega))).trans
        (hDMU_cur u (by omega) hu2))
    have hmem_s_18 : MemExcept s s18 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨ addr = dlay.db + 56) :=
      hmem_s_17.trans hmem18
    -- 2182..2189: bi_neg(slot 15, slot 15, FP_L_W)
    obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2182) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc18 hregs18.hx18 hregs18.hx22
      dec_2182 dec_2183 dec_2184
    obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2185) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc19
      ((hr19 .x18 (by decide)).trans hregs18.hx18) ((hr19 .x22 (by decide)).trans hregs18.hx22)
      dec_2185 dec_2186 dec_2187
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_mv_bv_ex (idx := 2188) (by omega) hpc20 dec_2188
      ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans hregs18.hx9)) (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2189) (target := lbl_bi_neg)
      (by omega) hpc21 dec_2189 (pc_jal_bwd (off := 2088872) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
    have hm22_18 : s22.mem = s18.mem := hm22.trans (hm21.trans (hm20.trans hm19))
    have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr22 reg hne_r.1).trans ((hr21 reg hne_r.2.2.2).trans ((hr20 reg hne_r.2.2.1).trans
        (hr19 reg hne_r.2.1)))) hregs18
    obtain ⟨s23, r23, hpc23, hreg23, hmem23, hneg23⟩ := run_bi_neg (ret := 2190)
      (by simpa using hslot15) (by simpa using hslot15.toRead) (Or.inl rfl)
      (by have := harith.hLW_lt; omega) (by omega) hpc22 hx1_22
      ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19)))
      ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20))
      ((hr22 .x12 (by decide)).trans hx12_21)
    have hregs23 : FPRegs dlay.toFPLayout s23 := FPRegs.of_leaf hreg23 hregs22
    have hlinv23 : getS s23 (dlay.slot 15) FP_L_W = fpDualLInv MU a i j := by
      have hacc_fit := harith.hAcc_fit i hiK j (by omega) i (by omega) le_rfl
      have hlo : -(2 ^ (64 * FP_L_W - 1) : Int) < getS s22 (dlay.slot 15) FP_L_W := by
        rw [getS_of_mem_eq hm22_18, hacc18]; exact (abs_lt.mp hacc_fit).1
      rw [getS_neg_of_bi_neg hLW_pos hneg23 hlo, getS_of_mem_eq hm22_18, hacc18, fpDualLInv_eq (by omega)]
    have hmem_s_23 : MemExcept s s23 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨ addr = dlay.db + 56) :=
      hmem_s_18.trans (((MemExcept.of_mem_eq hm22_18 _).trans (MemExcept.of_memOnlyIn_range hmem23)).mono fun addr h =>
        Or.inl (Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))))
    -- 2190..2217: store dualMuAddr (15 - j) (15 - i) := trunc(slot 15, L_MU)
    obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_calc_db_ex (dlay := dlay) (idx := 2190)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc23 hregs23
      dec_2190 dec_2191 dec_2192 dec_2193 dec_2194 dec_2195 dec_2196 dec_2197 dec_2198 dec_2199
    obtain ⟨s25, r25, hpc25, hm25, hx7_25, hr25⟩ := step_ld_ex (idx := 2200) (addr := dlay.db + 40)
      (by omega) hpc24 dec_2200
      (by rw [hx5_24, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 2201) (addr := dlay.db + 48)
      (by omega) hpc25 dec_2201
      (by rw [hr25 .x5 (by decide), hx5_24, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx30_27, hr27⟩ := step_li_nat_ex (idx := 2202) (rd_nat := DBKZ_K - 1)
      (by omega) hpc26 dec_2202 (by decide) (by decide) (by have := harith.hK_lt; omega)
    obtain ⟨s28, r28, hpc28, hm28, hx31_28, hr28⟩ := step_sub_nat_ex (idx := 2203) (by omega) hpc27 dec_2203
      hx30_27
      (by rw [hr27 .x28 (by decide), hx28_26, rdW_of_mem_eq (hm25.trans hm24),
              hmem_s_23 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega), hj_nat])
      (by omega) (by omega) (by decide)
    obtain ⟨s29, r29, hpc29, hm29, hx30_29, hr29⟩ := step_sub_nat_ex (idx := 2204) (by omega) hpc28 dec_2204
      ((hr28 .x30 (by decide)).trans hx30_27)
      (by rw [hr28 .x7 (by decide), hr27 .x7 (by decide), hr26 .x7 (by decide), hx7_25, rdW_of_mem_eq hm24,
              hmem_s_23 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega), hi_w])
      (by omega) (by omega) (by decide)
    obtain ⟨s30, r30, hpc30, hm30, hx15_30, hr30⟩ := step_ld_ex (idx := 2205) (addr := dlay.db + 88)
      (by omega) hpc29 dec_2205
      (by rw [hr29 .x5 (by decide), hr28 .x5 (by decide), hr27 .x5 (by decide), hr26 .x5 (by decide),
              hr25 .x5 (by decide), hx5_24, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hdb11_rd.1 hdb11_rd.2.1 hdb11_rd.2.2 (by decide)
    have hregs30 : FPRegs dlay.toFPLayout s30 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x15 ∧ reg ≠ .x28 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr30 reg hne_r.2.2.2.1).trans ((hr29 reg hne_r.2.2.2.2.2.1).trans ((hr28 reg hne_r.2.2.2.2.2.2).trans
        ((hr27 reg hne_r.2.2.2.2.2.1).trans ((hr26 reg hne_r.2.2.2.2.1).trans ((hr25 reg hne_r.2.2.1).trans
          (hr24 reg hne_r.1 hne_r.2.1))))))) hregs23
    obtain ⟨s31, r31, hpc31, hm31, hx10_31, hr31⟩ := step_mu_tri_addr_ex (idx := 2206)
      (i := DBKZ_K - 1 - j) (j := DBKZ_K - 1 - i) (base := dlay.dualMuBase)
      (rd := .x10) (ri := .x31) (rj := .x30) (tmp := .x14) (base_reg := .x15)
      (by omega) (by omega) (by omega) harith.hLmu_lt (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc30
      ((hr30 .x31 (by decide)).trans ((hr29 .x31 (by decide)).trans hx31_28))
      ((hr30 .x30 (by decide)).trans hx30_29)
      (by rw [hx15_30, rdW_of_mem_eq (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))),
              hmem_s_23 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega), hptrs.hpdmu])
      dec_2206 dec_2207 dec_2208 dec_2209 dec_2210 dec_2211 dec_2212
    have hregs31 : FPRegs dlay.toFPLayout s31 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x10 ∧ reg ≠ .x14 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hr31 reg hne_r.1 hne_r.2) hregs30
    obtain ⟨s32, r32, hpc32, hm32, hx11_32, hr32⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2213) (slot := 15)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc31 hregs31.hx18 hregs31.hx22
      dec_2213 dec_2214 dec_2215
    obtain ⟨s33, r33, hpc33, hm33, hx12_33, hr33⟩ := step_li_nat_ex (idx := 2216) (rd_nat := FP_L_MU)
      (by omega) hpc32 dec_2216 (by decide) (by decide) (by have := harith.hLmu_lt; omega)
    obtain ⟨s34, r34, hpc34, hm34, hx1_34, hr34⟩ := step_jal_ex (idx := 2217) (target := lbl_bi_copy)
      (by omega) hpc33 dec_2217 (pc_jal_bwd (off := 2088680) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hm34_23 : s34.mem = s23.mem :=
      hm34.trans (hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))))))))
    have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr34 reg hne_r.1).trans ((hr33 reg hne_r.2.2).trans (hr32 reg hne_r.2.1))) hregs31
    have hdmu_ok := dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - j) (j := DBKZ_K - 1 - i) (by omega) (by omega)
    have hslot15_mu : BufOk regions (dlay.slot 15) FP_L_MU false :=
      (by simpa using hslot15 : BufOk regions (dlay.slot 15) FP_L_W true).sub (off := 0) (n := FP_L_MU)
        (by have := harith.hLMU_le_W; omega) |>.toRead
    have hdisj_dmu_sl : dlay.slot 15 + 8 * FP_L_MU ≤ dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) := by
      have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
      simp only [DBKZLayout.dualMuAddr, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase,
        DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
        DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at he hs ⊢
      have := harith.hLMU_le_W; omega
    obtain ⟨s35, r35, hpc35, hreg35, hmem35, _, hcp35_s⟩ := run_bi_copy (ret := 2218)
      hdmu_ok hslot15_mu (Or.inr (Or.inr hdisj_dmu_sl))
      (by have := harith.hLmu_lt; omega) (by omega) hpc34 hx1_34
      ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans hx10_31)))
      ((hr34 .x11 (by decide)).trans ((hr33 .x11 (by decide)).trans hx11_32))
      ((hr34 .x12 (by decide)).trans hx12_33)
    have hregs35 : FPRegs dlay.toFPLayout s35 := FPRegs.of_leaf hreg35 hregs34
    have hdmu_written : getS s35 (dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i)) FP_L_MU = fpDualLInv MU a i j := by
      rw [hcp35_s, getS_of_mem_eq hm34_23]
      have hfit := harith.hLInv_fit_MU i hiK j (by omega)
      have htr := getS_trunc_eq (s := s23) (s' := s23) (dst := dlay.slot 15) (src := dlay.slot 15)
        (Ls := FP_L_W) (Ld := FP_L_MU) harith.hLMU_pos harith.hLMU_le_W (fun _ _ => rfl)
        (by rw [hlinv23]; exact (abs_lt.mp hfit).1.le) (by rw [hlinv23]; exact (abs_lt.mp hfit).2)
      rw [htr, hlinv23]
    have hdmu_in_range : ∀ addr, InRange addr (dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i))
        (dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) + 8 * FP_L_MU) →
        InRange addr dlay.dualMuBase dlay.dualMuEnd := by
      intro addr h; unfold InRange at h ⊢
      have htri : (DBKZ_K - 1 - j) * ((DBKZ_K - 1 - j) - 1) / 2 + (DBKZ_K - 1 - i) < DBKZ_K * (DBKZ_K - 1) / 2 := by
        have hm := DBKZ_K - 1 - j
        have hev_gen : ∀ x : Nat, 0 < x → x * (x - 1) + 2 * x = (x + 1) * x := fun x hx => by
          cases x with | zero => omega | succ m => simp; ring
        have hev : (DBKZ_K - 1 - j) * ((DBKZ_K - 1 - j) - 1) + 2 * (DBKZ_K - 1 - j) =
            (DBKZ_K - 1 - j + 1) * (DBKZ_K - 1 - j) := hev_gen (DBKZ_K - 1 - j) (by omega)
        have hle2 : (DBKZ_K - 1 - j + 1) * (DBKZ_K - 1 - j) ≤ DBKZ_K * (DBKZ_K - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hmul : ((DBKZ_K - 1 - j) * ((DBKZ_K - 1 - j) - 1) / 2 + (DBKZ_K - 1 - i) + 1) * (8 * FP_L_MU) ≤
          (DBKZ_K * (DBKZ_K - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
      have hring : ((DBKZ_K - 1 - j) * ((DBKZ_K - 1 - j) - 1) / 2 + (DBKZ_K - 1 - i) + 1) * (8 * FP_L_MU) =
          ((DBKZ_K - 1 - j) * ((DBKZ_K - 1 - j) - 1) / 2 + (DBKZ_K - 1 - i)) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
      have hEq8 : (8 : Nat) * ((DBKZ_K * (DBKZ_K - 1) / 2) * FP_L_MU) =
          (DBKZ_K * (DBKZ_K - 1) / 2) * (8 * FP_L_MU) := by ring
      have hle : dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) + 8 * FP_L_MU ≤ dlay.dualMuEnd := by
        simp only [DBKZLayout.dualMuAddr, FPLayout.muTriIdx, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
          dbkzDualMuWords]
        rw [hEq8]
        omega
      have hbase : dlay.dualMuBase ≤ dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) := by
        simp only [DBKZLayout.dualMuAddr]; exact Nat.le_add_right _ _
      exact ⟨le_trans hbase h.1, lt_of_lt_of_le h.2 hle⟩
    -- 2218..2231: calc_db, db+48 := j - 1, J ds_j_lp
    obtain ⟨s36, r36, hpc36, hm36, hx5_36, hr36⟩ := step_calc_db_ex (dlay := dlay) (idx := 2218)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc35 hregs35
      dec_2218 dec_2219 dec_2220 dec_2221 dec_2222 dec_2223 dec_2224 dec_2225 dec_2226 dec_2227
    obtain ⟨s37, r37, hpc37, hm37, hx28_37, hr37⟩ := step_ld_ex (idx := 2228) (addr := dlay.db + 48)
      (by omega) hpc36 dec_2228
      (by rw [hx5_36, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    have hj_35 : rdW s35 (dlay.db + 48) = BitVec.ofInt 64 (j : Int) := by
      have h1 : rdW s35 (dlay.db + 48) = rdW s34 (dlay.db + 48) :=
        hmem35.rdW_eq (by omega) (Or.inl (by
          simp only [DBKZLayout.dualMuAddr, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase,
            DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb,
            DBKZLayout.dualSb, DBKZLayout.uBase]; omega))
      rw [h1, rdW_of_mem_eq hm34_23, hmem_s_23 _ (by omega) (by rintro (h|h); exact enumScratch_disj_db dlay (by omega) h; omega),
          hj_nat, bv64_ofInt_natCast]
    obtain ⟨s38, r38, hpc38, hm38, hx28_38, hr38⟩ := step_addi_sub1_int_ex (idx := 2229) (v := (j : Int))
      (by omega) hpc37 dec_2229 (by rw [hx28_37, rdW_of_mem_eq hm36, hj_35]) (by decide)
    obtain ⟨s39, r39, hpc39, hsd39_eq, hsd39_ne, hr39⟩ := step_sd_ex (idx := 2230) (addr := dlay.db + 48)
      (by omega) hpc38 dec_2230
      (by rw [hr38 .x5 (by decide), hr37 .x5 (by decide), hx5_36,
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6.1 hdb6.2.1 hdb6.2.2
    obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_j_ex (idx := 2231) (target := lbl_ds_j_lp)
      (by omega) hpc39 dec_2231 (pc_jal_bwd (off := 2096408) (by decide) (by decide) (by omega) (by simp [lbl_ds_j_lp]))
    have r_iter : GuardedRunsLe regions s s40 cyDualSetupJ cyDualSetupJ := by
      have r_a : GuardedRunsLe regions s s13 (37 + (7 + 9 * FP_L_W)) (37 + (7 + 9 * FP_L_W)) :=
        ((((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo r9).thenDo
          ((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11))).thenDo
          (GuardedRunsLe.of_exact r12)).thenDo r13).mono (by have := harith.hLMU_le_W; omega) (by have := harith.hLMU_le_W; omega))
      have r_b : GuardedRunsLe regions s13 s18 (32 + (i - (j + 1)) * cyDualSetupT) (32 + (i - (j + 1)) * cyDualSetupT) :=
        (((((r14.thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
          (GuardedRunsLe.of_exact r17)).thenDo r18).mono (by omega) (by omega))
      have r_c : GuardedRunsLe regions s18 s23 (14 + (4 + 11 * FP_L_W)) (14 + (4 + 11 * FP_L_W)) :=
        ((((r19.thenDo r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono
          (by omega) (by omega)
      have r_d : GuardedRunsLe regions s23 s35 (36 + (3 + 8 * FP_L_MU)) (36 + (3 + 8 * FP_L_MU)) :=
        (((((((((((r24.thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
          (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
          (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo r31).thenDo r32).thenDo
          (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo r35).mono (by omega) (by omega)
      have r_e : GuardedRunsLe regions s35 s40 17 17 :=
        ((((r36.thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)).thenDo
          (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).mono (by omega) (by omega)
      have hti_le : (i - (j + 1)) * cyDualSetupT ≤ DBKZ_K * cyDualSetupT := Nat.mul_le_mul_right _ (by omega)
      exact ((((r_a.thenDo r_b).thenDo r_c).thenDo r_d).thenDo r_e).mono
        (by unfold cyDualSetupJ; omega) (by unfold cyDualSetupJ; omega)
    have hregs40 : FPRegs dlay.toFPLayout s40 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr40 reg).trans ((hr39 reg).trans ((hr38 reg hne_r.2.2).trans ((hr37 reg hne_r.2.2).trans
        (hr36 reg hne_r.1 hne_r.2.1))))) hregs35
    have hmem_23_40 : MemExcept s23 s40 (fun addr =>
        InRange addr (dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i))
          (dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) + 8 * FP_L_MU) ∨ addr = dlay.db + 48) :=
      (((MemExcept.of_mem_eq hm34_23 _).trans (MemExcept.of_memOnlyIn_range hmem35)).mono fun _ h => Or.inl h).trans
        (fun addr ha hne => by
          rw [rdW_of_mem_eq hm40, hsd39_ne addr ha (fun heq => hne (Or.inr heq)),
              rdW_of_mem_eq (hm38.trans (hm37.trans hm36))])
    have hmem_s_40 : MemExcept s s40 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
        InRange addr (dlay.db + 48) (dlay.db + 64) ∨ InRange addr dlay.dualMuBase dlay.dualMuEnd) :=
      (hmem_s_23.mono fun addr h => by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by unfold InRange; omega))).trans
      (hmem_23_40.mono fun addr h => by
        rcases h with h | h
        · exact Or.inr (Or.inr (hdmu_in_range addr h))
        · exact Or.inr (Or.inl (by unfold InRange; omega)))
    have hdb_disj_all : ∀ off, 64 ≤ off → off < 192 →
        ¬ (EnumScratchMod dlay.toEnumLayout (dlay.db + off) ∨
           InRange (dlay.db + off) (dlay.db + 48) (dlay.db + 64) ∨
           InRange (dlay.db + off) dlay.dualMuBase dlay.dualMuEnd) := fun off h1 h2 => by
      rintro (h | h | h)
      · exact enumScratch_disj_db dlay h2 h
      · unfold InRange at h; omega
      · unfold InRange at h
        simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
          DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
        omega
    have hptrs40 : DBKZPtrs dlay s40 := {
      hpu := (hmem_s_40 _ (by omega) (hdb_disj_all 64 (by omega) (by omega))).trans hptrs.hpu,
      hpdsb := (hmem_s_40 _ (by omega) (hdb_disj_all 72 (by omega) (by omega))).trans hptrs.hpdsb,
      hpdd := (hmem_s_40 _ (by omega) (hdb_disj_all 80 (by omega) (by omega))).trans hptrs.hpdd,
      hpdmu := (hmem_s_40 _ (by omega) (hdb_disj_all 88 (by omega) (by omega))).trans hptrs.hpdmu,
      hpdeb := (hmem_s_40 _ (by omega) (hdb_disj_all 96 (by omega) (by omega))).trans hptrs.hpdeb,
      hpeb0 := (hmem_s_40 _ (by omega) (hdb_disj_all 104 (by omega) (by omega))).trans hptrs.hpeb0,
      hs0 := (hmem_s_40 _ (by omega) (hdb_disj_all 112 (by omega) (by omega))).trans hptrs.hs0,
      hs3 := (hmem_s_40 _ (by omega) (hdb_disj_all 120 (by omega) (by omega))).trans hptrs.hs3,
      hs4 := (hmem_s_40 _ (by omega) (hdb_disj_all 128 (by omega) (by omega))).trans hptrs.hs4,
      hs5 := (hmem_s_40 _ (by omega) (hdb_disj_all 136 (by omega) (by omega))).trans hptrs.hs5,
      hs6 := (hmem_s_40 _ (by omega) (hdb_disj_all 144 (by omega) (by omega))).trans hptrs.hs6,
      hs7 := (hmem_s_40 _ (by omega) (hdb_disj_all 152 (by omega) (by omega))).trans hptrs.hs7,
      hs8 := (hmem_s_40 _ (by omega) (hdb_disj_all 160 (by omega) (by omega))).trans hptrs.hs8,
      hs9 := (hmem_s_40 _ (by omega) (hdb_disj_all 168 (by omega) (by omega))).trans hptrs.hs9,
      hs10 := (hmem_s_40 _ (by omega) (hdb_disj_all 176 (by omega) (by omega))).trans hptrs.hs10,
      hs11 := (hmem_s_40 _ (by omega) (hdb_disj_all 184 (by omega) (by omega))).trans hptrs.hs11
    }
    -- Helper: distinct triangular indices give disjoint `dualMuAddr` blocks
    have hdmu_tri_disj : ∀ m1 t1 m2 t2, m1 < DBKZ_K → t1 < m1 → m2 < DBKZ_K → t2 < m2 →
        (m1 ≠ m2 ∨ t1 ≠ t2) →
        ∀ l < FP_L_MU, ¬ InRange (dlay.dualMuAddr m1 t1 + 8 * l)
          (dlay.dualMuAddr m2 t2) (dlay.dualMuAddr m2 t2 + 8 * FP_L_MU) := by
      intro m1 t1 m2 t2 hm1 ht1 hm2 ht2 hne l hl hr
      have hidx_ne : m1 * (m1 - 1) / 2 + t1 ≠ m2 * (m2 - 1) / 2 + t2 := by
        intro heq
        have hlt_ord : ∀ x y, x < y → ∀ u < x, ∀ v < y, x * (x - 1) / 2 + u < y * (y - 1) / 2 + v := by
          intro x y hxy u hu v hv
          have hev : x * (x - 1) + 2 * x = (x + 1) * x := by
            cases x with | zero => omega | succ m => simp [Nat.add_sub_cancel]; ring
          have hle2 : (x + 1) * x ≤ y * (y - 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        rcases lt_trichotomy m1 m2 with h | rfl | h
        · have := hlt_ord m1 m2 h t1 ht1 t2 ht2; omega
        · rcases hne with hne | hne; exact hne rfl; omega
        · have := hlt_ord m2 m1 h t2 ht2 t1 ht1; omega
      unfold InRange at hr; simp only [DBKZLayout.dualMuAddr, FPLayout.muTriIdx] at hr
      rcases lt_or_gt_of_ne hidx_ne with h | h
      · have hmul : (m1 * (m1 - 1) / 2 + t1 + 1) * (8 * FP_L_MU) ≤ (m2 * (m2 - 1) / 2 + t2) * (8 * FP_L_MU) :=
          Nat.mul_le_mul_right _ h
        have hring : (m1 * (m1 - 1) / 2 + t1 + 1) * (8 * FP_L_MU) =
            (m1 * (m1 - 1) / 2 + t1) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        omega
      · have hmul : (m2 * (m2 - 1) / 2 + t2 + 1) * (8 * FP_L_MU) ≤ (m1 * (m1 - 1) / 2 + t1) * (8 * FP_L_MU) :=
          Nat.mul_le_mul_right _ h
        have hring : (m2 * (m2 - 1) / 2 + t2 + 1) * (8 * FP_L_MU) =
            (m2 * (m2 - 1) / 2 + t2) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        omega
    have hha40 : rdW s40 (dlay.db + 24) = BitVec.ofNat 64 a := by
      refine (hmem_23_40 _ (by omega) ?_).trans ((hmem_s_23 _ (by omega) ?_).trans ha_w)
      · rintro (h | h)
        · exact dualMu_disj_db dlay (addr := dlay.db + 24) (by unfold InRange at h; simp only [DBKZLayout.dualMuAddr] at h; omega) (by unfold InRange; omega)
        · omega
      · rintro (h | h); exact enumScratch_disj_db dlay (by omega) h; omega
    have hhi40 : rdW s40 (dlay.db + 40) = BitVec.ofNat 64 i := by
      refine (hmem_23_40 _ (by omega) ?_).trans ((hmem_s_23 _ (by omega) ?_).trans hi_w)
      · rintro (h | h)
        · exact dualMu_disj_db dlay (addr := dlay.db + 40) (by unfold InRange at h; simp only [DBKZLayout.dualMuAddr] at h; omega) (by unfold InRange; omega)
        · omega
      · rintro (h | h); exact enumScratch_disj_db dlay (by omega) h; omega
    have hMU40 : ∀ u v, u < DBKZ_K → v < u → getS s40 (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v) :=
      fun u v hu hv => (getS_congr fun l hl => hmem_s_40 _ (by
        have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
        unfold MEMORY_BYTES at this; omega) (by
          have hlt := muAddr_lt_db dlay (by omega : a + u < k) (by omega : a + v < a + u) hl
          rintro (h | h | h)
          · exact enumScratch_disj_mu dlay (by omega) (by omega) hl h
          · unfold InRange at h; omega
          · unfold InRange at h
            simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
              DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
            omega)).trans (hMU u v hu hv)
    have hDMU_cur40 : ∀ u, j ≤ u → u < i →
        getS s40 (dlay.dualMuAddr (DBKZ_K - 1 - u) (DBKZ_K - 1 - i)) FP_L_MU = fpDualLInv MU a i u := fun u hu1 hu2 => by
      by_cases huj : u = j
      · rw [huj]
        refine (getS_congr fun l hl => ?_).trans hdmu_written
        rw [rdW_of_mem_eq hm40, hsd39_ne _ (by
          have := (hdmu_ok.word hl).1; unfold MEMORY_BYTES at this; omega) (by
            have := dualMu_disj_db dlay (addr := dlay.dualMuAddr (DBKZ_K - 1 - j) (DBKZ_K - 1 - i) + 8 * l)
              (by simp only [DBKZLayout.dualMuAddr]; omega)
            intro heq; exact this (by rw [heq]; unfold InRange; omega)),
          rdW_of_mem_eq (hm38.trans (hm37.trans hm36))]
      · refine (getS_congr fun l hl => (hmem_23_40 _ (by
          have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - u) (j := DBKZ_K - 1 - i) (by omega) (by omega)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · exact hdmu_tri_disj (DBKZ_K - 1 - u) (DBKZ_K - 1 - i) (DBKZ_K - 1 - j) (DBKZ_K - 1 - i)
                (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) l hl h
            · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega))).trans
          (hmem_s_23 _ (by
            have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - u) (j := DBKZ_K - 1 - i) (by omega) (by omega)).word hl).1
            unfold MEMORY_BYTES at this; omega) (by
              rintro (h | h)
              · exact enumScratch_disj_dual dlay (dualMu_ge_db dlay) h
              · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega)))).trans
          (hDMU_cur u (by omega) hu2)
    have hDMU_prev40 : ∀ i' < i, ∀ j' < i',
        getS s40 (dlay.dualMuAddr (DBKZ_K - 1 - j') (DBKZ_K - 1 - i')) FP_L_MU = fpDualLInv MU a i' j' := fun i' hi' j' hj' => by
      refine (getS_congr fun l hl => (hmem_23_40 _ (by
        have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - j') (j := DBKZ_K - 1 - i') (by omega) (by omega)).word hl).1
        unfold MEMORY_BYTES at this; omega) (by
          rintro (h | h)
          · exact hdmu_tri_disj (DBKZ_K - 1 - j') (DBKZ_K - 1 - i') (DBKZ_K - 1 - j) (DBKZ_K - 1 - i)
              (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) l hl h
          · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega))).trans
        (hmem_s_23 _ (by
          have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - j') (j := DBKZ_K - 1 - i') (by omega) (by omega)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · exact enumScratch_disj_dual dlay (dualMu_ge_db dlay) h
            · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega)))).trans
        (hDMU_prev i' hi' j' hj')
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdmu_f⟩ := ih s40 (by omega) hpc40 hregs40 hptrs40
      hha40 hhi40 (by rw [rdW_of_mem_eq hm40, hsd39_eq, hx28_38]) hMU40 hDMU_cur40 hDMU_prev40
    have hcy_j : (j + 1) * cyDualSetupJ = j * cyDualSetupJ + cyDualSetupJ := by ring
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem_s_40.trans hmemf, hdmu_f⟩

-- =====================================================================
-- 6. Outer `i`-Loop (`ds_i_lp`, PC `2030..2245`)
-- =====================================================================

private theorem ds_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (MU : Nat → Nat → Int) (D : Nat → Int) {a : Nat}
    (haK : a + DBKZ_K ≤ k) (harith : DualSetupArithOk MU D a) :
    ∀ (rem i : Nat) (s : State),
      1 ≤ i → i + rem = DBKZ_K →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_i_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 i →
      (∀ u v, u < DBKZ_K → v < u → getS s (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v)) →
      (∀ i' < i, ∀ j' < i',
        getS s (dlay.dualMuAddr (DBKZ_K - 1 - j') (DBKZ_K - 1 - i')) FP_L_MU = fpDualLInv MU a i' j') →
      ∃ sf : State,
        GuardedRunsLe regions s sf (16 + rem * (50 + DBKZ_K * cyDualSetupJ))
          (16 + rem * (50 + DBKZ_K * cyDualSetupJ)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_d_init) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
          InRange addr (dlay.db + 40) (dlay.db + 64) ∨ InRange addr dlay.dualMuBase dlay.dualMuEnd) ∧
        (∀ m < DBKZ_K, ∀ t < m,
          getS sf (dlay.dualMuAddr m t) FP_L_MU = fpDualMU MU a m t) := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by unfold FP_N; decide
  have hdb_lt := dlay.dbHdr_ok.lt_pow64
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb6 := dlay.dbHdr_ok.word (show 6 < 24 by decide)
  intro rem
  induction rem with
  | zero =>
    intro i s _ hi_eq hpc hregs _ _ hi_w _ hDMU
    have hiK : i = DBKZ_K := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2030)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2030 dec_2031 dec_2032 dec_2033 dec_2034 dec_2035 dec_2036 dec_2037 dec_2038 dec_2039
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2040) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2040
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 2041) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2041 (by decide) (by decide) harith.hK_lt
    have hge_true : ¬ BitVec.slt (s3.getReg .x7) (s3.getReg .x28) := by
      rw [hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1, hi_w, hiK, hx28_3,
          bv64_slt_of_nat_lt63_ds (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2042) (target := lbl_ds_d_init)
      (by omega) hpc3 dec_2042 (Or.inl ⟨hge_true, pc_branch_fwd (off := 816) (by decide) (by simp [lbl_ds_d_init])⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne_r.2.2.2).trans ((hr2 reg hne_r.2.2.1).trans
        (hr1 reg hne_r.1 hne_r.2.1)))) hregs
    refine ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega), hpc4, hregs4, MemExcept.of_mem_eq hm4_s _,
      fun m hm t ht => ?_⟩
    rw [getS_of_mem_eq hm4_s]
    have h1 := hDMU (DBKZ_K - 1 - t) (by omega) (DBKZ_K - 1 - m) (by omega)
    simpa only [fpDualMU, show DBKZ_K - 1 - (DBKZ_K - 1 - m) = m by omega,
      show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega] using h1
  | succ rem ih =>
    intro i s hi1 hi_eq hpc hregs hptrs ha_w hi_w hMU hDMU
    have hiK : i < DBKZ_K := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2030)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2030 dec_2031 dec_2032 dec_2033 dec_2034 dec_2035 dec_2036 dec_2037 dec_2038 dec_2039
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2040) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2040
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 2041) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2041 (by decide) (by decide) harith.hK_lt
    have hlt_true : BitVec.slt (s3.getReg .x7) (s3.getReg .x28) = true := by
      rw [hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1, hi_w, hx28_3,
          bv64_slt_of_nat_lt63_ds (by omega) (by unfold DBKZ_K; decide)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2042) (target := 2043)
      (by omega) hpc3 dec_2042 (Or.inr ⟨hlt_true, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_addi_sub1_int_ex (idx := 2043) (v := (i : Int))
      (by omega) hpc4 dec_2043
      (by rw [hr4 .x7, hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1, hi_w, bv64_ofInt_natCast]) (by decide)
    obtain ⟨s6, r6, hpc6, hsd6_eq, hsd6_ne, hr6⟩ := step_sd_ex (idx := 2044) (addr := dlay.db + 48)
      (by omega) hpc5 dec_2044
      (by rw [hr5 .x5 (by decide), hr4 .x5, hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1,
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6.1 hdb6.2.1 hdb6.2.2
    have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg).trans ((hr5 reg hne_r.2.2.2).trans ((hr4 reg).trans ((hr3 reg hne_r.2.2.2).trans
        ((hr2 reg hne_r.2.2.1).trans (hr1 reg hne_r.1 hne_r.2.1)))))) hregs
    have hmem_s_6 : MemExcept s s6 (fun addr => addr = dlay.db + 48) := fun addr ha hne => by
      rw [hsd6_ne addr ha hne, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]
    have hptrs6 : DBKZPtrs dlay s6 := {
      hpu := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpu,
      hpdsb := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpdsb,
      hpdd := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpdd,
      hpdmu := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpdmu,
      hpdeb := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpdeb,
      hpeb0 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hpeb0,
      hs0 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs0,
      hs3 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs3,
      hs4 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs4,
      hs5 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs5,
      hs6 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs6,
      hs7 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs7,
      hs8 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs8,
      hs9 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs9,
      hs10 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs10,
      hs11 := (hmem_s_6 _ (by omega) (by omega)).trans hptrs.hs11
    }
    -- Call ds_j_loop with rem := i
    obtain ⟨s7, r7, hpc7, hregs7, hmem7, hdmu7⟩ := ds_j_loop dlay hkK MU D haK hi1 hiK harith
      i s6 le_rfl hpc6 hregs6 hptrs6
      ((hmem_s_6 _ (by omega) (by omega)).trans ha_w)
      ((hmem_s_6 _ (by omega) (by omega)).trans hi_w)
      (by rw [hsd6_eq, hx28_5])
      (fun u v hu hv => (getS_congr fun l hl => hmem_s_6 _ (by
          have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            have := muAddr_lt_db dlay (by omega : a + u < k) (by omega : a + v < a + u) hl; omega)).trans
        (hMU u v hu hv))
      (fun u hu1 hu2 => (by omega))
      (fun i' hi' j' hj' => (getS_congr fun l hl => hmem_s_6 _ (by
          have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - j') (j := DBKZ_K - 1 - i') (by omega) (by omega)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            intro heq; exact dualMu_disj_db_addr dlay
              (by rw [heq]; unfold InRange; omega))).trans (hDMU i' hi' j' hj'))
    -- 2232..2245: calc_db, db+40 := i + 1, J ds_i_lp
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_calc_db_ex (dlay := dlay) (idx := 2232)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc7 hregs7
      dec_2232 dec_2233 dec_2234 dec_2235 dec_2236 dec_2237 dec_2238 dec_2239 dec_2240 dec_2241
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 2242) (addr := dlay.db + 40)
      (by omega) hpc8 dec_2242
      (by rw [hx5_8, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hhi7 : rdW s7 (dlay.db + 40) = BitVec.ofNat 64 i := by
      refine (hmem7 _ (by omega) ?_).trans ((hmem_s_6 _ (by omega) (by omega)).trans hi_w)
      rintro (h | h | h)
      · exact enumScratch_disj_db dlay (by omega) h
      · unfold InRange at h; omega
      · exact dualMu_disj_db dlay (addr := dlay.db + 40) (by unfold InRange at h; omega) (by unfold InRange; omega)
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_addi_nat_ex (idx := 2243) (off := 1)
      (by omega) hpc9 dec_2243 (by rw [hx7_9, rdW_of_mem_eq hm8, hhi7]) (by decide) rfl (by decide)
    obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 2244) (addr := dlay.db + 40)
      (by omega) hpc10 dec_2244
      (by rw [hr10 .x5 (by decide), hr9 .x5 (by decide), hx5_8,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_j_ex (idx := 2245) (target := lbl_ds_i_lp)
      (by omega) hpc11 dec_2245 (pc_jal_bwd (off := 2096292) (by decide) (by decide) (by omega) (by simp [lbl_ds_i_lp]))
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg).trans ((hr11 reg).trans ((hr10 reg hne_r.2.2).trans ((hr9 reg hne_r.2.2).trans
        (hr8 reg hne_r.1 hne_r.2.1))))) hregs7
    have hmem_7_12 : MemExcept s7 s12 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm12, hsd11_ne addr ha hne, rdW_of_mem_eq (hm10.trans (hm9.trans hm8))]
    have hmem_s_12 : MemExcept s s12 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
        InRange addr (dlay.db + 40) (dlay.db + 64) ∨ InRange addr dlay.dualMuBase dlay.dualMuEnd) :=
      ((hmem_s_6.mono fun _ h => Or.inr (Or.inl (by unfold InRange; omega))).trans
       (hmem7.mono fun _ h => by
         rcases h with h|h|h
         · exact Or.inl h
         · exact Or.inr (Or.inl (by unfold InRange at h ⊢; omega))
         · exact Or.inr (Or.inr h))).trans
      (hmem_7_12.mono fun _ h => Or.inr (Or.inl (by unfold InRange; omega)))
    have hdb_disj12 : ∀ off, (off < 40 ∨ (64 ≤ off ∧ off < 192)) →
        ¬ (EnumScratchMod dlay.toEnumLayout (dlay.db + off) ∨
           InRange (dlay.db + off) (dlay.db + 40) (dlay.db + 64) ∨
           InRange (dlay.db + off) dlay.dualMuBase dlay.dualMuEnd) := fun off hoff => by
      rintro (h | h | h)
      · exact enumScratch_disj_db dlay (by omega) h
      · unfold InRange at h; omega
      · unfold InRange at h
        simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
          DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
        omega
    have hptrs12 : DBKZPtrs dlay s12 := {
      hpu := (hmem_s_12 _ (by omega) (hdb_disj12 64 (by omega))).trans hptrs.hpu,
      hpdsb := (hmem_s_12 _ (by omega) (hdb_disj12 72 (by omega))).trans hptrs.hpdsb,
      hpdd := (hmem_s_12 _ (by omega) (hdb_disj12 80 (by omega))).trans hptrs.hpdd,
      hpdmu := (hmem_s_12 _ (by omega) (hdb_disj12 88 (by omega))).trans hptrs.hpdmu,
      hpdeb := (hmem_s_12 _ (by omega) (hdb_disj12 96 (by omega))).trans hptrs.hpdeb,
      hpeb0 := (hmem_s_12 _ (by omega) (hdb_disj12 104 (by omega))).trans hptrs.hpeb0,
      hs0 := (hmem_s_12 _ (by omega) (hdb_disj12 112 (by omega))).trans hptrs.hs0,
      hs3 := (hmem_s_12 _ (by omega) (hdb_disj12 120 (by omega))).trans hptrs.hs3,
      hs4 := (hmem_s_12 _ (by omega) (hdb_disj12 128 (by omega))).trans hptrs.hs4,
      hs5 := (hmem_s_12 _ (by omega) (hdb_disj12 136 (by omega))).trans hptrs.hs5,
      hs6 := (hmem_s_12 _ (by omega) (hdb_disj12 144 (by omega))).trans hptrs.hs6,
      hs7 := (hmem_s_12 _ (by omega) (hdb_disj12 152 (by omega))).trans hptrs.hs7,
      hs8 := (hmem_s_12 _ (by omega) (hdb_disj12 160 (by omega))).trans hptrs.hs8,
      hs9 := (hmem_s_12 _ (by omega) (hdb_disj12 168 (by omega))).trans hptrs.hs9,
      hs10 := (hmem_s_12 _ (by omega) (hdb_disj12 176 (by omega))).trans hptrs.hs10,
      hs11 := (hmem_s_12 _ (by omega) (hdb_disj12 184 (by omega))).trans hptrs.hs11
    }
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdmu_f⟩ := ih (i + 1) s12 (by omega) (by omega) hpc12 hregs12 hptrs12
      ((hmem_s_12 _ (by omega) (hdb_disj12 24 (by omega))).trans ha_w)
      (by rw [rdW_of_mem_eq hm12, hsd11_eq, hx7_10])
      (fun u v hu hv => (getS_congr fun l hl => hmem_s_12 _ (by
          have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            have hlt := muAddr_lt_db dlay (by omega : a + u < k) (by omega : a + v < a + u) hl
            rintro (h | h | h)
            · exact enumScratch_disj_mu dlay (by omega) (by omega) hl h
            · unfold InRange at h; omega
            · unfold InRange at h
              simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
                DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
              omega)).trans (hMU u v hu hv))
      (fun i' hi' j' hj' => (getS_congr fun l hl => hmem_7_12 _ (by
          have := ((dlay.dualMuAddr_ok hkK (i := DBKZ_K - 1 - j') (j := DBKZ_K - 1 - i') (by omega) (by omega)).word hl).1
          unfold MEMORY_BYTES at this; omega) (by
            intro heq; exact dualMu_disj_db_addr dlay
              (by rw [heq]; unfold InRange; omega))).trans (hdmu7 i' (by omega) j' hj'))
    have r_iter : GuardedRunsLe regions s s12 (50 + DBKZ_K * cyDualSetupJ) (50 + DBKZ_K * cyDualSetupJ) := by
      have hi_le : i * cyDualSetupJ ≤ DBKZ_K * cyDualSetupJ := Nat.mul_le_mul_right _ (by omega)
      exact (((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
    have hcy_i : (rem + 1) * (50 + DBKZ_K * cyDualSetupJ) =
        rem * (50 + DBKZ_K * cyDualSetupJ) + (50 + DBKZ_K * cyDualSetupJ) := by ring
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      hmem_s_12.trans hmemf, hdmu_f⟩

-- =====================================================================
-- 7. Reciprocal Diagonal Loop (`ds_d_lp`, PC `2257..2344`)
-- =====================================================================

private theorem ds_d_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (MU : Nat → Nat → Int) (D : Nat → Int) {a : Nat}
    (haK : a + DBKZ_K ≤ k) (harith : DualSetupArithOk MU D a) :
    ∀ (rem r : Nat) (s : State),
      r + rem = DBKZ_K →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_d_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < DBKZ_K, getS s (dlay.dAddr (a + t)) FP_L_W = D (a + t)) →
      (∀ t < r, getS s (dlay.dualDAddr t) FP_L_W = fpDualD D a t) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (16 + rem * cyDualSetupD) (16 + rem * cyDualSetupD) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ds_done) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
          addr = dlay.db + 40 ∨ InRange addr dlay.dualDBase (dlay.dualDBase + DBKZ_K * (8 * FP_L_W))) ∧
        (∀ t < DBKZ_K, getS sf (dlay.dualDAddr t) FP_L_W = fpDualD D a t) := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by unfold FP_N; decide
  have hLW_pos : 0 < FP_L_W := by unfold FP_L_W; decide
  have hdb_lt := dlay.dbHdr_ok.lt_pow64
  have hdb3_rd := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb10_rd := dlay.dbHdr_ok.toRead.word (show 10 < 24 by decide)
  have hslot0_2 := dlay.slot_ok (idx := 0) (w := 2) (by omega)
  have hslot4_2 := dlay.slot_ok (idx := 4) (w := 2) (by omega)
  have hslot6_2 := dlay.slot_ok (idx := 6) (w := 2) (by omega)
  have hslot11_2 := dlay.slot_ok (idx := 11) (w := 2) (by omega)
  have hslot0_sh : BufOk regions (dlay.slot 0 + 8 * FP_P_WORDS) FP_L_W true :=
    hslot0_2.sub (off := FP_P_WORDS) (n := FP_L_W) (by have := harith.hPW_gap; omega)
  have hslot4_1 : BufOk regions (dlay.slot 4) FP_L_W false :=
    (hslot4_2.sub (off := 0) (n := FP_L_W) (by omega)).toRead
  have hrr_ok : BufOk regions (dlay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true := by
    have h := hslot6_2.sub (off := 0) (n := FP_L_W + 1) (by omega)
    simpa [FPLayout.slot] using h
  have hsc_ok : BufOk regions (dlay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true := by
    simpa [FPLayout.slot] using hslot11_2
  intro rem
  induction rem with
  | zero =>
    intro r s hr_eq hpc hregs _ _ hr_w _ hDD
    have hrK : r = DBKZ_K := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2257)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2257 dec_2258 dec_2259 dec_2260 dec_2261 dec_2262 dec_2263 dec_2264 dec_2265 dec_2266
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2267) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2267
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 2268) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2268 (by decide) (by decide) harith.hK_lt
    have hge_true : ¬ BitVec.slt (s3.getReg .x7) (s3.getReg .x28) := by
      rw [hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1, hr_w, hrK, hx28_3,
          bv64_slt_of_nat_lt63_ds (by unfold DBKZ_K; decide) (by unfold DBKZ_K; decide)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2269) (target := lbl_ds_done)
      (by omega) hpc3 dec_2269 (Or.inl ⟨hge_true, pc_branch_fwd (off := 304) (by decide) (by simp [lbl_ds_done])⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne_r.2.2.2).trans ((hr2 reg hne_r.2.2.1).trans
        (hr1 reg hne_r.1 hne_r.2.1)))) hregs
    exact ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega), hpc4, hregs4, MemExcept.of_mem_eq hm4_s _,
      fun t ht => by rw [getS_of_mem_eq hm4_s]; exact hDD t (by omega)⟩
  | succ rem ih =>
    intro r s hr_eq hpc hregs hptrs ha_w hr_w hD hDD
    have hrK : r < DBKZ_K := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2257)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2257 dec_2258 dec_2259 dec_2260 dec_2261 dec_2262 dec_2263 dec_2264 dec_2265 dec_2266
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2267) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2267
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 2268) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2268 (by decide) (by decide) harith.hK_lt
    have hlt_true : BitVec.slt (s3.getReg .x7) (s3.getReg .x28) = true := by
      rw [hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1, hr_w, hx28_3,
          bv64_slt_of_nat_lt63_ds (by omega) (by unfold DBKZ_K; decide)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2269) (target := 2270)
      (by omega) hpc3 dec_2269 (Or.inr ⟨hlt_true, rfl⟩)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne_r.2.2.2).trans ((hr2 reg hne_r.2.2.1).trans
        (hr1 reg hne_r.1 hne_r.2.1)))) hregs
    -- 2270..2272: bi_zero(slot 0, 2 * FP_L_W)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_mv_bv_ex (idx := 2270) (by omega) hpc4 dec_2270
      hregs4.hx22 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_slli1_nat_ex (idx := 2271) (by omega) hpc5 dec_2271
      ((hr5 .x9 (by decide)).trans hregs4.hx9) (by have := harith.hLW_lt; omega) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (idx := 2272) (target := lbl_bi_zero)
      (by omega) hpc6 dec_2272 (pc_jal_bwd (off := 2088428) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg hne_r.1).trans ((hr6 reg hne_r.2.2).trans (hr5 reg hne_r.2.1))) hregs4
    obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero (ret := 2273)
      (dst := dlay.slot 0) (L := 2 * FP_L_W) hslot0_2 (by have := harith.hLW_lt; omega) (by omega)
      hpc7 hx1_7 ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_5)))
      ((hr7 .x11 (by decide)).trans hx11_6)
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_leaf hreg8 hregs7
    have hmem_s_8 : MemExcept s s8 (EnumScratchMod dlay.toEnumLayout) :=
      ((MemExcept.of_mem_eq hm7_s _).trans (MemExcept.of_memOnlyIn_range hmem8)).mono fun addr h =>
        Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp [FPLayout.slot] at h ⊢; omega)))
    -- 2273..2290: bi_copy(slot 0 + 8*FP_P_WORDS, dAddr (a + 15), FP_L_W)
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_calc_db_ex (dlay := dlay) (idx := 2273)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc8 hregs8
      dec_2273 dec_2274 dec_2275 dec_2276 dec_2277 dec_2278 dec_2279 dec_2280 dec_2281 dec_2282
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (idx := 2283) (addr := dlay.db + 24)
      (by omega) hpc9 dec_2283
      (by rw [hx5_9, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hdb3_rd.1 hdb3_rd.2.1 hdb3_rd.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_addi_nat_ex (idx := 2284) (off := DBKZ_K - 1)
      (by omega) hpc10 dec_2284
      (by rw [hx29_10, rdW_of_mem_eq hm9, hmem_s_8 _ (by omega) (enumScratch_disj_db dlay (by omega)), ha_w])
      (by decide) (by decide) (by have := harith.hK_lt; omega)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_mul_nat_ex (idx := 2285) (by omega) hpc11 dec_2285
      hx29_11
      (by rw [hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide) (by decide), hregs8.hx18]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_add_nat_ex (idx := 2286) (by omega) hpc12 dec_2286
      (by rw [hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hr9 .x23 (by decide) (by decide), hregs8.hx23])
      hx29_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_mv_bv_ex (idx := 2287) (by omega) hpc13 dec_2287
      (by rw [hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide),
              hr9 .x22 (by decide) (by decide), hregs8.hx22]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_addi_nat_ex (idx := 2288) (off := 8 * FP_P_WORDS)
      (by omega) hpc14 dec_2288 hx10_14 (by decide) (by decide) harith.hPW_lt
    obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_mv_bv_ex (idx := 2289) (by omega) hpc15 dec_2289
      (by rw [hr15 .x9 (by decide), hr14 .x9 (by decide), hr13 .x9 (by decide), hr12 .x9 (by decide),
              hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide) (by decide), hregs8.hx9]) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2290) (target := lbl_bi_copy)
      (by omega) hpc16 dec_2290 (pc_jal_bwd (off := 2088388) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hm17_8 : s17.mem = s8.mem :=
      hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))))))
    have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 reg hne_r.1).trans ((hr16 reg hne_r.2.2.2.2.2.1).trans ((hr15 reg hne_r.2.2.2.1).trans
        ((hr14 reg hne_r.2.2.2.1).trans ((hr13 reg hne_r.2.2.2.2.1).trans ((hr12 reg hne_r.2.2.2.2.2.2).trans
          ((hr11 reg hne_r.2.2.2.2.2.2).trans ((hr10 reg hne_r.2.2.2.2.2.2).trans
            (hr9 reg hne_r.2.1 hne_r.2.2.1))))))))) hregs8
    have hd_last_ok := dlay.dAddr_ok (j := a + (DBKZ_K - 1)) (by omega)
    have hsh_lt_d : dlay.slot 0 + 8 * FP_P_WORDS + 8 * FP_L_W ≤ dlay.dAddr (a + (DBKZ_K - 1)) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb]
      have := harith.hPW_gap; omega
    obtain ⟨s18, r18, hpc18, hreg18, hmem18, _, hcp18_s⟩ := run_bi_copy (ret := 2291)
      hslot0_sh hd_last_ok.toRead (Or.inr (Or.inl hsh_lt_d))
      (by have := harith.hLW_lt; omega) (by omega) hpc17 hx1_17
      ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_15)))
      ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_13)))))
      ((hr17 .x12 (by decide)).trans hx12_16)
    have hregs18 : FPRegs dlay.toFPLayout s18 := FPRegs.of_leaf hreg18 hregs17
    have hd_last_17 : getS s17 (dlay.dAddr (a + (DBKZ_K - 1))) FP_L_W = D (a + (DBKZ_K - 1)) := by
      rw [getS_of_mem_eq hm17_8]
      exact (getS_congr fun l hl => hmem_s_8 _ (by
        have := (hd_last_ok.word hl).1; unfold MEMORY_BYTES at this; omega)
        (enumScratch_disj_d dlay (by omega) hl)).trans (hD (DBKZ_K - 1) (by omega))
    have hsl0_18 : getS s18 (dlay.slot 0) (2 * FP_L_W) = D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P := by
      have h1 := getS_zero_copy_shift (s1 := s17) (s2 := s18) (dst := dlay.slot 0)
        (src := dlay.dAddr (a + (DBKZ_K - 1))) (sh := FP_P_WORDS) (L := FP_L_W)
        hLW_pos (by have := harith.hPW_gap; omega) hslot0_2.lt_pow64
        (by rw [getU_congr fun l _ => rdW_of_mem_eq hm17_8 _, hz8]) hmem18 hcp18_s
        (by rw [hd_last_17]; exact harith.hD_pos (DBKZ_K - 1) (by omega))
        (by rw [hd_last_17, ← harith.hP_eq]; exact harith.hD_last_sh)
      rwa [hd_last_17, ← harith.hP_eq] at h1
    have hmem_s_18 : MemExcept s s18 (EnumScratchMod dlay.toEnumLayout) :=
      hmem_s_8.trans (((MemExcept.of_mem_eq hm17_8 _).trans (MemExcept.of_memOnlyIn_range hmem18)).mono fun addr h =>
        Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot] at h ⊢; have := harith.hPW_gap; omega))))
    -- 2291..2311: bi_fdiv_pos(slot 4, slot 0, dAddr (a + (15 - r)))
    obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_calc_db_ex (dlay := dlay) (idx := 2291)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc18 hregs18
      dec_2291 dec_2292 dec_2293 dec_2294 dec_2295 dec_2296 dec_2297 dec_2298 dec_2299 dec_2300
    obtain ⟨s20, r20, hpc20, hm20, hx29_20, hr20⟩ := step_ld_ex (idx := 2301) (addr := dlay.db + 24)
      (by omega) hpc19 dec_2301
      (by rw [hx5_19, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hdb3_rd.1 hdb3_rd.2.1 hdb3_rd.2.2 (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_ld_ex (idx := 2302) (addr := dlay.db + 40)
      (by omega) hpc20 dec_2302
      (by rw [hr20 .x5 (by decide), hx5_19, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx29_22, hr22⟩ := step_addi_nat_ex (idx := 2303) (off := DBKZ_K - 1)
      (by omega) hpc21 dec_2303
      (by rw [hr21 .x29 (by decide), hx29_20, rdW_of_mem_eq hm19, hmem_s_18 _ (by omega) (enumScratch_disj_db dlay (by omega)), ha_w])
      (by decide) (by decide) (by have := harith.hK_lt; omega)
    obtain ⟨s23, r23, hpc23, hm23, hx29_23, hr23⟩ := step_sub_nat_ex (idx := 2304) (by omega) hpc22 dec_2304
      hx29_22
      (by rw [hr22 .x7 (by decide), hx7_21, rdW_of_mem_eq (hm20.trans hm19),
              hmem_s_18 _ (by omega) (enumScratch_disj_db dlay (by omega)), hr_w])
      (by omega) (by omega) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx29_24, hr24⟩ := step_mul_nat_ex (idx := 2305) (by omega) hpc23 dec_2305
      hx29_23
      (by rw [hr23 .x18 (by decide), hr22 .x18 (by decide), hr21 .x18 (by decide), hr20 .x18 (by decide),
              hr19 .x18 (by decide) (by decide), hregs18.hx18]) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_add_nat_ex (idx := 2306) (by omega) hpc24 dec_2306
      (by rw [hr24 .x23 (by decide), hr23 .x23 (by decide), hr22 .x23 (by decide), hr21 .x23 (by decide),
              hr20 .x23 (by decide), hr19 .x23 (by decide) (by decide), hregs18.hx23])
      hx29_24 (by decide)
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x12 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 reg hne_r.2.2.2.1).trans ((hr24 reg hne_r.2.2.2.2).trans ((hr23 reg hne_r.2.2.2.2).trans
        ((hr22 reg hne_r.2.2.2.2).trans ((hr21 reg hne_r.2.2.1).trans ((hr20 reg hne_r.2.2.2.2).trans
          (hr19 reg hne_r.1 hne_r.2.1))))))) hregs18
    obtain ⟨s26, r26, hpc26, hm26, hx10_26, hr26⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2307) (slot := 4)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc25 hregs25.hx18 hregs25.hx22
      dec_2307 dec_2308 dec_2309
    obtain ⟨s27, r27, hpc27, hm27, hx11_27, hr27⟩ := step_mv_bv_ex (idx := 2310) (by omega) hpc26 dec_2310
      ((hr26 .x22 (by decide)).trans hregs25.hx22) (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx1_28, hr28⟩ := step_jal_ex (idx := 2311) (target := lbl_bi_fdiv_pos)
      (by omega) hpc27 dec_2311 (pc_jal_bwd (off := 2089952) (by decide) (by decide) (by omega) (by simp [lbl_bi_fdiv_pos])) (by decide)
    have hm28_18 : s28.mem = s18.mem :=
      hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans hm19))))))))
    have hregs28 : FPRegs dlay.toFPLayout s28 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr28 reg hne_r.1).trans ((hr27 reg hne_r.2.2).trans (hr26 reg hne_r.2.1))) hregs25
    have hd_cur_ok := dlay.dAddr_ok (j := a + (DBKZ_K - 1 - r)) (by omega)
    have hd_cur_ge : dlay.tb + 21 * (8 * FP_L_W) ≤ dlay.dAddr (a + (DBKZ_K - 1 - r)) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    have hd_cur_val : getS s28 (dlay.dAddr (a + (DBKZ_K - 1 - r))) FP_L_W = D (a + (DBKZ_K - 1 - r)) := by
      rw [getS_of_mem_eq hm28_18]
      exact (getS_congr fun l hl => hmem_s_18 _ (by
        have := (hd_cur_ok.word hl).1; unfold MEMORY_BYTES at this; omega)
        (enumScratch_disj_d dlay (by omega) hl)).trans (hD (DBKZ_K - 1 - r) (by omega))
    have hsl0_28 : getS s28 (dlay.slot 0) (2 * FP_L_W) = D (a + (DBKZ_K - 1)) * (2 : Int) ^ FP_P := by
      rw [getS_of_mem_eq hm28_18, hsl0_18]
    obtain ⟨s29, r29, hpc29, hreg29, hmem29, hdiv_lo, hdiv_hi⟩ := run_bi_fdiv_pos (ret := 2312)
      (pq := dlay.slot 4) (pa := dlay.slot 0) (pb := dlay.dAddr (a + (DBKZ_K - 1 - r)))
      (L := FP_L_W) (sb := dlay.sb) (tb := dlay.tb)
      hslot4_2 hslot0_2.toRead hd_cur_ok.toRead hrr_ok hsc_ok dlay.hdr_ok
      hLW_pos harith.hLW_lt (by omega)
      (Or.inl (by simp [FPLayout.slot]; omega))
      (Or.inr (by simp [FPLayout.slot]; omega))
      (Or.inl (by simp [FPLayout.slot] at hd_cur_ge ⊢; omega))
      (Or.inr (by simp [FPLayout.slot]; omega))
      (Or.inl (by omega))
      (Or.inr (by simp [FPLayout.slot]; omega))
      (Or.inr (by omega))
      (Or.inr (by simp [FPLayout.slot]; omega))
      (Or.inl (by omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb] at hd_cur_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (by rw [hd_cur_val]; exact harith.hD_pos (DBKZ_K - 1 - r) (by omega))
      (by rw [hsl0_28]; have := harith.hD_pos (DBKZ_K - 1) (by omega); have : (0 : Int) < 2 ^ FP_P := by positivity
          have : (0 : Int) < 2 ^ (64 * (2 * FP_L_W) - 1) := by positivity
          nlinarith)
      hpc28 hx1_28
      ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans hx10_26))
      ((hr28 .x11 (by decide)).trans (by simpa [FPLayout.slot] using hx11_27))
      ((hr28 .x12 (by decide)).trans ((hr27 .x12 (by decide)).trans ((hr26 .x12 (by decide)).trans
        (by rw [show a + (DBKZ_K - 1) - r = a + (DBKZ_K - 1 - r) by omega] at hx12_25; simpa [FPLayout.dAddr] using hx12_25))))
      hregs28.hx9 hregs28.hx18 hregs28.hx21 hregs28.hx22
    have hregs29 : FPRegs dlay.toFPLayout s29 := FPRegs.of_calleeSaved hreg29 hregs28
    have hq_29 : getS s29 (dlay.slot 4) (2 * FP_L_W) = fpDualD D a r := by
      rw [hd_cur_val, hsl0_28] at hdiv_lo hdiv_hi
      exact (int_ediv_eq_of_bounds (harith.hD_pos (DBKZ_K - 1 - r) (by omega)) hdiv_lo hdiv_hi).symm
    have hmem_s_29 : MemExcept s s29 (EnumScratchMod dlay.toEnumLayout) :=
      hmem_s_18.trans (((MemExcept.of_mem_eq hm28_18 _).trans hmem29).mono fun _ h => cdivMod_to_enumScratch_ds dlay h)
    -- 2312..2330: bi_copy(dualDAddr r, slot 4, FP_L_W)
    obtain ⟨s30, r30, hpc30, hm30, hx5_30, hr30⟩ := step_calc_db_ex (dlay := dlay) (idx := 2312)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc29 hregs29
      dec_2312 dec_2313 dec_2314 dec_2315 dec_2316 dec_2317 dec_2318 dec_2319 dec_2320 dec_2321
    obtain ⟨s31, r31, hpc31, hm31, hx7_31, hr31⟩ := step_ld_ex (idx := 2322) (addr := dlay.db + 40)
      (by omega) hpc30 dec_2322
      (by rw [hx5_30, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s32, r32, hpc32, hm32, hx7_32, hr32⟩ := step_mul_nat_ex (idx := 2323) (by omega) hpc31 dec_2323
      (by rw [hx7_31, rdW_of_mem_eq hm30, hmem_s_29 _ (by omega) (enumScratch_disj_db dlay (by omega)), hr_w])
      ((hr31 .x18 (by decide)).trans ((hr30 .x18 (by decide) (by decide)).trans hregs29.hx18)) (by decide)
    obtain ⟨s33, r33, hpc33, hm33, hx10_33, hr33⟩ := step_ld_ex (idx := 2324) (addr := dlay.db + 80)
      (by omega) hpc32 dec_2324
      (by rw [hr32 .x5 (by decide), hr31 .x5 (by decide), hx5_30,
              show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hdb10_rd.1 hdb10_rd.2.1 hdb10_rd.2.2 (by decide)
    obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_add_nat_ex (idx := 2325) (by omega) hpc33 dec_2325
      (by rw [hx10_33, rdW_of_mem_eq (hm32.trans (hm31.trans hm30)),
              hmem_s_29 _ (by omega) (enumScratch_disj_db dlay (by omega)), hptrs.hpdd])
      ((hr33 .x7 (by decide)).trans hx7_32) (by decide)
    have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr34 reg hne_r.2.2.2).trans ((hr33 reg hne_r.2.2.2).trans ((hr32 reg hne_r.2.2.1).trans
        ((hr31 reg hne_r.2.2.1).trans (hr30 reg hne_r.1 hne_r.2.1))))) hregs29
    obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2326) (slot := 4)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc34 hregs34.hx18 hregs34.hx22
      dec_2326 dec_2327 dec_2328
    obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_mv_bv_ex (idx := 2329) (by omega) hpc35 dec_2329
      ((hr35 .x9 (by decide)).trans hregs34.hx9) (by decide)
    obtain ⟨s37, r37, hpc37, hm37, hx1_37, hr37⟩ := step_jal_ex (idx := 2330) (target := lbl_bi_copy)
      (by omega) hpc36 dec_2330 (pc_jal_bwd (off := 2088228) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hm37_29 : s37.mem = s29.mem :=
      hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans (hm31.trans hm30))))))
    have hregs37 : FPRegs dlay.toFPLayout s37 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr37 reg hne_r.1).trans ((hr36 reg hne_r.2.2).trans (hr35 reg hne_r.2.1))) hregs34
    have hdd_ok := dlay.dualDAddr_ok hkK hrK
    have hdisj_dd_sl : dlay.slot 4 + 8 * FP_L_W ≤ dlay.dualDAddr r := by
      have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
      simp only [DBKZLayout.dualDAddr, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
        DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
        dbkzDualMuWords, DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb,
        FPLayout.slot, FPLayout.tb] at he hs ⊢
      omega
    obtain ⟨s38, r38, hpc38, hreg38, hmem38, _, hcp38_s⟩ := run_bi_copy (ret := 2331)
      hdd_ok hslot4_1 (Or.inr (Or.inr hdisj_dd_sl))
      (by have := harith.hLW_lt; omega) (by omega) hpc37 hx1_37
      ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans
        (by simpa [DBKZLayout.dualDAddr] using hx10_34))))
      ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans hx11_35))
      ((hr37 .x12 (by decide)).trans hx12_36)
    have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_leaf hreg38 hregs37
    have hdd_written : getS s38 (dlay.dualDAddr r) FP_L_W = fpDualD D a r := by
      rw [hcp38_s, getS_of_mem_eq hm37_29]
      have hnn : 0 ≤ fpDualD D a r := by
        unfold fpDualD
        exact Int.ediv_nonneg (mul_nonneg (harith.hD_pos (DBKZ_K - 1) (by omega)).le (by positivity))
          (harith.hD_pos (DBKZ_K - 1 - r) (by omega)).le
      have hfit := harith.hDualD_fit r hrK
      have htr := getS_trunc_eq (s := s29) (s' := s29) (dst := dlay.slot 4) (src := dlay.slot 4)
        (Ls := 2 * FP_L_W) (Ld := FP_L_W) hLW_pos (by omega) (fun _ _ => rfl)
        (by rw [hq_29]; have : (0 : Int) < 2 ^ (64 * FP_L_W - 1) := (by positivity); omega)
        (by rw [hq_29]; exact hfit)
      rw [htr, hq_29]
    -- 2331..2344: calc_db, db+40 := r + 1, J ds_d_lp
    obtain ⟨s39, r39, hpc39, hm39, hx5_39, hr39⟩ := step_calc_db_ex (dlay := dlay) (idx := 2331)
      (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc38 hregs38
      dec_2331 dec_2332 dec_2333 dec_2334 dec_2335 dec_2336 dec_2337 dec_2338 dec_2339 dec_2340
    obtain ⟨s40, r40, hpc40, hm40, hx7_40, hr40⟩ := step_ld_ex (idx := 2341) (addr := dlay.db + 40)
      (by omega) hpc39 dec_2341
      (by rw [hx5_39, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hr_38 : rdW s38 (dlay.db + 40) = BitVec.ofNat 64 r := by
      have h1 : rdW s38 (dlay.db + 40) = rdW s37 (dlay.db + 40) :=
        hmem38.rdW_eq (by omega) (Or.inl (by
          simp only [DBKZLayout.dualDAddr, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
            DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
            dbkzDualMuWords, DBKZLayout.uBase]; omega))
      rw [h1, rdW_of_mem_eq hm37_29, hmem_s_29 _ (by omega) (enumScratch_disj_db dlay (by omega)), hr_w]
    obtain ⟨s41, r41, hpc41, hm41, hx7_41, hr41⟩ := step_addi_nat_ex (idx := 2342) (off := 1)
      (by omega) hpc40 dec_2342 (by rw [hx7_40, rdW_of_mem_eq hm39, hr_38]) (by decide) rfl (by decide)
    obtain ⟨s42, r42, hpc42, hsd42_eq, hsd42_ne, hr42⟩ := step_sd_ex (idx := 2343) (addr := dlay.db + 40)
      (by omega) hpc41 dec_2343
      (by rw [hr41 .x5 (by decide), hr40 .x5 (by decide), hx5_39,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s43, r43, hpc43, hm43, hr43⟩ := step_j_ex (idx := 2344) (target := lbl_ds_d_lp)
      (by omega) hpc42 dec_2344 (pc_jal_bwd (off := 2096804) (by decide) (by decide) (by omega) (by simp [lbl_ds_d_lp]))
    have r_iter : GuardedRunsLe regions s s43 cyDualSetupD cyDualSetupD := by
      have r_a : GuardedRunsLe regions s s8 (19 + (3 + 6 * (2 * FP_L_W))) (19 + (3 + 6 * (2 * FP_L_W))) :=
        (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).mono (by omega) (by omega)
      have r_b : GuardedRunsLe regions s8 s18 (22 + (3 + 8 * FP_L_W)) (22 + (3 + 8 * FP_L_W)) :=
        (((((((((r9.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
          (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
          (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo r18).mono (by omega) (by omega)
      have r_c : GuardedRunsLe regions s18 s29 (28 + (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)))
          (28 + (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W))) :=
        ((((((((((r19.thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
          (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26).thenDo
          (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo r29).mono (by omega) (by omega)
      have r_d : GuardedRunsLe regions s29 s43 (43 + (3 + 8 * FP_L_W)) (43 + (3 + 8 * FP_L_W)) :=
        (((((((((((((r30.thenDo (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo
          (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo r35).thenDo
          (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo r38).thenDo r39).thenDo
          (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo
          (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).mono (by omega) (by omega)
      exact (((r_a.thenDo r_b).thenDo r_c).thenDo r_d).mono (by unfold cyDualSetupD; omega) (by unfold cyDualSetupD; omega)
    have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr43 reg).trans ((hr42 reg).trans ((hr41 reg hne_r.2.2).trans ((hr40 reg hne_r.2.2).trans
        (hr39 reg hne_r.1 hne_r.2.1))))) hregs38
    have hmem_29_43 : MemExcept s29 s43 (fun addr =>
        InRange addr (dlay.dualDAddr r) (dlay.dualDAddr r + 8 * FP_L_W) ∨ addr = dlay.db + 40) :=
      (((MemExcept.of_mem_eq hm37_29 _).trans (MemExcept.of_memOnlyIn_range hmem38)).mono fun _ h => Or.inl h).trans
        (fun addr ha hne => by
          rw [rdW_of_mem_eq hm43, hsd42_ne addr ha (fun heq => hne (Or.inr heq)),
              rdW_of_mem_eq (hm41.trans (hm40.trans hm39))])
    have hmem_s_43 : MemExcept s s43 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
        addr = dlay.db + 40 ∨ InRange addr dlay.dualDBase (dlay.dualDBase + DBKZ_K * (8 * FP_L_W))) :=
      (hmem_s_29.mono fun _ h => Or.inl h).trans (hmem_29_43.mono fun addr h => by
        rcases h with h | h
        · refine Or.inr (Or.inr ?_)
          unfold InRange at h ⊢; simp only [DBKZLayout.dualDAddr] at h
          have hmul : (r + 1) * (8 * FP_L_W) ≤ DBKZ_K * (8 * FP_L_W) := Nat.mul_le_mul_right _ hrK
          have hring : (r + 1) * (8 * FP_L_W) = r * (8 * FP_L_W) + 8 * FP_L_W := by ring
          omega
        · exact Or.inr (Or.inl h))
    have hdb_disj43 : ∀ off, off ≠ 40 → off < 192 →
        ¬ (EnumScratchMod dlay.toEnumLayout (dlay.db + off) ∨
           dlay.db + off = dlay.db + 40 ∨
           InRange (dlay.db + off) dlay.dualDBase (dlay.dualDBase + DBKZ_K * (8 * FP_L_W))) := fun off hne hlt => by
      rintro (h | h | h)
      · exact enumScratch_disj_db dlay hlt h
      · omega
      · unfold InRange at h
        simp only [DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
          DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
          dbkzDualMuWords, DBKZLayout.uBase] at h
        omega
    have hptrs43 : DBKZPtrs dlay s43 := {
      hpu := (hmem_s_43 _ (by omega) (hdb_disj43 64 (by omega) (by omega))).trans hptrs.hpu,
      hpdsb := (hmem_s_43 _ (by omega) (hdb_disj43 72 (by omega) (by omega))).trans hptrs.hpdsb,
      hpdd := (hmem_s_43 _ (by omega) (hdb_disj43 80 (by omega) (by omega))).trans hptrs.hpdd,
      hpdmu := (hmem_s_43 _ (by omega) (hdb_disj43 88 (by omega) (by omega))).trans hptrs.hpdmu,
      hpdeb := (hmem_s_43 _ (by omega) (hdb_disj43 96 (by omega) (by omega))).trans hptrs.hpdeb,
      hpeb0 := (hmem_s_43 _ (by omega) (hdb_disj43 104 (by omega) (by omega))).trans hptrs.hpeb0,
      hs0 := (hmem_s_43 _ (by omega) (hdb_disj43 112 (by omega) (by omega))).trans hptrs.hs0,
      hs3 := (hmem_s_43 _ (by omega) (hdb_disj43 120 (by omega) (by omega))).trans hptrs.hs3,
      hs4 := (hmem_s_43 _ (by omega) (hdb_disj43 128 (by omega) (by omega))).trans hptrs.hs4,
      hs5 := (hmem_s_43 _ (by omega) (hdb_disj43 136 (by omega) (by omega))).trans hptrs.hs5,
      hs6 := (hmem_s_43 _ (by omega) (hdb_disj43 144 (by omega) (by omega))).trans hptrs.hs6,
      hs7 := (hmem_s_43 _ (by omega) (hdb_disj43 152 (by omega) (by omega))).trans hptrs.hs7,
      hs8 := (hmem_s_43 _ (by omega) (hdb_disj43 160 (by omega) (by omega))).trans hptrs.hs8,
      hs9 := (hmem_s_43 _ (by omega) (hdb_disj43 168 (by omega) (by omega))).trans hptrs.hs9,
      hs10 := (hmem_s_43 _ (by omega) (hdb_disj43 176 (by omega) (by omega))).trans hptrs.hs10,
      hs11 := (hmem_s_43 _ (by omega) (hdb_disj43 184 (by omega) (by omega))).trans hptrs.hs11
    }
    have hD43 : ∀ t < DBKZ_K, getS s43 (dlay.dAddr (a + t)) FP_L_W = D (a + t) := fun t ht =>
      (getS_congr fun l hl => hmem_s_43 _ (by
        have := ((dlay.dAddr_ok (by omega : a + t < k)).word hl).1; unfold MEMORY_BYTES at this; omega) (by
          have hlt_db : dlay.dAddr (a + t) + 8 * l < dlay.db := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have h1 : (a + t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            have hring : (a + t + 1) * (8 * FP_L_W) = (a + t) * (8 * FP_L_W) + 8 * FP_L_W := by ring
            simp only [FPLayout.dAddr, FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase,
              FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢; omega
          rintro (h | h | h)
          · exact enumScratch_disj_d dlay (by omega) hl h
          · omega
          · unfold InRange at h
            simp only [DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
              DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
              dbkzDualMuWords, DBKZLayout.uBase] at h; omega)).trans (hD t ht)
    have hDD43 : ∀ t < r + 1, getS s43 (dlay.dualDAddr t) FP_L_W = fpDualD D a t := fun t ht => by
      by_cases htr : t = r
      · rw [htr]
        refine (getS_congr fun l hl => ?_).trans hdd_written
        rw [rdW_of_mem_eq hm43, hsd42_ne _ (by
          have := (hdd_ok.word hl).1; unfold MEMORY_BYTES at this; omega) (by
            simp only [DBKZLayout.dualDAddr, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
              DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
              dbkzDualMuWords, DBKZLayout.uBase]; omega),
          rdW_of_mem_eq (hm41.trans (hm40.trans hm39))]
      · refine (getS_congr fun l hl => (hmem_29_43 _ (by
          have := ((dlay.dualDAddr_ok hkK (by omega : t < DBKZ_K)).word hl).1; unfold MEMORY_BYTES at this; omega) (by
            rintro (h | h)
            · unfold InRange at h; simp only [DBKZLayout.dualDAddr] at h
              have hmul : (t + 1) * (8 * FP_L_W) ≤ r * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
              have hring : (t + 1) * (8 * FP_L_W) = t * (8 * FP_L_W) + 8 * FP_L_W := by ring
              omega
            · simp only [DBKZLayout.dualDAddr, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
                DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
                dbkzDualMuWords, DBKZLayout.uBase] at h; omega)).trans
          (hmem_s_29 _ (by
            have := ((dlay.dualDAddr_ok hkK (by omega : t < DBKZ_K)).word hl).1; unfold MEMORY_BYTES at this; omega)
            (enumScratch_disj_dual dlay (by
              simp only [DBKZLayout.dualDAddr, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
                DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
                dbkzDualMuWords, DBKZLayout.uBase]; omega)))).trans (hDD t (by omega))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hDDf⟩ := ih (r + 1) s43 (by omega) hpc43 hregs43 hptrs43
      ((hmem_s_43 _ (by omega) (hdb_disj43 24 (by omega) (by omega))).trans ha_w)
      (by rw [rdW_of_mem_eq hm43, hsd42_eq, hx7_41]) hD43 hDD43
    have hcy_d : (rem + 1) * cyDualSetupD = rem * cyDualSetupD + cyDualSetupD := by ring
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem_s_43.trans hmemf, hDDf⟩

-- =====================================================================
-- 8. Top-Level Theorem: `run_fp_dual_setup` (PC `2016..2356`)
-- =====================================================================

set_option maxHeartbeats 800000 in
theorem run_fp_dual_setup {regions : MemoryRegions} {k inL outL a ret : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (MU : Nat → Nat → Int) (D : Nat → Int)
    (haK : a + DBKZ_K ≤ k) (harith : DualSetupArithOk MU D a)
    (hret : 4096 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_dual_setup))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : DBKZPtrs dlay s)
    (hMU : ∀ u v, u < DBKZ_K → v < u → getS s (dlay.muAddr (a + u) (a + v)) FP_L_MU = MU (a + u) (a + v))
    (hD : ∀ t < DBKZ_K, getS s (dlay.dAddr (a + t)) FP_L_W = D (a + t)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf cyDualSetup cyDualSetup ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (DualSetupMod dlay) ∧
      (∀ m < DBKZ_K, ∀ t < m, getS sf (dlay.dualMuAddr m t) FP_L_MU = fpDualMU MU a m t) ∧
      (∀ r < DBKZ_K, getS sf (dlay.dualDAddr r) FP_L_W = fpDualD D a r) := by
  have hkN := dlay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by unfold FP_N; decide
  have hdb_lt := dlay.dbHdr_ok.lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 24 by decide)
  have hdb0_rd := dlay.dbHdr_ok.toRead.word (show 0 < 24 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  -- 2016..2029: prologue
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2016)
    (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc hregs
    dec_2016 dec_2017 dec_2018 dec_2019 dec_2020 dec_2021 dec_2022 dec_2023 dec_2024 dec_2025
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2026) (addr := dlay.db)
    (by omega) hpc1 dec_2026 (by rw [hx5_1, sext12_zero, BitVec.add_zero]) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 2027) (addr := dlay.db + 24)
    (by omega) hpc2 dec_2027
    (by rw [hr2 .x5, hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hdb3.1 hdb3.2.1 hdb3.2.2
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_li_nat_ex (idx := 2028) (rd_nat := 1)
    (by omega) hpc3 dec_2028 (by decide) rfl (by decide)
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2029) (addr := dlay.db + 40)
    (by omega) hpc4 dec_2029
    (by rw [hr4 .x5 (by decide), hr3 .x5, hr2 .x5, hx5_1,
            show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    hdb5.1 hdb5.2.1 hdb5.2.2
  have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 reg).trans ((hr4 reg hne_r.2).trans ((hr3 reg).trans ((hr2 reg).trans
      (hr1 reg hne_r.1 hne_r.2))))) hregs
  have hmem_s_5 : MemExcept s s5 (fun addr => addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) :=
    fun addr ha hdisj => by
      have h1 : addr ≠ dlay.db := fun h => hdisj (Or.inl h)
      have h2 : ¬ InRange addr (dlay.db + 24) (dlay.db + 64) := fun h => hdisj (Or.inr h)
      unfold InRange at h2
      rw [hsd5_ne addr ha (by omega), rdW_of_mem_eq hm4, hsd3_ne addr ha (by omega),
          hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  have hptrs5 : DBKZPtrs dlay s5 := {
    hpu := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_5 _ (by omega) (by unfold InRange; omega)).trans hptrs.hs11
  }
  have hra_5 : rdW s5 dlay.db = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hsd5_ne _ (by omega) (by omega), rdW_of_mem_eq hm4, hsd3_ne _ (by omega) (by omega),
        hsd2_eq, hr1 .x1 (by decide) (by decide), hra]
  have ha_5 : rdW s5 (dlay.db + 24) = BitVec.ofNat 64 a := by
    rw [hsd5_ne _ (by omega) (by omega), rdW_of_mem_eq hm4, hsd3_eq, hr2 .x10, hr1 .x10 (by decide) (by decide), hx10]
  -- Call ds_i_loop
  obtain ⟨s6, r6, hpc6, hregs6, hmem6, hdmu6⟩ := ds_i_loop dlay hkK MU D haK harith
    (DBKZ_K - 1) 1 s5 le_rfl (by have := dlay.hK2; omega) hpc5 hregs5 hptrs5 ha_5
    (by rw [hsd5_eq, hx6_4])
    (fun u v hu hv => (getS_congr fun l hl => hmem_s_5 _ (by
        have := ((dlay.muAddr_ok (by omega : a + u < k) (by omega : a + v < a + u)).word hl).1
        unfold MEMORY_BYTES at this; omega) (by
          have := muAddr_lt_db dlay (by omega : a + u < k) (by omega : a + v < a + u) hl
          unfold InRange; omega)).trans (hMU u v hu hv))
    (fun i' hi' j' hj' => by omega)
  -- 2246..2256: ds_d_init (db+40 := 0)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_calc_db_ex (dlay := dlay) (idx := 2246)
    (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc6 hregs6
    dec_2246 dec_2247 dec_2248 dec_2249 dec_2250 dec_2251 dec_2252 dec_2253 dec_2254 dec_2255
  obtain ⟨s8, r8, hpc8, hsd8_eq, hsd8_ne, hr8⟩ := step_sd_ex (idx := 2256) (addr := dlay.db + 40)
    (by omega) hpc7 dec_2256
    (by rw [hx5_7, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    hdb5.1 hdb5.2.1 hdb5.2.2
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 reg).trans (hr7 reg hne_r.1 hne_r.2)) hregs6
  have hmem_5_8 : MemExcept s5 s8 (fun addr => EnumScratchMod dlay.toEnumLayout addr ∨
      InRange addr (dlay.db + 40) (dlay.db + 64) ∨ InRange addr dlay.dualMuBase dlay.dualMuEnd) :=
    hmem6.trans (fun addr ha hne => by
      rw [hsd8_ne addr ha (fun heq => hne (Or.inr (Or.inl (by unfold InRange; omega)))), rdW_of_mem_eq hm7])
  have hdb_disj8 : ∀ off, (off < 40 ∨ (64 ≤ off ∧ off < 192)) →
      ¬ (EnumScratchMod dlay.toEnumLayout (dlay.db + off) ∨
         InRange (dlay.db + off) (dlay.db + 40) (dlay.db + 64) ∨
         InRange (dlay.db + off) dlay.dualMuBase dlay.dualMuEnd) := fun off hoff => by
    rintro (h | h | h)
    · exact enumScratch_disj_db dlay (by omega) h
    · unfold InRange at h; omega
    · unfold InRange at h
      simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
        DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
      omega
  have hptrs8 : DBKZPtrs dlay s8 := {
    hpu := (hmem_5_8 _ (by omega) (hdb_disj8 64 (by omega))).trans hptrs5.hpu,
    hpdsb := (hmem_5_8 _ (by omega) (hdb_disj8 72 (by omega))).trans hptrs5.hpdsb,
    hpdd := (hmem_5_8 _ (by omega) (hdb_disj8 80 (by omega))).trans hptrs5.hpdd,
    hpdmu := (hmem_5_8 _ (by omega) (hdb_disj8 88 (by omega))).trans hptrs5.hpdmu,
    hpdeb := (hmem_5_8 _ (by omega) (hdb_disj8 96 (by omega))).trans hptrs5.hpdeb,
    hpeb0 := (hmem_5_8 _ (by omega) (hdb_disj8 104 (by omega))).trans hptrs5.hpeb0,
    hs0 := (hmem_5_8 _ (by omega) (hdb_disj8 112 (by omega))).trans hptrs5.hs0,
    hs3 := (hmem_5_8 _ (by omega) (hdb_disj8 120 (by omega))).trans hptrs5.hs3,
    hs4 := (hmem_5_8 _ (by omega) (hdb_disj8 128 (by omega))).trans hptrs5.hs4,
    hs5 := (hmem_5_8 _ (by omega) (hdb_disj8 136 (by omega))).trans hptrs5.hs5,
    hs6 := (hmem_5_8 _ (by omega) (hdb_disj8 144 (by omega))).trans hptrs5.hs6,
    hs7 := (hmem_5_8 _ (by omega) (hdb_disj8 152 (by omega))).trans hptrs5.hs7,
    hs8 := (hmem_5_8 _ (by omega) (hdb_disj8 160 (by omega))).trans hptrs5.hs8,
    hs9 := (hmem_5_8 _ (by omega) (hdb_disj8 168 (by omega))).trans hptrs5.hs9,
    hs10 := (hmem_5_8 _ (by omega) (hdb_disj8 176 (by omega))).trans hptrs5.hs10,
    hs11 := (hmem_5_8 _ (by omega) (hdb_disj8 184 (by omega))).trans hptrs5.hs11
  }
  -- Call ds_d_loop
  obtain ⟨s9, r9, hpc9, hregs9, hmem9, hDD9⟩ := ds_d_loop dlay hkK MU D haK harith
    DBKZ_K 0 s8 (by omega) hpc8 hregs8 hptrs8
    ((hmem_5_8 _ (by omega) (hdb_disj8 24 (by omega))).trans ha_5)
    (by rw [hsd8_eq, getReg_x0])
    (fun t ht => (getS_congr fun l hl => (hmem_5_8 _ (by
        have := ((dlay.dAddr_ok (by omega : a + t < k)).word hl).1; unfold MEMORY_BYTES at this; omega) (by
          have hlt_db : dlay.dAddr (a + t) + 8 * l < dlay.db := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have h1 : (a + t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            have hring : (a + t + 1) * (8 * FP_L_W) = (a + t) * (8 * FP_L_W) + 8 * FP_L_W := by ring
            simp only [FPLayout.dAddr, FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase,
              FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢; omega
          rintro (h | h | h)
          · exact enumScratch_disj_d dlay (by omega) hl h
          · unfold InRange at h; omega
          · unfold InRange at h
            simp only [DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase,
              DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase, DBKZLayout.dualTb, DBKZLayout.dualSb,
            DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase, dbkzDualMuWords, DBKZLayout.uBase] at h
            omega)).trans
      (hmem_s_5 _ (by
        have := ((dlay.dAddr_ok (by omega : a + t < k)).word hl).1; unfold MEMORY_BYTES at this; omega) (by
          have hlt_db : dlay.dAddr (a + t) + 8 * l < dlay.db := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have h1 : (a + t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            have hring : (a + t + 1) * (8 * FP_L_W) = (a + t) * (8 * FP_L_W) + 8 * FP_L_W := by ring
            simp only [FPLayout.dAddr, FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase,
              FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢; omega
          unfold InRange; omega))).trans (hD t ht))
    (fun t ht => by omega)
  -- 2345..2356: ds_done (calc_db, ld ra, ret)
  obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_calc_db_ex (dlay := dlay) (idx := 2345)
    (by omega) hN_lt harith.hLmu_lt harith.hMult_lt harith.hConst_lt (by decide) (by decide) (by decide) hpc9 hregs9
    dec_2345 dec_2346 dec_2347 dec_2348 dec_2349 dec_2350 dec_2351 dec_2352 dec_2353 dec_2354
  obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_ld_ex (idx := 2355) (addr := dlay.db)
    (by omega) hpc10 dec_2355 (by rw [hx5_10, sext12_zero, BitVec.add_zero]) hdb0_rd.1 hdb0_rd.2.1 hdb0_rd.2.2 (by decide)
  have hra_9 : rdW s9 dlay.db = BitVec.ofNat 64 (4096 + 4 * ret) := by
    refine (hmem9 _ (by omega) ?_).trans ((hmem_5_8 _ (by omega) (hdb_disj8 0 (by omega))).trans hra_5)
    rintro (h | h | h)
    · exact enumScratch_disj_db dlay (off := 0) (by omega) (by simpa using h)
    · omega
    · unfold InRange at h
      simp only [DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase, DBKZLayout.dualBBase,
        DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd, DBKZLayout.dualMuBase,
        dbkzDualMuWords, DBKZLayout.uBase] at h; omega
  obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_ret_ex (idx := 2356) (target := ret)
    (by omega) hpc11 dec_2356 (by rw [hx1_11, rdW_of_mem_eq hm10, hra_9]) hret
  have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg).trans ((hr11 reg hne_r.1).trans (hr10 reg hne_r.2.1 hne_r.2.2))) hregs9
  have hm12_9 : s12.mem = s9.mem := hm12.trans (hm11.trans hm10)
  have hmem_all : MemExcept s s12 (DualSetupMod dlay) :=
    ((hmem_s_5.mono fun _ h => by
       rcases h with h|h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr (Or.inl h))).trans
     (hmem_5_8.mono fun _ h => by
       rcases h with h|h|h
       · exact Or.inl h
       · exact Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; omega)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr h))))).trans
    ((hmem9.mono fun _ h => by
       rcases h with h|h|h
       · exact Or.inl h
       · exact Or.inr (Or.inr (Or.inl (by unfold InRange; omega)))
       · exact Or.inr (Or.inr (Or.inr (Or.inl h)))).trans (MemExcept.of_mem_eq hm12_9 _))
  have hdmu12 : ∀ m < DBKZ_K, ∀ t < m, getS s12 (dlay.dualMuAddr m t) FP_L_MU = fpDualMU MU a m t := fun m hm t ht => by
    rw [getS_of_mem_eq hm12_9]
    refine (getS_congr fun l hl => (hmem9 _ (by
      have := ((dlay.dualMuAddr_ok hkK hm ht).word hl).1; unfold MEMORY_BYTES at this; omega) (by
        rintro (h | h | h)
        · exact enumScratch_disj_dual dlay (dualMu_ge_db dlay) h
        · exact dualMu_disj_db_addr dlay (by rw [h]; unfold InRange; omega)
        · have hlt := dualMuAddr_lt_dualDBase dlay (m := m) (t := t) (l := l) hm ht hl
          unfold InRange at h
          omega)).trans
      (by rw [hsd8_ne _ (by
            have := ((dlay.dualMuAddr_ok hkK hm ht).word hl).1; unfold MEMORY_BYTES at this; omega) (by
              intro heq; exact dualMu_disj_db_addr dlay
                (by rw [heq]; unfold InRange; omega)), rdW_of_mem_eq hm7])).trans (hdmu6 m hm t ht)
  have hDD12 : ∀ r < DBKZ_K, getS s12 (dlay.dualDAddr r) FP_L_W = fpDualD D a r := fun r hr => by
    rw [getS_of_mem_eq hm12_9]; exact hDD9 r hr
  have hrun : GuardedRunsLe regions s s12 cyDualSetup cyDualSetup := by
    have r_pre : GuardedRunsLe regions s s5 17 17 :=
      ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
    have r_mid : GuardedRunsLe regions s6 s8 14 14 :=
      (r7.thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s9 s12 15 15 :=
      ((r10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
    have hK1 : (DBKZ_K - 1) * (50 + DBKZ_K * cyDualSetupJ) ≤ DBKZ_K * (50 + DBKZ_K * cyDualSetupJ) :=
      Nat.mul_le_mul_right _ (by omega)
    exact ((((r_pre.thenDo r6).thenDo r_mid).thenDo r9).thenDo r_post).mono
      (by unfold cyDualSetup; omega) (by unfold cyDualSetup; omega)
  exact ⟨s12, hrun, hpc12, hregs12, hmem_all, hdmu12, hDD12⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPDualSetup
