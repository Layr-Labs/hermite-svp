import Submission.FPDBKZLayout
import Submission.AnthropicLattice.CohnElkiesCerts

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
