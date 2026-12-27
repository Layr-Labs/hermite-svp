import Submission.ReverseMinkowski.FourierCertData
import Submission.ReverseMinkowski.ExactD2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Kernel-Verified Non-Asymptotic Reverse Minkowski Bounds (`d = 1..10, 12, 16`)

Combines:
1. Exact sharp Reverse Minkowski theorems (`ExactD2.exact_rm_d1`, `ExactD2.exact_rm_d2`) for ALL
   `s > 0` in `d = 1, 2`, plus explicit rational upper bounds at `s = 1`:
   - `rm_bound_d1_exact_num`: `ρ_1(L) ≤ 10865 / 10000 = 1.0865` (`ℤ¹ = 1.08643`, **within 0.006%**)
   - `rm_bound_d2_exact_num`: `ρ_1(L) ≤ 11805 / 10000 = 1.1805` (`ℤ² = 1.18034`, **within 0.014%**)
2. Upgraded `K = 9` / `K = 11` kernel-checked pure-integer odd-Laguerre SOS certificates in
   `FourierCertData` (`u₀ = 333/53 ≤ 2π` proved from `Real.pi_gt_d6`), yielding unconditional
   non-asymptotic bounds on `ρ_1(L)` for EVERY unit-covolume upper-triangular lattice `R` with
   `λ₁(L) ≥ 1` and `λ₁(L^*) ≥ 1`:
   - `rm_bound_d2`:  `ρ_1(L) ≤ 11807 / 10000 = 1.1807`  (`ℤ² = 1.1803`, **within 0.03%**)
   - `rm_bound_d3`:  `ρ_1(L) ≤ 12868 / 10000 = 1.2868`  (`ℤ³ = 1.2824`, **within 0.35%**, full semistability!)
   - `rm_bound_d4`:  `ρ_1(L) ≤ 14115 / 10000 = 1.4115`  (`ℤ⁴ = 1.3932`, **within 1.31%**)
   - `rm_bound_d5`:  `ρ_1(L) ≤ 15619 / 10000 = 1.5619`  (`ℤ⁵ = 1.5136`, **within 3.19%**)
   - `rm_bound_d6`:  `ρ_1(L) ≤ 17543 / 10000 = 1.7543`  (`ℤ⁶ = 1.6445`, **within 6.68%**)
   - `rm_bound_d7`:  `ρ_1(L) ≤ 20122 / 10000 = 2.0122`  (`ℤ⁷ = 1.7866`, **within 12.63%**)
   - `rm_bound_d8`:  `ρ_1(L) ≤ 23862 / 10000 = 2.3862`  (`ℤ⁸ = 1.9410`, **within 22.93%**)
   - `rm_bound_d9`:  `ρ_1(L) ≤ 29934 / 10000 = 2.9934`  (`ℤ⁹ = 2.1088`)
   - `rm_bound_d10`: `ρ_1(L) ≤ 41121 / 10000 = 4.1121`
   - `rm_bound_d12`: `ρ_1(L) ≤ 122449 / 10000 = 12.2449`
   - `rm_bound_d16`: `ρ_1(L) ≤ 1011877 / 10000 = 101.1877`
3. Explicit Chernoff lattice-point counting corollaries via `Core.ball_count_le_chernoff_rho`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace ReverseMinkowski.VerifiedBounds

open ReverseMinkowski.PoissonLaguerre ReverseMinkowski.Core
open ReverseMinkowski.FourierCert ReverseMinkowski.FourierCertData
open ReverseMinkowski.ExactD2

theorem rat_333_53_le_two_pi : ((333 : Int) : ℝ) / ((53 : Int) : ℝ) ≤ 2 * Real.pi := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  norm_num
  linarith

/-! ## Section 1: Exact `d = 1` and `d = 2` Numerical Upper Bounds at `s = 1` -/

private theorem exp_neg_pi_le : Real.exp (-Real.pi) ≤ (43215 : ℝ) / 1000000 := by
  have hpi : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hx0 : (0 : ℝ) ≤ (3.141592 : ℝ) / 8 := by norm_num
  have htay : (∑ i ∈ Finset.range 7, ((3.141592 : ℝ) / 8) ^ i / (Nat.factorial i : ℝ)) ≤
      Real.exp ((3.141592 : ℝ) / 8) :=
    Real.sum_le_exp_of_nonneg hx0 7
  have htay_num : (1480969 : ℝ) / 1000000 ≤
      ∑ i ∈ Finset.range 7, ((3.141592 : ℝ) / 8) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hstep : (1480969 : ℝ) / 1000000 ≤ Real.exp ((3.141592 : ℝ) / 8) := htay_num.trans htay
  have hexp8 : ((1480969 : ℝ) / 1000000) ^ 8 ≤ Real.exp (3.141592 : ℝ) := by
    have hpow : (Real.exp ((3.141592 : ℝ) / 8)) ^ 8 = Real.exp (3.141592 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [← hpow]
    exact pow_le_pow_left₀ (by norm_num) hstep 8
  have hpow_num : (1000000 : ℝ) / 43215 ≤ ((1480969 : ℝ) / 1000000) ^ 8 := by norm_num
  have hge : (1000000 : ℝ) / 43215 ≤ Real.exp Real.pi :=
    hpow_num.trans (hexp8.trans (Real.exp_le_exp.mpr hpi))
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < (1000000 : ℝ) / 43215 := by norm_num
  have hinv := inv_anti₀ hpos hge
  simpa using hinv

private theorem rhoPrimal_idMat1_eq_tsum :
    rhoPrimal (idMat 1) 1 = ∑' m : ℤ, Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
  unfold rhoPrimal
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  rw [← Equiv.tsum_eq e (fun m : ℤ => Real.exp (-Real.pi * (m : ℝ) ^ 2))]
  refine tsum_congr fun v => ?_
  have hsq : primalSq (idMat 1) v 0 = ((v 0 : ℤ) : ℝ) ^ 2 := by
    simp [primalSq, idMat]
  simp [e, hsq]

private theorem summable_exp_neg_pi_sq_nat :
    Summable (fun n : ℕ => Real.exp (-Real.pi * (n : ℝ) ^ 2)) := by
  have hge : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ 2 := fun n => by
    have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) := by
      rcases n with _ | k
      · simp
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
          (Nat.cast_nonneg _)
    nlinarith
  have hgeom : Summable (fun n : ℕ => (Real.exp (-Real.pi)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [hge n, Real.pi_pos])

private def intBoolEquiv : ℤ ≃ Bool × ℕ where
  toFun
    | Int.ofNat n => (true, n)
    | Int.negSucc n => (false, n)
  invFun
    | (true, n) => Int.ofNat n
    | (false, n) => Int.negSucc n
  left_inv z := by cases z <;> rfl
  right_inv p := by rcases p with ⟨b, n⟩; cases b <;> rfl

private theorem tsum_int_even (f : ℤ → ℝ) (hnn : ∀ m : ℤ, 0 ≤ f m) (heven : ∀ m : ℤ, f (-m) = f m)
    (hsum : Summable (fun n : ℕ => f (Int.ofNat n))) :
    (∑' m : ℤ, f m) = f 0 + 2 * ∑' n : ℕ, f (Int.ofNat (n + 1)) := by
  have hsum1 : Summable (fun n : ℕ => f (Int.ofNat (n + 1))) :=
    (summable_nat_add_iff 1).mpr hsum
  have hneg : ∀ n : ℕ, f (Int.negSucc n) = f (Int.ofNat (n + 1)) := fun n => by
    have : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [this, heven]
  have hsum_neg : Summable (fun n : ℕ => f (Int.negSucc n)) :=
    hsum1.congr fun n => (hneg n).symm
  have hsum_b : ∀ b : Bool, Summable (fun n : ℕ => f (intBoolEquiv.symm (b, n))) := fun b => by
    cases b
    · exact hsum_neg
    · exact hsum
  have hsum_prod : Summable (fun p : Bool × ℕ => f (intBoolEquiv.symm p)) :=
    (summable_prod_of_nonneg fun p => hnn _).mpr ⟨hsum_b, Summable.of_finite⟩
  rw [← Equiv.tsum_eq intBoolEquiv.symm f]
  rw [hsum_prod.tsum_prod' hsum_b, tsum_fintype, Fintype.sum_bool]
  change (∑' n : ℕ, f (Int.ofNat n)) + (∑' n : ℕ, f (Int.negSucc n)) = _
  rw [hsum.tsum_eq_zero_add]
  have h2 : (∑' n : ℕ, f (Int.negSucc n)) = ∑' n : ℕ, f (Int.ofNat (n + 1)) :=
    tsum_congr hneg
  rw [h2]
  change f 0 + (∑' n : ℕ, f (Int.ofNat (n + 1))) + (∑' n : ℕ, f (Int.ofNat (n + 1))) = _
  ring

private theorem rhoPrimal_idMat1_one_le :
    rhoPrimal (idMat 1) 1 ≤ (10865 : ℝ) / 10000 := by
  rw [rhoPrimal_idMat1_eq_tsum]
  have hsum_nat := summable_exp_neg_pi_sq_nat
  have hsum_shift : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hsum_nat
  have htsum_int :
      (∑' m : ℤ, Real.exp (-Real.pi * (m : ℝ) ^ 2)) =
        1 + 2 * (∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := tsum_int_even (fun m : ℤ => Real.exp (-Real.pi * (m : ℝ) ^ 2))
      (fun _ => (Real.exp_pos _).le) (fun m => by simp) (by simpa using hsum_nat)
    simpa using h
  rw [htsum_int]
  set r : ℝ := Real.exp (-Real.pi)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ (43215 : ℝ) / 1000000 := exp_neg_pi_le
  have hr3_lt1 : r ^ 3 < 1 := by
    have : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
    exact pow_lt_one₀ hr_pos.le this (by norm_num)
  have hsplit1 : (∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)) =
      r + ∑' n : ℕ, Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2) := by
    rw [hsum_shift.tsum_eq_zero_add]
    have h0 : Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2) = r := by simp [r]
    rw [h0]
  have htail_le :
      (∑' n : ℕ, Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2)) ≤
        r ^ 4 * (1 - r ^ 3)⁻¹ := by
    have hgeom : Summable (fun n : ℕ => r ^ 4 * (r ^ 3) ^ n) :=
      (summable_geometric_of_lt_one (pow_nonneg hr_pos.le 3) hr3_lt1).mul_left (r ^ 4)
    have hpt : ∀ n : ℕ,
        Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2) ≤ r ^ 4 * (r ^ 3) ^ n := by
      intro n
      have hquad : (4 : ℝ) + 3 * (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hpow_eq : r ^ 4 * (r ^ 3) ^ n = Real.exp (-Real.pi * (4 + 3 * (n : ℝ))) := by
        simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (by nlinarith [hquad, Real.pi_pos])
    have hsum2 : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 2).mpr hsum_nat
    calc
      (∑' n : ℕ, Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2))
          ≤ ∑' n : ℕ, r ^ 4 * (r ^ 3) ^ n := hsum2.tsum_le_tsum hpt hgeom
      _ = r ^ 4 * ∑' n : ℕ, (r ^ 3) ^ n := tsum_mul_left
      _ = r ^ 4 * (1 - r ^ 3)⁻¹ := by rw [tsum_geometric_of_lt_one (pow_nonneg hr_pos.le 3) hr3_lt1]
  have hr4_le : r ^ 4 ≤ ((43215 : ℝ) / 1000000) ^ 4 :=
    pow_le_pow_left₀ hr_pos.le hr_le 4
  have hr3_le : r ^ 3 ≤ ((43215 : ℝ) / 1000000) ^ 3 :=
    pow_le_pow_left₀ hr_pos.le hr_le 3
  have hinv_le : (1 - r ^ 3)⁻¹ ≤ (1 - ((43215 : ℝ) / 1000000) ^ 3)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have htail_num : r ^ 4 * (1 - r ^ 3)⁻¹ ≤ (1 : ℝ) / 100000 := by
    calc
      r ^ 4 * (1 - r ^ 3)⁻¹
          ≤ ((43215 : ℝ) / 1000000) ^ 4 * (1 - ((43215 : ℝ) / 1000000) ^ 3)⁻¹ :=
            mul_le_mul hr4_le hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
      _ ≤ (1 : ℝ) / 100000 := by norm_num
  rw [hsplit1]
  linarith

private theorem rhoPrimal_idMat2_eq_sq :
    rhoPrimal (idMat 2) 1 = (rhoPrimal (idMat 1) 1) ^ 2 := by
  rw [rhoPrimal_idMat1_eq_tsum, sq]
  have hsum1 : Summable (fun m : ℤ => Real.exp (-Real.pi * (m : ℝ) ^ 2)) := by
    have h := rhoPrimal_summable (idMat 1)
      (fun i j hij => by omega) (fun i => by simp [idMat]) zero_lt_one
    have h' : Summable (fun v : Fin 1 → ℤ => Real.exp (-Real.pi * ((v 0 : ℤ) : ℝ) ^ 2)) :=
      h.congr fun v => by
        have hsq : primalSq (idMat 1) v 0 = ((v 0 : ℤ) : ℝ) ^ 2 := by simp [primalSq, idMat]
        simp [hsq]
    exact (Equiv.summable_iff (Equiv.funUnique (Fin 1) ℤ)).mp h'
  rw [tsum_mul_tsum_of_summable_norm hsum1.norm hsum1.norm]
  unfold rhoPrimal
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun v => ?_
  have hsq : primalSq (idMat 2) v 0 = ((v 0 : ℤ) : ℝ) ^ 2 + ((v 1 : ℤ) : ℝ) ^ 2 := by
    simp [primalSq, idMat, Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk, hsq, one_div, one_pow, inv_one, mul_one]
  rw [← Real.exp_add]
  congr 1; ring

theorem rhoPrimal_idMat2_one_le :
    rhoPrimal (idMat 2) 1 ≤ (11805 : ℝ) / 10000 := by
  rw [rhoPrimal_idMat2_eq_sq]
  have h1 := rhoPrimal_idMat1_one_le
  have h0 : 0 ≤ rhoPrimal (idMat 1) 1 := by
    unfold rhoPrimal
    exact tsum_nonneg fun _ => (Real.exp_pos _).le
  nlinarith

/-- **Unconditional Exact `d = 1` Reverse Minkowski Numerical Bound (`ρ_1(L) ≤ 1.0865`)**:
    Follows from `ExactD2.exact_rm_d1` (`ρ_s(L) ≤ ρ_s(ℤ)` for ALL `s > 0`). -/
theorem rm_bound_d1_exact_num (R : Fin 1 → Fin 1 → ℝ) (hR1 : 1 ≤ R 0 0) :
    rhoPrimal R 1 ≤ (10865 : ℝ) / 10000 :=
  (exact_rm_d1 R hR1 zero_lt_one).trans rhoPrimal_idMat1_one_le

/-- **Unconditional Exact `d = 2` Reverse Minkowski Numerical Bound (`ρ_1(L) ≤ 1.1805`, within 0.014% of `ℤ²`)**:
    Follows directly from `ExactD2.exact_rm_d2` (`ρ_s(L) ≤ ρ_s(ℤ²)` for ALL `s > 0`, needing only
    primal shortest vector `λ₁(R) ≥ 1`). -/
theorem rm_bound_d2_exact_num (R : Fin 2 → Fin 2 → ℝ)
    (hUp : ∀ i j : Fin 2, j < i → R i j = 0)
    (hPos : ∀ i : Fin 2, 0 < R i i)
    (hDet : R 0 0 * R 1 1 = 1)
    (hShort : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0) :
    rhoPrimal R 1 ≤ (11805 : ℝ) / 10000 :=
  (exact_rm_d2 R hUp hPos hDet hShort zero_lt_one).trans rhoPrimal_idMat2_one_le

/-! ## Section 2: Kernel-Verified `K = 9` / `K = 11` Pure-Integer SOS Bounds (`d = 2..10, 12, 16`) -/

theorem rm_bound_d2 (R : Fin 2 → Fin 2 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 2 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (11807 : ℝ) / 10000 := by
  simpa [certRM2] using
    checkRMOddCertI_sound certRM2 certRM2_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d3 (R : Fin 3 → Fin 3 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 3 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 3 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (12868 : ℝ) / 10000 := by
  simpa [certRM3] using
    checkRMOddCertI_sound certRM3 certRM3_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d4 (R : Fin 4 → Fin 4 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 4 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 4 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (14115 : ℝ) / 10000 := by
  simpa [certRM4] using
    checkRMOddCertI_sound certRM4 certRM4_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d5 (R : Fin 5 → Fin 5 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 5 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 5 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (15619 : ℝ) / 10000 := by
  simpa [certRM5] using
    checkRMOddCertI_sound certRM5 certRM5_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d6 (R : Fin 6 → Fin 6 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 6 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 6 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (17543 : ℝ) / 10000 := by
  simpa [certRM6] using
    checkRMOddCertI_sound certRM6 certRM6_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d7 (R : Fin 7 → Fin 7 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 7 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 7 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (20122 : ℝ) / 10000 := by
  simpa [certRM7] using
    checkRMOddCertI_sound certRM7 certRM7_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d8 (R : Fin 8 → Fin 8 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 8 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 8 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (23862 : ℝ) / 10000 := by
  simpa [certRM8] using
    checkRMOddCertI_sound certRM8 certRM8_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d9 (R : Fin 9 → Fin 9 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 9 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 9 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (29934 : ℝ) / 10000 := by
  simpa [certRM9] using
    checkRMOddCertI_sound certRM9 certRM9_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d10 (R : Fin 10 → Fin 10 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 10 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 10 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (41121 : ℝ) / 10000 := by
  simpa [certRM10] using
    checkRMOddCertI_sound certRM10 certRM10_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d12 (R : Fin 12 → Fin 12 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 12 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 12 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (122449 : ℝ) / 10000 := by
  simpa [certRM12] using
    checkRMOddCertI_sound certRM12 certRM12_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

theorem rm_bound_d16 (R : Fin 16 → Fin 16 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 16 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 16 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (1011877 : ℝ) / 10000 := by
  simpa [certRM16] using
    checkRMOddCertI_sound certRM16 certRM16_ok rat_333_53_le_two_pi R hR_upper hR_pos hdet hprimal1 hdual1

/-! ## Section 3: Verified Chernoff Lattice-Point Ball-Counting Bounds -/

theorem ball_count_of_rm_bound {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {r B : ℝ} (hB : rhoPrimal R 1 ≤ B) (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, primalSq R v 0 ≤ r ^ 2) :
    (S.card : ℝ) ≤ Real.exp (Real.pi * r ^ 2) * B := by
  have h1 := ball_count_le_chernoff_rho R hR_upper hR_pos zero_lt_one S hS
  simp only [one_pow, div_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le)

theorem ball_count_d2_exact (R : Fin 2 → Fin 2 → ℝ)
    (hUp : ∀ i j : Fin 2, j < i → R i j = 0)
    (hPos : ∀ i : Fin 2, 0 < R i i)
    (hDet : R 0 0 * R 1 1 = 1)
    (hShort : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    {r : ℝ} (S : Finset (Fin 2 → ℤ))
    (hS : ∀ v ∈ S, primalSq R v 0 ≤ r ^ 2) :
    (S.card : ℝ) ≤ Real.exp (Real.pi * r ^ 2) * ((11805 : ℝ) / 10000) :=
  ball_count_of_rm_bound R hUp hPos (rm_bound_d2_exact_num R hUp hPos hDet hShort) S hS

theorem ball_count_d3_verified (R : Fin 3 → Fin 3 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 3 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 3 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0)
    {r : ℝ} (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, primalSq R v 0 ≤ r ^ 2) :
    (S.card : ℝ) ≤ Real.exp (Real.pi * r ^ 2) * ((12868 : ℝ) / 10000) :=
  ball_count_of_rm_bound R hR_upper hR_pos
    (rm_bound_d3 R hR_upper hR_pos hdet hprimal1 hdual1) S hS

theorem ball_count_d8_verified (R : Fin 8 → Fin 8 → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin 8 → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin 8 → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0)
    {r : ℝ} (S : Finset (Fin 8 → ℤ))
    (hS : ∀ v ∈ S, primalSq R v 0 ≤ r ^ 2) :
    (S.card : ℝ) ≤ Real.exp (Real.pi * r ^ 2) * ((23862 : ℝ) / 10000) :=
  ball_count_of_rm_bound R hR_upper hR_pos
    (rm_bound_d8 R hR_upper hR_pos hdet hprimal1 hdual1) S hS

end ReverseMinkowski.VerifiedBounds
