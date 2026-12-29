import Challenge
import Submission.Math.Blichfeldt1914
import Submission.Math.CohnElkies65.CohnElkiesData28
import Submission.Math.CohnElkies65.CohnElkiesData61Tight
import Submission.Math.CohnElkies65.CohnElkiesData62Tight
import Submission.Math.CohnElkies65.CohnElkiesData63Tight
import Submission.Math.CohnElkies65.CohnElkiesData64Tight
import Submission.Math.CohnElkies65.CohnElkiesData65Tight
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Hermite-SVP Existence Bounds for All `1 ≤ k ≤ 65`

Combines:
- `HermiteSVP.Blichfeldt.blichfeldt_svp_sq` for `1 ≤ k ≤ 60` (`√γ_k ≤ 2.9322 < 2.951135`),
- `CohnElkiesData61Tight..65Tight` for `61 ≤ k ≤ 65` (`√γ_65 ≤ √(870919/100000) < 2.951135`),
- `CohnElkiesData28` for `k = 28` (`√γ_28 ≤ √(448924/100000)`),
lifted from upper-triangular Cholesky/LDL factors to arbitrary invertible real matrices and
integer `HermiteSVP.Basis k`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Submission.Math.Existence65

open scoped BigOperators
open Matrix Real

/-! ## Section 1: LDL Upper-Triangularization for Invertible Real Matrices -/

/-- Every invertible real `k × k` matrix `B` admits an upper-triangular factor `R` with strictly
positive diagonal such that `Rᵀ * R = Bᵀ * B`. -/
theorem exists_upperTriangular_gram {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ,
      R.IsUpperTriangular ∧ (∀ i : Fin k, 0 < R i i) ∧ Rᵀ * R = Bᵀ * B := by
  have hinj : Function.Injective B.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hS : (Bᵀ * B).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self B hinj
  let L : Matrix (Fin k) (Fin k) ℝ := LDL.lower hS
  let d : Fin k → ℝ := LDL.diagEntries hS
  have hL_lower : L.IsLowerTriangular := LDL.isLowerTriangular_lower hS
  have hLDL : L * Matrix.diagonal d * Lᵀ = Bᵀ * B := by
    simpa [L, d, LDL.diag, Matrix.conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS
  have hL_mul_inv : LDL.lowerInv hS * L = 1 := by
    dsimp only [L, LDL.lower]
    exact Matrix.mul_inv_of_invertible (LDL.lowerInv hS)
  have hd_pos : ∀ i : Fin k, 0 < d i := by
    intro i
    let v : Fin k → ℝ := LDL.lowerInv hS i
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : (LDL.lowerInv hS * L) i i = 1 := by simp [hL_mul_inv]
      have h0 : (LDL.lowerInv hS * L) i i = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : LDL.lowerInv hS i j = 0 := congrFun hv0 j
        rw [this, zero_mul]
      linarith
    have hval : d i = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
      change inner ℝ (WithLp.toLp 2 (star v)) (WithLp.toLp 2 ((Bᵀ * B) *ᵥ star v)) = _
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [star_trivial, dotProduct_comm]
    rw [hval]
    exact hS.dotProduct_mulVec_pos hv_ne
  have hL_diag_ne : ∀ i : Fin k, L i i ≠ 0 := by
    have hdet_ne : L.det ≠ 0 := by
      intro h0
      have h1 : (LDL.lowerInv hS * L).det = 1 := by rw [hL_mul_inv, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    rw [Matrix.det_of_isLowerTriangular L hL_lower] at hdet_ne
    exact fun i => Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  let sgn : Fin k → ℝ := fun i => if 0 < L i i then 1 else -1
  let Dsqrt : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => sgn i * Real.sqrt (d i))
  let R : Matrix (Fin k) (Fin k) ℝ := Dsqrt * Lᵀ
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [R, Dsqrt, Matrix.diagonal_mul, Matrix.transpose_apply]
    have hLji : L j i = 0 := hL_lower hij
    rw [hLji, mul_zero]
  · intro i
    simp only [R, Dsqrt, Matrix.diagonal_mul, Matrix.transpose_apply, sgn]
    have hsqrt : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd_pos i)
    have hne : L i i ≠ 0 := hL_diag_ne i
    split_ifs with hpos
    · positivity
    · have hneg : L i i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      nlinarith
  · have hDsq : Dsqrtᵀ * Dsqrt = Matrix.diagonal d := by
      simp only [Dsqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      have hsgn : sgn i * sgn i = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd_pos i).le
      calc (sgn i * Real.sqrt (d i)) * (sgn i * Real.sqrt (d i))
          = (sgn i * sgn i) * (Real.sqrt (d i) * Real.sqrt (d i)) := by ring
        _ = d i := by rw [hsgn, hsq, one_mul]
    calc Rᵀ * R
        = (L * Dsqrtᵀ) * (Dsqrt * Lᵀ) := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = L * (Dsqrtᵀ * Dsqrt) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * Matrix.diagonal d * Lᵀ := by rw [hDsq]
      _ = Bᵀ * B := hLDL

/-- Lift any upper-triangular Hermite bound `‖R v‖² ≤ C * (∏ R_{ii}²)^(1/k)` to an arbitrary
invertible real `k × k` matrix `B`. -/
theorem lift_upperTriangular_bound {k : ℕ} {C : ℝ}
    (hUT : ∀ R : Matrix (Fin k) (Fin k) ℝ, R.IsUpperTriangular → (∀ i, 0 < R i i) →
      ∃ v : Fin k → ℤ, v ≠ 0 ∧
        ∑ i : Fin k, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          C * (∏ i : Fin k, R i i ^ 2) ^ ((1 : ℝ) / (k : ℝ)))
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        C * |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
  obtain ⟨R, hupper, hdiag, hgram⟩ := exists_upperTriangular_gram B hdet
  obtain ⟨c, hc_ne, hc_le⟩ := hUT R hupper hdiag
  refine ⟨c, hc_ne, ?_⟩
  let x : Fin k → ℝ := fun j => (c j : ℝ)
  have hnorm_eq :
      (∑ i : Fin k, (B.mulVec x i) ^ 2) =
        ∑ i : Fin k, (∑ j ∈ Finset.Ici i, R i j * x j) ^ 2 := by
    have hB : (∑ i : Fin k, (B.mulVec x i) ^ 2) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hR : (∑ i : Fin k, (R.mulVec x i) ^ 2) = x ⬝ᵥ ((Rᵀ * R) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hR_tri : (∑ i : Fin k, (R.mulVec x i) ^ 2) =
        ∑ i : Fin k, (∑ j ∈ Finset.Ici i, R i j * x j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
        have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
        rw [hupper hij, zero_mul]).symm
    rw [hB, ← hgram, ← hR, hR_tri]
  have hdet_eq : (∏ i : Fin k, R i i ^ 2) ^ ((1 : ℝ) / (k : ℝ)) =
      |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
    have hprod_sq : (∏ i : Fin k, R i i ^ 2) = |B.det| ^ 2 := by
      have hdetR : R.det = ∏ i : Fin k, R i i := Matrix.det_of_isUpperTriangular hupper
      have hdetG : (Rᵀ * R).det = (Bᵀ * B).det := congrArg Matrix.det hgram
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose,
        hdetR, ← sq, ← sq, ← sq_abs B.det] at hdetG
      rw [Finset.prod_pow]
      exact hdetG
    rw [hprod_sq, ← Real.rpow_natCast |B.det| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [hnorm_eq, ← hdet_eq]
  exact hc_le

/-! ## Section 2: Certified `k = 28` and `61 ≤ k ≤ 65` Cohn–Elkies Bounds -/

/-- Cohn–Elkies `k = 28` Hermite bound (`√γ_28 ≤ √(448924/100000)`) for any invertible real matrix. -/
theorem ce28_bound_real (B : Matrix (Fin 28) (Fin 28) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin 28 → ℤ, c ≠ 0 ∧
      (∑ i : Fin 28, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        ((448924 : ℝ) / 100000) * |B.det| ^ ((2 : ℝ) / (28 : ℝ)) :=
  lift_upperTriangular_bound HermiteSVP.Bkz.CohnElkiesData.ceBound_28 B hdet

/-- Cohn–Elkies `k = 28` Hermite bound for integer bases `B : HermiteSVP.Basis 28`:
`√γ_28 ≤ √(448924 / 100000)`. -/
theorem ce28_bound (B : HermiteSVP.Basis 28) (hdet : B.det ≠ 0) :
    ∃ v : HermiteSVP.Vector 28,
      v ≠ 0 ∧ HermiteSVP.InLattice B v ∧
      Real.sqrt (HermiteSVP.squaredNorm v : ℝ) ≤
        Real.sqrt ((448924 : ℝ) / 100000) * (|B.det| : ℝ) ^ ((28 : ℝ)⁻¹) := by
  let BR : Matrix (Fin 28) (Fin 28) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hBR_det : BR.det = (B.det : ℝ) := by
    simpa [BR] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hBR_ne : BR.det ≠ 0 := by rw [hBR_det]; exact Int.cast_ne_zero.mpr hdet
  obtain ⟨c, hc_ne, hc_le⟩ := ce28_bound_real BR hBR_ne
  let v : HermiteSVP.Vector 28 := fun i => ∑ j : Fin 28, B i j * c j
  have hv_cast : ∀ i : Fin 28, (v i : ℝ) = BR.mulVec (fun j => (c j : ℝ)) i := by
    intro i; simp [v, BR, Matrix.mulVec, dotProduct]
  have hv_sq : (HermiteSVP.squaredNorm v : ℝ) =
      ∑ i : Fin 28, (BR.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    simp only [HermiteSVP.squaredNorm, Int.cast_sum, Int.cast_pow, hv_cast]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hmul0 : BR.mulVec (fun j => (c j : ℝ)) = 0 := by
      ext i; rw [← hv_cast i, hv0]; simp
    have hinj := Matrix.mulVec_injective_of_det_ne_zero hBR_ne
    have hc0 : (fun j : Fin 28 => (c j : ℝ)) = 0 := hinj (by simpa using hmul0)
    apply hc_ne
    ext j
    exact Int.cast_eq_zero.mp (congrFun hc0 j)
  refine ⟨v, hv_ne, ⟨c, fun _ => rfl⟩, ?_⟩
  rw [hv_sq]
  rw [hBR_det] at hc_le
  have hdet_abs : |(B.det : ℝ)| = (|B.det| : ℝ) := by exact_mod_cast (Int.cast_abs (R := ℝ)).symm
  rw [hdet_abs] at hc_le
  have hdet_nn : (0 : ℝ) ≤ (|B.det| : ℝ) := by exact_mod_cast abs_nonneg B.det
  have hrhs_sq :
      (Real.sqrt ((448924 : ℝ) / 100000) * (|B.det| : ℝ) ^ ((28 : ℝ)⁻¹)) ^ 2 =
        ((448924 : ℝ) / 100000) * (|B.det| : ℝ) ^ ((2 : ℝ) / (28 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((|B.det| : ℝ) ^ ((28 : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_nn,
      show ((28 : ℝ)⁻¹ * ((2 : ℕ) : ℝ)) = (2 : ℝ) / (28 : ℝ) by norm_num]
  have hle_sq : (∑ i : Fin 28, (BR.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
      (Real.sqrt ((448924 : ℝ) / 100000) * (|B.det| : ℝ) ^ ((28 : ℝ)⁻¹)) ^ 2 := by
    rw [hrhs_sq]; exact hc_le
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hdet_nn _), hle_sq⟩

private theorem ce_real_61_65 {k : ℕ} (hk : 61 ≤ k ∧ k ≤ 65)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        ((2951135 : ℝ) / 1000000) ^ 2 * |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
  have hdet_nn : 0 ≤ |B.det| ^ ((2 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hcase : k = 61 ∨ k = 62 ∨ k = 63 ∨ k = 64 ∨ k = 65 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
      HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_61_tight B hdet
    exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
  · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
      HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_62_tight B hdet
    exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
  · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
      HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_63_tight B hdet
    exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
  · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
      HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_64_tight B hdet
    exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
  · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
      HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_65_tight B hdet
    exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩

/-! ## Section 3: Pure-`Nat` Certified Blichfeldt Bound for `1 ≤ k ≤ 60` -/

private def doubleFact : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFact n

private theorem gamma_even_add_two (m : Nat) :
    Real.Gamma (((2 * m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
  have harg : ((2 * m : Nat) : ℝ) / 2 + 2 = ((m + 1 : Nat) : ℝ) + 1 := by
    push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial]

private theorem gamma_odd_add_two (m : Nat) :
    Real.Gamma (((2 * m + 1 : Nat) : ℝ) / 2 + 2) =
      (doubleFact (2 * m + 3) : ℝ) / (2 : ℝ) ^ (m + 2) * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    have harg : ((2 * 0 + 1 : Nat) : ℝ) / 2 + 2 = (1 / 2 : ℝ) + 1 + 1 := by norm_num
    rw [harg, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hdf : doubleFact 3 = 3 := rfl
    rw [hdf]; push_cast; ring
  | succ m ih =>
    have harg : ((2 * (m + 1) + 1 : Nat) : ℝ) / 2 + 2 =
        (((2 * m + 1 : Nat) : ℝ) / 2 + 2) + 1 := by
      push_cast; ring
    have hne : (((2 * m + 1 : Nat) : ℝ) / 2 + 2) ≠ 0 := by positivity
    rw [harg, Real.Gamma_add_one hne, ih]
    have hdf : doubleFact (2 * (m + 1) + 3) = (2 * m + 5) * doubleFact (2 * m + 3) := by
      change doubleFact ((2 * m + 3) + 2) = _
      simp only [doubleFact]
    rw [hdf, pow_succ]
    push_cast
    ring

private def checkBlichfeldtOne (k : Nat) : Bool :=
  if k % 2 == 0 then
    let m := k / 2
    2 ^ k * (m + 1).factorial ^ 2 * 2000 ^ k * 50 ^ (2 * k) ≤ 6283 ^ k * 147 ^ (2 * k)
  else
    let m := (k - 1) / 2
    doubleFact (2 * m + 3) ^ 2 * 2000 ^ (2 * m) * 50 ^ (2 * k) ≤
      8 * 6283 ^ (2 * m) * 147 ^ (2 * k)

private theorem checkBlichfeldt60_ok :
    (List.range' 1 60).all checkBlichfeldtOne = true := by
  decide

private theorem pi_gt_6283 : ((6283 : ℝ) / 2000) < Real.pi := by
  have h := Real.pi_gt_d4
  linarith

private theorem blichfeldt_const_le {k : ℕ} (hk1 : 1 ≤ k) (hk60 : k ≤ 60) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((147 : ℝ) / 50) ^ 2 := by
  have hk_mem : k ∈ List.range' 1 60 := by
    rw [List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkBlichfeldt60_ok k hk_mem
  have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpi_lb : (6283 : ℝ) / 2000 < Real.pi := pi_gt_6283
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow_le :
      ((2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ))) ^ k ≤
        (((147 : ℝ) / 50) ^ 2) ^ k := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ))) k,
      ← Real.rpow_mul hgam_pos.le]
    have hexp : (2 : ℝ) / (k : ℝ) * (k : ℝ) = 2 := div_mul_cancel₀ 2 hk_pos.ne'
    rw [hexp, Real.rpow_two, div_pow, ← pow_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpi_pos k)]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      unfold checkBlichfeldtOne at hchk
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv, decide_eq_true_eq] at hchk
      rw [gamma_even_add_two m]
      have hnatR :
          ((2 ^ (2 * m) * (m + 1).factorial ^ 2 * 2000 ^ (2 * m) * 50 ^ (2 * (2 * m)) : Nat) : ℝ) ≤
            ((6283 ^ (2 * m) * 147 ^ (2 * (2 * m)) : Nat) : ℝ) := by
        exact_mod_cast hchk
      push_cast at hnatR
      have hpi_pow : ((6283 : ℝ) / 2000) ^ (2 * m) ≤ Real.pi ^ (2 * m) :=
        pow_le_pow_left₀ (by norm_num) hpi_lb.le (2 * m)
      have hstep :
          (2 : ℝ) ^ (2 * m) * ((m + 1).factorial : ℝ) ^ 2 ≤
            ((147 : ℝ) / 50) ^ (2 * (2 * m)) * ((6283 : ℝ) / 2000) ^ (2 * m) := by
        rw [div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (by positivity))
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hbeq : ((2 * m + 1) % 2 == 0) = false := by simp [hmod]
      have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
      unfold checkBlichfeldtOne at hchk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hdiv, decide_eq_true_eq] at hchk
      rw [gamma_odd_add_two m, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have hnatR :
          ((doubleFact (2 * m + 3) ^ 2 * 2000 ^ (2 * m) * 50 ^ (2 * (2 * m + 1)) : Nat) : ℝ) ≤
            ((8 * 6283 ^ (2 * m) * 147 ^ (2 * (2 * m + 1)) : Nat) : ℝ) := by
        exact_mod_cast hchk
      push_cast at hnatR
      have hpi_pow : ((6283 : ℝ) / 2000) ^ (2 * m) ≤ Real.pi ^ (2 * m) :=
        pow_le_pow_left₀ (by norm_num) hpi_lb.le (2 * m)
      have h4pow : ((2 : ℝ) ^ (m + 2)) ^ 2 = (2 : ℝ) ^ (2 * m + 1) * 8 := by
        rw [← pow_mul]; ring_nf
      have hstep :
          (doubleFact (2 * m + 3) : ℝ) ^ 2 / 8 ≤
            ((147 : ℝ) / 50) ^ (2 * (2 * m + 1)) * ((6283 : ℝ) / 2000) ^ (2 * m) := by
        rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hstep2 :
          (doubleFact (2 * m + 3) : ℝ) ^ 2 / 8 ≤
            ((147 : ℝ) / 50) ^ (2 * (2 * m + 1)) * Real.pi ^ (2 * m) :=
        hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (by positivity))
      have hsimp :
          (2 : ℝ) ^ (2 * m + 1) * ((doubleFact (2 * m + 3) : ℝ) ^ 2 / ((2 : ℝ) ^ (m + 2)) ^ 2 * Real.pi) =
            ((doubleFact (2 * m + 3) : ℝ) ^ 2 / 8) * Real.pi := by
        rw [h4pow]
        have h2ne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
        field_simp [h2ne]
      rw [hsimp, pow_succ Real.pi (2 * m)]
      have hmul := mul_le_mul_of_nonneg_right hstep2 hpi_pos.le
      linarith
  by_contra hgt
  push Not at hgt
  have hstrict := pow_lt_pow_left₀ hgt (by positivity) (show k ≠ 0 by omega)
  linarith

/-! ## Section 4: Master Existence Theorems (`1 ≤ k ≤ 65`) -/

/-- Tight real-matrix Hermite-SVP existence theorem for all `1 ≤ k ≤ 65`:
every invertible `B : Matrix (Fin k) (Fin k) ℝ` admits a nonzero `c : Fin k → ℤ` with
`‖B c‖₂² ≤ (870919 / 100000) * |det B|^(2/k)` (strictly `< (9999999/10000000) * (2951135/1000000)^2`). -/
theorem exists_short_vector_real_le_870919 {k : ℕ} (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        ((870919 : ℝ) / 100000) * |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
  have hdet_nn : 0 ≤ |B.det| ^ ((2 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hk60 : k ≤ 60
  · obtain ⟨c, hc_ne, hc_le⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 B hdet
    have hconst : (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
        ((870919 : ℝ) / 100000) :=
      (blichfeldt_const_le hk1 hk60).trans (by norm_num)
    exact ⟨c, hc_ne, hc_le.trans (mul_le_mul_of_nonneg_right hconst hdet_nn)⟩
  · have hcase : k = 61 ∨ k = 62 ∨ k = 63 ∨ k = 64 ∨ k = 65 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_61_tight B hdet
      exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_62_tight B hdet
      exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_63_tight B hdet
      exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_64_tight B hdet
      exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩
    · obtain ⟨c, hc, hle⟩ := lift_upperTriangular_bound
        HermiteSVP.Bkz.CohnElkiesData.ce_upperTriangular_65_tight B hdet
      exact ⟨c, hc, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hdet_nn)⟩

/-- Master real-matrix Hermite-SVP existence theorem for all `1 ≤ k ≤ 65`:
every invertible `B : Matrix (Fin k) (Fin k) ℝ` admits a nonzero `c : Fin k → ℤ` with
`‖B c‖₂² ≤ (2951135 / 1000000)² * |det B|^(2/k)`. -/
theorem exists_short_vector_real_le_gamma {k : ℕ} (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        ((2951135 : ℝ) / 1000000) ^ 2 * |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
  by_cases hk60 : k ≤ 60
  · obtain ⟨c, hc_ne, hc_le⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 B hdet
    have hconst : (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
        ((2951135 : ℝ) / 1000000) ^ 2 :=
      (blichfeldt_const_le hk1 hk60).trans (by norm_num)
    have hdet_nn : 0 ≤ |B.det| ^ ((2 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    exact ⟨c, hc_ne, hc_le.trans (mul_le_mul_of_nonneg_right hconst hdet_nn)⟩
  · exact ce_real_61_65 ⟨by omega, hk65⟩ B hdet

/-- **Master Hermite-SVP Existence Theorem (`dim65-spec.md §8.2`)**:
for every dimension `1 ≤ k ≤ 65` and every full-rank integer basis `B : HermiteSVP.Basis k`,
there exists a nonzero lattice vector `v` satisfying `HermiteShortVector 2951135 1000000 B v`. -/
theorem exists_short_vector_le_gamma {k : ℕ} (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (B : HermiteSVP.Basis k) (hdet : B.det ≠ 0) :
    ∃ v : HermiteSVP.Vector k, HermiteSVP.HermiteShortVector 2951135 1000000 B v := by
  let BR : Matrix (Fin k) (Fin k) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hBR_det : BR.det = (B.det : ℝ) := by
    simpa [BR] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hBR_ne : BR.det ≠ 0 := by rw [hBR_det]; exact Int.cast_ne_zero.mpr hdet
  obtain ⟨c, hc_ne, hc_le⟩ := exists_short_vector_real_le_gamma hk1 hk65 BR hBR_ne
  let v : HermiteSVP.Vector k := fun i => ∑ j : Fin k, B i j * c j
  have hv_cast : ∀ i : Fin k, (v i : ℝ) = BR.mulVec (fun j => (c j : ℝ)) i := by
    intro i; simp [v, BR, Matrix.mulVec, dotProduct]
  have hv_sq : (HermiteSVP.squaredNorm v : ℝ) =
      ∑ i : Fin k, (BR.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    simp only [HermiteSVP.squaredNorm, Int.cast_sum, Int.cast_pow, hv_cast]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hmul0 : BR.mulVec (fun j => (c j : ℝ)) = 0 := by
      ext i; rw [← hv_cast i, hv0]; simp
    have hinj := Matrix.mulVec_injective_of_det_ne_zero hBR_ne
    have hc0 : (fun j : Fin k => (c j : ℝ)) = 0 := hinj (by simpa using hmul0)
    apply hc_ne
    ext j
    exact Int.cast_eq_zero.mp (congrFun hc0 j)
  refine ⟨v, hv_ne, ⟨c, fun _ => rfl⟩, ?_⟩
  unfold HermiteSVP.HermiteLengthBound
  rw [hv_sq]
  rw [hBR_det] at hc_le
  have hdet_abs : |(B.det : ℝ)| = (|B.det| : ℝ) := by exact_mod_cast (Int.cast_abs (R := ℝ)).symm
  rw [hdet_abs] at hc_le
  have hdet_nn : (0 : ℝ) ≤ (|B.det| : ℝ) := by exact_mod_cast abs_nonneg B.det
  have hrhs_sq :
      (((2951135 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
        ((2951135 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((|B.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_nn,
      show ((k : ℝ)⁻¹ * ((2 : ℕ) : ℝ)) = (2 : ℝ) / (k : ℝ) by
        rw [Nat.cast_ofNat, div_eq_mul_inv, mul_comm]]
  have hle_sq : (∑ i : Fin k, (BR.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
      (((2951135 : ℝ) / 1000000) * (|B.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [hrhs_sq]; exact hc_le
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg hdet_nn _), hle_sq⟩

end Submission.Math.Existence65
