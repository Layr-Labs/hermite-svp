import Submission.Tower.FullProgramProbPrime

/-!
# Superlattice Dual Identification & `GoodPsi` Markov Bound (`FullProgramProbPsi`)

Proves the `drawPsiCoords` half of the single-trial probability reduction:
1. **`B_sup_det_abs_eq` & `dualGaussianMassNonzero_B_sup_eq`**:
   Exact determinant `|det B_sup| = 1 / p` and explicit `ℤ`-bijection identifying
   `dualGaussianMassNonzero B_sup t` with the `dualSuperlatticePred pv (zOfPsi psiZ)`
   subsum of `dualGaussianMassNonzero B_norm t`.
2. **`upperTri_dual_vecSqNorm_ge` & `dual_p_scaled_tail_le`**:
   Lower bound `‖(R⁻¹)ᵀ u‖² ≥ 1 / Bmax²` for upper-triangular `R` with positive diagonal `≤ Bmax`,
   yielding `∑'_{u ≠ 0} ρ_{1/t}((R⁻¹)ᵀ (p u)) ≤ 10^{-6}` via 3rd-order Taylor.
3. **`prEvent_drawPsi_good_miss_le`**:
   Combines `prEvent_drawPsi_bad_le`, `superlattice_dual_markov_zOfPsi` (`δ_0 = 381/1000`,
   `e_0 = 6/100`), `superlattice_anticoncentration_zOfPsi`, and `anticonc_dim_r1251_le_1e17`
   to bound `Pr[drawPsiCoords misses GoodPsi] ≤ ENNReal.ofReal (3811 / 10000)`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open OracleComp MeasureTheory ProbabilityTheory SampleableType
open Submission.Common Submission.Step0 Submission.Math.ProthPrimes
open Submission.Math.SuperlatticeStep1 Submission.Math.GaussianPoisson

-- =====================================================================
-- Section 1: Explicit Integer Inverse of `superBasisMat` & `B_sup` Dual Identity
-- =====================================================================

/-- Exact integer adjugate-like inverse `pv • (superBasisMat m pv psi)⁻¹`. -/
def superInvMat (m pv : Nat) (psi : List Nat) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if j.val + 1 < m then
      if i = j then 1 else 0
    else
      if i.val + 1 < m then -(psi.getD i.val 0 : ℤ) else (pv : ℤ)

theorem superBasisMat_mul_superInvMat {m pv : Nat} (hm1 : 1 ≤ m) (psi : List Nat) :
    superBasisMat m pv psi * superInvMat m pv psi = (pv : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set lastIdx : Fin m := ⟨m - 1, by omega⟩
  by_cases hj : j.val + 1 < m
  · rw [Finset.sum_eq_single j]
    · dsimp only [superBasisMat, superInvMat]
      rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left rfl]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, mul_one]
      · simp only [hij, ↓reduceIte, zero_mul, mul_zero]
    · intro k _ hkj
      dsimp only [superInvMat]; rw [ite_eq_left hj, ite_eq_right hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · have hj_eq : j = lastIdx := Fin.ext (by have := j.isLt; dsimp only [lastIdx]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    by_cases hi : i.val + 1 < m
    · have hij : i ≠ j := fun h => by rw [hj_eq] at h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
      rw [ite_eq_right hij, mul_zero]
      have hmem_i : i ∈ (Finset.univ : Finset (Fin m)).erase lastIdx :=
        Finset.mem_erase.mpr ⟨fun h => hij (h.trans hj_eq.symm), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single i]
      · dsimp only [superBasisMat, superInvMat]
        rw [ite_eq_right (by dsimp only [lastIdx]; omega), ite_eq_left hi,
            ite_eq_right hj, ite_eq_right (by dsimp only [lastIdx]; omega),
            ite_eq_left hi, ite_eq_left rfl, ite_eq_right hj, ite_eq_left hi]
        ring
      · intro k hk hki
        have hklt : k.val + 1 < m := by
          have hkl := (Finset.mem_erase.mp hk).1
          have : k.val ≠ m - 1 := fun h => hkl (Fin.ext h)
          have := k.isLt; omega
        dsimp only [superBasisMat]
        rw [ite_eq_left hklt, ite_eq_right (Ne.symm hki), zero_mul]
      · intro h; exact absurd hmem_i h
    · have hi_eq : i = lastIdx := Fin.ext (by have := i.isLt; dsimp only [lastIdx]; omega)
      have hij : i = j := hi_eq.trans hj_eq.symm
      rw [ite_eq_left hij, mul_one]
      have hzero : ∑ k ∈ (Finset.univ : Finset (Fin m)).erase lastIdx,
          superBasisMat m pv psi i k * superInvMat m pv psi k j = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hklt : k.val + 1 < m := by
            have hkl := (Finset.mem_erase.mp hk).1
            have : k.val ≠ m - 1 := fun h => hkl (Fin.ext h)
            have := k.isLt; omega
          have hik : i ≠ k := fun h => by rw [hi_eq] at h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
          dsimp only [superBasisMat]; rw [ite_eq_left hklt, ite_eq_right hik, zero_mul]
      rw [hzero, add_zero]
      dsimp only [superBasisMat, superInvMat]
      rw [ite_eq_right (by dsimp only [lastIdx]; omega), ite_eq_right hi,
          ite_eq_right hj, ite_eq_right (by dsimp only [lastIdx]; omega), one_mul]

theorem superInvMat_mul_superBasisMat {m pv : Nat} (hm1 : 1 ≤ m) (psi : List Nat) :
    superInvMat m pv psi * superBasisMat m pv psi = (pv : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set lastIdx : Fin m := ⟨m - 1, by omega⟩
  by_cases hj : j.val + 1 < m
  · rw [Finset.sum_eq_single j]
    · dsimp only [superBasisMat, superInvMat]
      rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left rfl]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, one_mul, mul_one]
      · simp only [hij, ↓reduceIte, zero_mul, mul_zero]
    · intro k _ hkj
      dsimp only [superBasisMat]; rw [ite_eq_left hj, ite_eq_right hkj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · have hj_eq : j = lastIdx := Fin.ext (by have := j.isLt; dsimp only [lastIdx]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    by_cases hi : i.val + 1 < m
    · have hij : i ≠ j := fun h => by rw [hj_eq] at h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
      rw [ite_eq_right hij, mul_zero]
      have hmem_i : i ∈ (Finset.univ : Finset (Fin m)).erase lastIdx :=
        Finset.mem_erase.mpr ⟨fun h => hij (h.trans hj_eq.symm), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single i]
      · dsimp only [superBasisMat, superInvMat]
        rw [ite_eq_right (by dsimp only [lastIdx]; omega), ite_eq_left hi,
            ite_eq_right hj, ite_eq_right (by dsimp only [lastIdx]; omega),
            ite_eq_left hi, ite_eq_left rfl, ite_eq_right hj, ite_eq_left hi]
        ring
      · intro k hk hki
        have hklt : k.val + 1 < m := by
          have hkl := (Finset.mem_erase.mp hk).1
          have : k.val ≠ m - 1 := fun h => hkl (Fin.ext h)
          have := k.isLt; omega
        dsimp only [superInvMat]
        rw [ite_eq_left hklt, ite_eq_right (Ne.symm hki), zero_mul]
      · intro h; exact absurd hmem_i h
    · have hi_eq : i = lastIdx := Fin.ext (by have := i.isLt; dsimp only [lastIdx]; omega)
      have hij : i = j := hi_eq.trans hj_eq.symm
      rw [ite_eq_left hij, mul_one]
      have hzero : ∑ k ∈ (Finset.univ : Finset (Fin m)).erase lastIdx,
          superInvMat m pv psi i k * superBasisMat m pv psi k j = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hklt : k.val + 1 < m := by
            have hkl := (Finset.mem_erase.mp hk).1
            have : k.val ≠ m - 1 := fun h => hkl (Fin.ext h)
            have := k.isLt; omega
          have hik : i ≠ k := fun h => by rw [hi_eq] at h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
          dsimp only [superInvMat]; rw [ite_eq_left hklt, ite_eq_right hik, zero_mul]
      rw [hzero, add_zero]
      dsimp only [superBasisMat, superInvMat]
      rw [ite_eq_right (by dsimp only [lastIdx]; omega), ite_eq_right hi,
          ite_eq_right hj, ite_eq_right (by dsimp only [lastIdx]; omega), mul_one]

/-- Exact determinant magnitude `|det B_sup| = 1 / pv` for the superlattice basis. -/
theorem B_sup_det_abs_eq {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv) (psi : List Nat)
    (B_norm : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : |U.det| = 1) :
    let B_sup : Matrix (Fin m) (Fin m) ℝ :=
      ((1 : ℝ) / (pv : ℝ)) • (B_norm * ((superBasisMat m pv psi * Uᵀ).map Int.cast))
    |B_sup.det| = 1 / (pv : ℝ) := by
  intro B_sup
  have hpvR : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hcast_det : (((superBasisMat m pv psi * Uᵀ).map (Int.cast : ℤ → ℝ))).det =
      (((superBasisMat m pv psi * Uᵀ).det : ℤ) : ℝ) := by
    simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      ((Int.castRingHom ℝ).map_det (superBasisMat m pv psi * Uᵀ)).symm
  have hU_absR : |(U.det : ℝ)| = 1 := by exact_mod_cast hU
  dsimp only [B_sup]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hcast_det, Matrix.det_mul,
      superBasisMat_det hm1 psi, Matrix.det_transpose, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (one_div_pos.mpr hpvR), hdet1,
      abs_pow, abs_of_pos hpvR, hU_absR, mul_one, one_mul, one_div_pow]
  have hm_eq : (pv : ℝ) ^ m = (pv : ℝ) ^ (m - 1) * (pv : ℝ) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  rw [hm_eq]; field_simp [hpvR.ne']

theorem B_sup_det_ne_zero {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv) (psi : List Nat)
    (B_norm : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : |U.det| = 1) :
    (((1 : ℝ) / (pv : ℝ)) • (B_norm * ((superBasisMat m pv psi * Uᵀ).map (Int.cast : ℤ → ℝ)))).det ≠ 0 := by
  intro h0
  have h := B_sup_det_abs_eq hm1 hpv psi B_norm hdet1 U hU
  dsimp only at h
  rw [h0, abs_zero] at h
  have hpvR : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  exact (one_div_pos.mpr hpvR).ne' h.symm

/-- Exact dual Gaussian mass identification for `B_sup`:
`dualGaussianMassNonzero B_sup t = ∑'_{w ≠ 0, dualSuperlatticePred pv (zOfPsi psiZ) w} ρ_{1/t}((B_norm⁻¹)ᵀ w)`. -/
theorem dualGaussianMassNonzero_B_sup_eq {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv) (psi : List Nat)
    (B_norm : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : |U.det| = 1) {t : ℝ} :
    let B_sup : Matrix (Fin m) (Fin m) ℝ :=
      ((1 : ℝ) / (pv : ℝ)) • (B_norm * ((superBasisMat m pv psi * Uᵀ).map Int.cast))
    let psiZ : Fin m → ZMod pv := fun j => (psi.getD j.val 0 : ZMod pv)
    dualGaussianMassNonzero B_sup t =
      ∑' w : Fin m → ℤ,
        if w ≠ 0 ∧ dualSuperlatticePred pv (zOfPsi psiZ) w then
          gaussianRho (1 / t) ((B_norm⁻¹)ᵀ.mulVec (liftZ w))
        else 0 := by
  intro B_sup psiZ
  have hdetN : B_norm.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  have hdetS : B_sup.det ≠ 0 := B_sup_det_ne_zero hm1 hpv psi B_norm hdet1 U hU
  have hpvR : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hpvZ : (pv : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hpv.ne'
  -- Build explicit unimodular integer inverse `U_inv` of `Uᵀ`
  have hUd_sq : U.det * U.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | hm1'
    · rw [h1]; decide
    · rw [hm1']; decide
  set U_inv : Matrix (Fin m) (Fin m) ℤ := U.det • Uᵀ.adjugate
  have hUT_mul : Uᵀ * U_inv = 1 := by
    dsimp only [U_inv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, Matrix.det_transpose, smul_smul, hUd_sq, one_smul]
  have hUinv_mul : U_inv * Uᵀ = 1 := by
    dsimp only [U_inv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, Matrix.det_transpose, smul_smul, hUd_sq, one_smul]
  set M_Z : Matrix (Fin m) (Fin m) ℤ := superBasisMat m pv psi * Uᵀ
  set M_invZ : Matrix (Fin m) (Fin m) ℤ := U_inv * superInvMat m pv psi
  have hM_mul : M_Z * M_invZ = (pv : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    calc M_Z * M_invZ = superBasisMat m pv psi * (Uᵀ * U_inv) * superInvMat m pv psi := by
            dsimp only [M_Z, M_invZ]; simp only [Matrix.mul_assoc]
      _ = superBasisMat m pv psi * superInvMat m pv psi := by rw [hUT_mul, Matrix.mul_one]
      _ = (pv : ℤ) • 1 := superBasisMat_mul_superInvMat hm1 psi
  have hMinv_mul : M_invZ * M_Z = (pv : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    calc M_invZ * M_Z = U_inv * (superInvMat m pv psi * superBasisMat m pv psi) * Uᵀ := by
            dsimp only [M_Z, M_invZ]; simp only [Matrix.mul_assoc]
      _ = (pv : ℤ) • (U_inv * Uᵀ) := by rw [superInvMat_mul_superBasisMat hm1 psi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (pv : ℤ) • 1 := by rw [hUinv_mul]
  -- Map `y ↦ M_invZᵀ *ᵥ y` gives exact `ℤ`-bijection `{y ≠ 0} ≃ {w ≠ 0 ∧ dualSuperlatticePred pv (zOfPsi psiZ) w}`
  have hmap_dual : ∀ y : Fin m → ℤ, dualSuperlatticePred pv (zOfPsi psiZ) (M_invZᵀ.mulVec y) := fun y => by
    unfold dualSuperlatticePred
    set lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hz_eq : ∀ i : Fin m, (superBasisMat m pv psi i lastIdx : ZMod pv) = zOfPsi psiZ i := fun i => by
      dsimp only [superBasisMat, zOfPsi, psiZ, lastIdx]
      by_cases hi : i.val + 1 < m
      · rw [ite_eq_right (by omega), ite_eq_left hi, ite_eq_right (by omega)]; push_cast; rfl
      · rw [ite_eq_right (by omega), ite_eq_right hi, ite_eq_left (by have := i.isLt; omega)]; push_cast; rfl
    have hdot_Z : (∑ i : Fin m, M_invZᵀ.mulVec y i * superBasisMat m pv psi i lastIdx) =
        (pv : ℤ) * (U_invᵀ.mulVec y lastIdx) := by
      have h1 : (∑ i : Fin m, M_invZᵀ.mulVec y i * superBasisMat m pv psi i lastIdx) =
          ((superBasisMat m pv psi)ᵀ * M_invZᵀ).mulVec y lastIdx := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ← Matrix.transpose_mul]
      have hprod : M_invZ * superBasisMat m pv psi = (pv : ℤ) • U_inv := by
        calc M_invZ * superBasisMat m pv psi = U_inv * (superInvMat m pv psi * superBasisMat m pv psi) := by
                dsimp only [M_invZ]; rw [Matrix.mul_assoc]
          _ = (pv : ℤ) • U_inv := by rw [superInvMat_mul_superBasisMat hm1 psi, Matrix.mul_smul, Matrix.mul_one]
      rw [hprod, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hcast : ((∑ i : Fin m, M_invZᵀ.mulVec y i * superBasisMat m pv psi i lastIdx : ℤ) : ZMod pv) =
        ∑ i : Fin m, (M_invZᵀ.mulVec y i : ZMod pv) * zOfPsi psiZ i := by
      push_cast; exact Finset.sum_congr rfl fun i _ => by rw [hz_eq i]
    rw [← hcast, hdot_Z]; push_cast; simp only [ZMod.natCast_self, zero_mul]
  have hmap_nz : ∀ y : Fin m → ℤ, y ≠ 0 → M_invZᵀ.mulVec y ≠ 0 := fun y hy h0 => by
    have h1 := congrArg (M_Zᵀ.mulVec) h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMinv_mul,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    apply hy; funext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hpvZ
  have hinv_dvd : ∀ w : Fin m → ℤ, dualSuperlatticePred pv (zOfPsi psiZ) w →
      ∀ j : Fin m, (pv : ℤ) ∣ (M_Zᵀ.mulVec w) j := fun w hw j => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcol : (M_Zᵀ.mulVec w) j = ∑ i : Fin m, w i * (M_Z.mulVec (Pi.single j 1)) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j (fun x _ hx => by rw [Pi.single_eq_of_ne hx, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one, mul_comm]
    have hmem := superBasisMat_mulVec_mem_span (pv := pv) hm1 psi (Uᵀ.mulVec (Pi.single j 1))
    rcases hmem with ⟨c, hc⟩
    have hMz_eq : M_Z.mulVec (Pi.single j 1) = (superBasisMat m pv psi).mulVec (Uᵀ.mulVec (Pi.single j 1)) := by
      dsimp only [M_Z]; rw [Matrix.mulVec_mulVec]
    rw [hcol, hMz_eq]
    push_cast
    have hterm : ∀ i : Fin m, ((w i : ZMod pv) * (((superBasisMat m pv psi).mulVec (Uᵀ.mulVec (Pi.single j 1)) i : ℤ) : ZMod pv)) =
        c * ((w i : ZMod pv) * zOfPsi psiZ i) := fun i => by
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hw, mul_zero]
  -- Exact vector equality `(B_sup⁻¹)ᵀ *ᵥ liftZ y = (B_norm⁻¹)ᵀ *ᵥ liftZ (M_invZᵀ *ᵥ y)`
  have hvec_eq : ∀ y : Fin m → ℤ,
      (B_sup⁻¹)ᵀ.mulVec (liftZ y) = (B_norm⁻¹)ᵀ.mulVec (liftZ (M_invZᵀ.mulVec y)) := fun y => by
    have hMinv_R : (M_Z.map (Int.cast : ℤ → ℝ)) * (M_invZ.map (Int.cast : ℤ → ℝ)) =
        (pv : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      have hij := congrFun (congrFun hM_mul i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply] at hij ⊢
      have hR : ((∑ k : Fin m, M_Z i k * M_invZ k j : ℤ) : ℝ) = (((pv : ℤ) * if i = j then 1 else 0 : ℤ) : ℝ) := by
        exact_mod_cast hij
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using hR
    have hB_inv_mul : B_sup * ((M_invZ.map (Int.cast : ℤ → ℝ)) * B_norm⁻¹) = 1 := by
      dsimp only [B_sup]
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M_Z.map _), hMinv_R,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetN),
          smul_smul, one_div_mul_cancel hpvR.ne', one_smul]
    have hBsup_inv : B_sup⁻¹ = (M_invZ.map (Int.cast : ℤ → ℝ)) * B_norm⁻¹ := by
      calc B_sup⁻¹ = B_sup⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = B_sup⁻¹ * (B_sup * ((M_invZ.map (Int.cast : ℤ → ℝ)) * B_norm⁻¹)) := by rw [hB_inv_mul]
        _ = (B_sup⁻¹ * B_sup) * ((M_invZ.map (Int.cast : ℤ → ℝ)) * B_norm⁻¹) := by rw [Matrix.mul_assoc]
        _ = (M_invZ.map (Int.cast : ℤ → ℝ)) * B_norm⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetS), Matrix.one_mul]
    rw [hBsup_inv, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    congr 1; funext i
    simp only [liftZ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  -- Build the exact `Equiv` on subtypes and rewrite the `tsum`
  let e : ({y : Fin m → ℤ | y ≠ 0} : Set (Fin m → ℤ)) ≃
      ({w : Fin m → ℤ | w ≠ 0 ∧ dualSuperlatticePred pv (zOfPsi psiZ) w} : Set (Fin m → ℤ)) :=
    { toFun := fun y => ⟨M_invZᵀ.mulVec y.val, hmap_nz y.val y.property, hmap_dual y.val⟩
      invFun := fun w => ⟨fun j => (M_Zᵀ.mulVec w.val) j / (pv : ℤ), fun h0 => by
        apply w.property.1
        have hMZ0 : M_Zᵀ.mulVec w.val = 0 := funext fun j => by
          obtain ⟨q, hq⟩ := hinv_dvd w.val w.property.2 j
          have hj0 : (M_Zᵀ.mulVec w.val) j / (pv : ℤ) = 0 := congrFun h0 j
          rw [hq, Int.mul_ediv_cancel_left _ hpvZ] at hj0
          rw [hq, hj0, mul_zero]; rfl
        have h1 := congrArg M_invZᵀ.mulVec hMZ0
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM_mul,
            Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        funext i; have hi := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left hpvZ⟩
      left_inv := fun y => Subtype.ext <| funext fun j => by
        dsimp only
        have h1 : M_Zᵀ.mulVec (M_invZᵀ.mulVec y.val) = (pv : ℤ) • y.val := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMinv_mul,
              Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [h1, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ hpvZ]
      right_inv := fun w => Subtype.ext <| by
        have h1 : M_Zᵀ.mulVec w.val = (pv : ℤ) • (fun j => (M_Zᵀ.mulVec w.val) j / (pv : ℤ)) := funext fun j => by
          obtain ⟨q, hq⟩ := hinv_dvd w.val w.property.2 j
          simp only [Pi.smul_apply, smul_eq_mul, hq, Int.mul_ediv_cancel_left _ hpvZ]
        have h2 : M_invZᵀ.mulVec (M_Zᵀ.mulVec w.val) = (pv : ℤ) • w.val := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM_mul,
              Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [h1, Matrix.mulVec_smul] at h2
        funext i; have hi := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        exact mul_left_cancel₀ hpvZ hi }
  unfold dualGaussianMassNonzero
  rw [← tsum_subtype_eq_of_support_subset (s := {y : Fin m → ℤ | y ≠ 0})
        (fun y hy => by simp only [Function.mem_support, ne_eq] at hy; intro h0; exact hy (ite_eq_left h0)),
      ← tsum_subtype_eq_of_support_subset (s := {w : Fin m → ℤ | w ≠ 0 ∧ dualSuperlatticePred pv (zOfPsi psiZ) w})
        (fun w hw => by simp only [Function.mem_support, ne_eq] at hw; by_contra h0; exact hw (ite_eq_right h0))]
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun y => ?_
  dsimp only [e]
  rw [ite_eq_right y.property, ite_eq_left ⟨hmap_nz y.val y.property, hmap_dual y.val⟩, hvec_eq y.val]; rfl

-- =====================================================================
-- Section 2: Upper-Triangular Dual Norm Lower Bound & `p`-Scaled Tail
-- =====================================================================

/-- For any upper-triangular `R` with positive diagonal `≤ Bmax`, every nonzero `u ∈ ℤ^m`
satisfies `‖(R⁻¹)ᵀ u‖² ≥ (1 / Bmax)²`. -/
theorem upperTri_dual_vecSqNorm_ge {m : Nat} (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) {Bmax : ℝ} (hBmax : 0 < Bmax)
    (hle : ∀ i, R i i ≤ Bmax) (u : Fin m → ℤ) (hu : u ≠ 0) :
    (1 / Bmax) ^ 2 ≤ vecSqNorm ((R⁻¹)ᵀ.mulVec (liftZ u)) := by
  have hdet : R.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
  set v : Fin m → ℝ := (R⁻¹)ᵀ.mulVec (liftZ u)
  have hRv : Rᵀ.mulVec v = liftZ u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.transpose_one, Matrix.one_mulVec]
  have hex : ∃ n : Nat, ∃ hn : n < m, u ⟨n, hn⟩ ≠ 0 := by
    by_contra hall
    apply hu; funext i; by_contra hne; exact hall ⟨i.val, i.isLt, hne⟩
  classical
  set n0 := Nat.find hex
  have hn0_spec := Nat.find_spec hex
  obtain ⟨hn0_lt, hu0⟩ := hn0_spec
  have hprev_u : ∀ j : Fin m, j.val < n0 → u j = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex hj ⟨j.isLt, hne⟩
  -- Strong induction: `v j = 0` for all `j.val < n0`
  have hprev_v : ∀ r : Nat, ∀ hr : r < m, r < n0 → v ⟨r, hr⟩ = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr hrlt
      have hrow := congrFun hRv ⟨r, hr⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, liftZ, hprev_u ⟨r, hr⟩ hrlt, Int.cast_zero] at hrow
      rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin m)] at hrow
      · exact (mul_eq_zero.mp hrow).resolve_left (hpos ⟨r, hr⟩).ne'
      · intro k _ hkr
        by_cases hlt : k.val < r
        · rw [ih k.val hlt k.isLt (by omega), mul_zero]
        · have hgt : (⟨r, hr⟩ : Fin m) < k := Fin.lt_def.mpr (by dsimp only; have : k.val ≠ r := fun h => hkr (Fin.ext h); omega)
          rw [hR hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- At index `n0`: `R n0 n0 * v n0 = (u n0 : ℝ)`
  have hrow0 := congrFun hRv ⟨n0, hn0_lt⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, liftZ] at hrow0
  rw [Finset.sum_eq_single (⟨n0, hn0_lt⟩ : Fin m)] at hrow0
  · have hu1 : (1 : ℝ) ≤ |(u ⟨n0, hn0_lt⟩ : ℝ)| := by
      have : (1 : ℤ) ≤ |u ⟨n0, hn0_lt⟩| := Int.one_le_abs hu0
      exact_mod_cast this
    have hv_ge : 1 / Bmax ≤ |v ⟨n0, hn0_lt⟩| := by
      have h1 : R ⟨n0, hn0_lt⟩ ⟨n0, hn0_lt⟩ * |v ⟨n0, hn0_lt⟩| = |(u ⟨n0, hn0_lt⟩ : ℝ)| := by
        rw [← abs_of_pos (hpos ⟨n0, hn0_lt⟩), ← abs_mul, hrow0]
      have h2 : (1 : ℝ) ≤ Bmax * |v ⟨n0, hn0_lt⟩| :=
        hu1.trans (h1 ▸ mul_le_mul_of_nonneg_right (hle ⟨n0, hn0_lt⟩) (abs_nonneg _))
      rwa [div_le_iff₀ hBmax, mul_comm]
    have hsq : (1 / Bmax) ^ 2 ≤ (v ⟨n0, hn0_lt⟩) ^ 2 := by
      rw [← sq_abs (v ⟨n0, hn0_lt⟩)]; exact pow_le_pow_left₀ (by positivity) hv_ge 2
    exact hsq.trans (Finset.single_le_sum (f := fun i : Fin m => (v i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨n0, hn0_lt⟩ : Fin m)))
  · intro k _ hkn
    by_cases hlt : k.val < n0
    · rw [hprev_v k.val k.isLt hlt, mul_zero]
    · have hgt : (⟨n0, hn0_lt⟩ : Fin m) < k := Fin.lt_def.mpr (by dsimp only; have : k.val ≠ n0 := fun h => hkn (Fin.ext h); omega)
      rw [hR hgt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 3rd-order Taylor bound on the `p`-scaled dual tail:
`∑'_{u ≠ 0} ρ_{1/t}((R⁻¹)ᵀ (p u)) ≤ 10^{-6}` whenever `p ≥ 257`, `t ≥ 8/10`, `R i i ≤ 65/10`,
and `dualGaussianMassNonzero R t ≤ cDual * p` with `cDual ≤ 1`. -/
theorem dual_p_scaled_tail_le {m pv : Nat} (hpv : 257 ≤ pv)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.IsUpperTriangular)
    (hpos : ∀ i, 0 < R i i) (hle : ∀ i, R i i ≤ 65 / 10)
    {t cDual : ℝ} (ht : 8 / 10 ≤ t) (hcDual : cDual ≤ 1)
    (hdual : dualGaussianMassNonzero R t ≤ cDual * (pv : ℝ)) :
    (∑' u : Fin m → ℤ,
      if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ (fun i => (pv : ℤ) * u i)))) ≤
      5 / 10 ^ 7 := by
  have hdet : R.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
  have hinvT_det : ((R⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have ht_pos : 0 < t := by linarith only [ht]
  have hpvR : (257 : ℝ) ≤ (pv : ℝ) := by exact_mod_cast hpv
  have hpv_pos : (0 : ℝ) < (pv : ℝ) := by linarith only [hpvR]
  have hsum_all : Summable (fun u : Fin m → ℤ =>
      if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ u))) := by
    have h0 : Summable (fun u : Fin m → ℤ => gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ u))) := by
      simpa only [add_zero] using summable_latticeGaussian (R⁻¹)ᵀ hinvT_det (one_div_pos.mpr ht_pos) 0
    exact Summable.of_nonneg_of_le (fun u => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (fun u => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]) h0
  set C : ℝ := 546750 / (pv : ℝ) ^ 6
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ u : Fin m → ℤ,
      (if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ (fun i => (pv : ℤ) * u i)))) ≤
        C * (if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ u))) := fun u => by
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte, mul_zero, le_refl]
    · simp only [hu, ↓reduceIte]
      have hsmul : (R⁻¹)ᵀ.mulVec (liftZ (fun i => (pv : ℤ) * u i)) = (pv : ℝ) • ((R⁻¹)ᵀ.mulVec (liftZ u)) := by
        have hl : liftZ (fun i => (pv : ℤ) * u i) = (pv : ℝ) • liftZ u := funext fun i => by
          simp only [liftZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        rw [hl, Matrix.mulVec_smul]
      rw [hsmul]
      set nv := vecSqNorm ((R⁻¹)ᵀ.mulVec (liftZ u))
      have hnv : (1 / (65 / 10 : ℝ)) ^ 2 ≤ nv := upperTri_dual_vecSqNorm_ge R hR hpos (by norm_num) hle u hu
      have hfac : gaussianRho (1 / t) ((pv : ℝ) • ((R⁻¹)ᵀ.mulVec (liftZ u))) =
          Real.exp (-Real.pi * t ^ 2 * ((pv : ℝ) ^ 2 - 1) * nv) * gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ u)) := by
        unfold gaussianRho; rw [vecSqNorm_smul, ← Real.exp_add]; congr 1
        field_simp [ht_pos.ne']; ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianRho_pos _ _).le
      set x : ℝ := Real.pi * t ^ 2 * ((pv : ℝ) ^ 2 - 1) * nv
      have hpi3 : (3 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d2; linarith
      have hx_ge : (pv : ℝ) ^ 2 / 45 ≤ x := by
        have ht2 : (16 / 25 : ℝ) ≤ t ^ 2 := by nlinarith only [ht]
        have hp2 : (pv : ℝ) ^ 2 / 2 ≤ (pv : ℝ) ^ 2 - 1 := by nlinarith only [hpvR]
        have hnv' : (4 / 169 : ℝ) ≤ nv := by linarith only [hnv]
        have hp2_nn : 0 ≤ (pv : ℝ) ^ 2 - 1 := by nlinarith only [hpvR]
        dsimp only [x]
        have h1 : (3 : ℝ) * (16 / 25) * ((pv : ℝ) ^ 2 / 2) * (4 / 169) ≤
            Real.pi * t ^ 2 * ((pv : ℝ) ^ 2 - 1) * nv :=
          mul_le_mul (mul_le_mul (mul_le_mul hpi3 ht2 (by norm_num) (by linarith only [hpi3]))
            hp2 (by positivity) (by positivity)) hnv' (by norm_num) (mul_nonneg (by positivity) hp2_nn)
        have h2 : (pv : ℝ) ^ 2 / 45 ≤ (3 : ℝ) * (16 / 25) * ((pv : ℝ) ^ 2 / 2) * (4 / 169) := by
          have : (pv : ℝ) ^ 2 ≥ 0 := sq_nonneg _
          linarith only [this]
        exact h2.trans h1
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
      -- `exp x ≥ x^3 / 6` via `Real.sum_le_exp_of_nonneg` at `n = 4`
      have hexp_lb : x ^ 3 / 6 ≤ Real.exp x := by
        have hsum4 := Real.sum_le_exp_of_nonneg hx_pos.le 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          pow_zero, pow_one, div_one, zero_add] at hsum4
        have hnn : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
        linarith only [hsum4, hnn]
      have hneg_le : Real.exp (-x) ≤ 6 / x ^ 3 := by
        rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos 3), inv_mul_le_iff₀ (Real.exp_pos x)]
        linarith only [hexp_lb]
      have h6_le : 6 / x ^ 3 ≤ C := by
        dsimp only [C]
        have hpow : ((pv : ℝ) ^ 2 / 45) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx_ge 3
        calc 6 / x ^ 3 ≤ 6 / ((pv : ℝ) ^ 2 / 45) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
          _ = 546750 / (pv : ℝ) ^ 6 := by field_simp [hpv_pos.ne']; ring
      have hneg_eq : -Real.pi * t ^ 2 * ((pv : ℝ) ^ 2 - 1) * nv = -x := by dsimp only [x]; ring
      rw [hneg_eq]; exact hneg_le.trans h6_le
  have hsum_lhs : Summable (fun u : Fin m → ℤ =>
      if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ (fun i => (pv : ℤ) * u i)))) :=
    Summable.of_nonneg_of_le (fun u => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      hpt (hsum_all.mul_left C)
  have htsum_le : (∑' u : Fin m → ℤ,
      if u = 0 then (0 : ℝ) else gaussianRho (1 / t) ((R⁻¹)ᵀ.mulVec (liftZ (fun i => (pv : ℤ) * u i)))) ≤
      C * dualGaussianMassNonzero R t := by
    have h := hsum_lhs.tsum_le_tsum hpt (hsum_all.mul_left C)
    rw [tsum_mul_left] at h
    refine h.trans (le_of_eq (congrArg (C * ·) (tsum_congr fun u => ?_)))
    by_cases hu : u = 0 <;> simp only [hu, ↓reduceIte]
  refine htsum_le.trans ((mul_le_mul_of_nonneg_left hdual hC_nn).trans ?_)
  dsimp only [C]
  have hp5 : (257 : ℝ) ^ 5 ≤ (pv : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hpvR 5
  have hle1 : 546750 / (pv : ℝ) ^ 6 * (cDual * (pv : ℝ)) ≤ 546750 / (pv : ℝ) ^ 5 := by
    have hrew : 546750 / (pv : ℝ) ^ 6 * (cDual * (pv : ℝ)) = (546750 * cDual) / (pv : ℝ) ^ 5 := by
      field_simp [hpv_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith only [hcDual]) (pow_nonneg hpv_pos.le 5)
  refine hle1.trans ?_
  rw [div_le_div_iff₀ (pow_pos hpv_pos 5) (by norm_num)]
  nlinarith only [hp5]

-- =====================================================================
-- Section 3: Master `GoodPsi` Event & `prEvent_drawPsi_good_miss_le`
-- =====================================================================

/-- Kernel-certified Proth table bounds for all active `(m, pIdx)` pairs across `40 ≤ m ≤ 65`. -/
theorem prothPrime_active_bounds :
    ∀ mIdx : Fin 26, ∀ pIdx : Fin 144,
      let m := 40 + mIdx.val
      let e := prothPrimeTable.getD pIdx.val ⟨1, 6, 3⟩
      let Lp := Nat.log2 e.val + 1
      257 ≤ e.val ∧ 1 ≤ Lp ∧ Lp ≤ 192 ∧ 2 ^ (Lp - 1) < e.val ∧ e.val ≤ 2 ^ Lp ∧
      (pIdx.val < (dimParams m).jMax → e.val ≤ 2 ^ (dimEntry m).pLog2H) := by
  decide

/-- Exact `GoodPsi` event on `xs : List Nat` for `normGS B_act hmk` at scale `t_real` with threshold `e0`:
1. `xs` is nonzero of length `m` with coordinates `< pv`,
2. Dual smoothing mass of `M_0(zOfPsi psiZ)` at `t_real` is `≤ e0`, AND
3. No nonzero proper superlattice vector has length `≤ 1251 / 10000` (so Step 1 cannot abort!). -/
def GoodPsi {k m : Nat} (hmk : m ≤ k) (B_act : Fin k → Fin k → Int)
    (pv : Nat) (t_real e0 : ℝ) (xs : List Nat) : Prop :=
  let B_norm := normGS B_act hmk
  let psiZ : Fin m → ZMod pv := fun j => (xs.getD j.val 0 : ZMod pv)
  xs.length = m ∧ (∃ x ∈ xs, x ≠ 0) ∧ (∀ x ∈ xs, x < pv) ∧
  (∑' w : Fin m → ℤ,
    if w ≠ 0 ∧ dualSuperlatticePred pv (zOfPsi psiZ) w then
      gaussianRho (1 / t_real) ((B_norm⁻¹)ᵀ.mulVec (liftZ w))
    else 0) ≤ e0 ∧
  ¬(∃ y : Fin m → ℤ, primalSuperlatticeMem pv (zOfPsi psiZ) y ∧
      vecSqNorm (((1 : ℝ) / (pv : ℝ)) • B_norm.mulVec (liftZ y)) ≤ ((1251 : ℝ) / 10000) ^ 2)

/-- **Master `drawPsiCoords` Failure Bound (`prEvent_drawPsi_good_miss_le`):**
For ANY active `(m, pIdx)` with `Step0MathData`, `1/100 ≤ e0`, `0 ≤ cDual ≤ 1`,
`dualGaussianMassNonzero (normGS B_act hmk) t_real ≤ cDual * pv`, and `t_real ≥ 8/10`,
the probability that `drawPsiCoords pv (Nat.log2 pv + 1) m` fails to produce
`some xs` satisfying `GoodPsi ... t_real e0` is `≤ ENNReal.ofReal (cDual / e0 + 1 / 1000)`! -/
theorem prEvent_drawPsi_good_miss_le {k m detSqFp32 pIdx : Nat}
    {basis : HermiteSVP.Basis k} {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    (H : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hpIdx : pIdx < (dimParams m).jMax)
    {t_real e0 cDual : ℝ} (ht8 : 8 / 10 ≤ t_real)
    (he0 : 1 / 100 ≤ e0) (hcDual_nn : 0 ≤ cDual) (hcDual_le1 : cDual ≤ 1)
    (hdual : dualGaussianMassNonzero (normGS B_act H.hmk) t_real ≤
      cDual * ((prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val : ℝ)) :
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let Lp := Nat.log2 e.val + 1
    Pr{let o ← drawPsiCoords e.val Lp m}[
      match o with
      | none => True
      | some xs => ¬GoodPsi H.hmk B_act e.val t_real e0 xs] ≤ ENNReal.ofReal (cDual / e0 + 1 / 10000) := by
  intro e Lp
  classical
  by_cases hlt1 : cDual / e0 + 1 / 10000 ≤ 1
  swap
  · have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cDual / e0 + 1 / 10000) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_of_not_ge hlt1)
    let _ : MeasurableSpace (Option (List Nat)) := ⊤
    have : DiscreteMeasurableSpace (Option (List Nat)) := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete]
    exact MeasureTheory.prob_le_one.trans hge1
  have he0_pos : 0 < e0 := by linarith only [he0]
  have hm40 : 40 ≤ m := H.hm40
  have hm65 : m ≤ 65 := le_trans H.hmk H.hk65
  have hm1 : 1 ≤ m := by omega
  have hdv := dimParams_all_valid ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hdv
  have hp144 : pIdx < 144 := lt_of_lt_of_le hpIdx hdv.2.2.2.2.1
  have hpb := prothPrime_active_bounds ⟨m - 40, by omega⟩ ⟨pIdx, hp144⟩
  simp only [show 40 + (m - 40) = m by omega] at hpb
  have hp257 : 257 ≤ e.val := hpb.1
  have hLp1 : 1 ≤ Lp := hpb.2.1
  have hLp192 : Lp ≤ 192 := hpb.2.2.1
  have hLpLo : 2 ^ (Lp - 1) < e.val := hpb.2.2.2.1
  have hLpHi : e.val ≤ 2 ^ Lp := hpb.2.2.2.2.1
  have hpHi : pIdx < (dimParams m).jMax → e.val ≤ 2 ^ (dimEntry m).pLog2H := hpb.2.2.2.2.2
  have hpHi' : e.val ≤ 2 ^ (dimEntry m).pLog2H := hpHi hpIdx
  have hpPrime : Nat.Prime e.val := by
    have hmem : e ∈ prothPrimeTable := by
      dsimp only [e]
      have hlen : pIdx < prothPrimeTable.length := by rw [prothPrimeTable_length]; exact hp144
      simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      exact List.getElem_mem hlen
    exact prothPrimeTable_all_prime e hmem
  have : NeZero e.val := ⟨hpPrime.ne_zero⟩
  set B_norm := normGS B_act H.hmk
  have hR_tri : B_norm.IsUpperTriangular := normGS_isUpperTriangular B_act H.hmk
  have hR_pos : ∀ i : Fin m, 0 < B_norm i i := normGS_diag_pos H.hmk H.hB_det
  have hdet1 : |B_norm.det| = 1 := normGS_abs_det_eq_one hm1 H.hmk H.hB_det
  have hdet : B_norm.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  -- Diagonal upper bound `B_norm i i ≤ (dimEntry m).bNum / 10000 ≤ 65 / 10`
  have hb_lt := exp_bmaxLogBound_lt_bNum hm40 hm65
  have hdiag_bnum : ∀ i : Fin m, B_norm i i ≤ ((dimEntry m).bNum : ℝ) / 10000 := fun i => by
    dsimp only [B_norm]; rw [normGS_diag]
    have hprod_pos : 0 < ∏ t ∈ Finset.range m, gsSqR B_act t :=
      Finset.prod_pos fun t _ => gsSqR_pos H.hB_det t
    have hdet_pos : 0 < Real.sqrt ((∏ t ∈ Finset.range m, gsSqR B_act t) ^ ((1 : ℝ) / (m : ℝ))) :=
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hprod_pos _)
    rw [div_le_iff₀ hdet_pos]
    exact (H.hB_bmax i.val i.isLt).trans (mul_le_mul_of_nonneg_right hb_lt.le hdet_pos.le)
  have hbNum_le : ((dimEntry m).bNum : ℝ) / 10000 ≤ 65 / 10 := by
    have hall : ∀ idx : Fin 26, (dimEntry (40 + idx.val)).bNum ≤ 65000 := by decide
    have h := hall ⟨m - 40, by omega⟩
    simp only [show 40 + (m - 40) = m by omega] at h
    have hR : ((dimEntry m).bNum : ℝ) ≤ 65000 := by exact_mod_cast h
    linarith only [hR]
  have hdiag_65 : ∀ i : Fin m, B_norm i i ≤ 65 / 10 := fun i => (hdiag_bnum i).trans hbNum_le
  -- 1) Dual Markov bound (`≤ 381 / 1000`) via `superlattice_dual_markov_zOfPsi`
  let fDual : (Fin m → ℤ) → ℝ := fun w =>
    if w = 0 then 0 else gaussianRho (1 / t_real) ((B_norm⁻¹)ᵀ.mulVec (liftZ w))
  have hinvT_det : ((B_norm⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have ht_pos : 0 < t_real := by linarith only [ht8]
  have hf_nn : ∀ w, 0 ≤ fDual w := fun w => by dsimp only [fDual]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]
  have hf_sum : Summable fDual := by
    have h0 : Summable (fun w : Fin m → ℤ => gaussianRho (1 / t_real) ((B_norm⁻¹)ᵀ.mulVec (liftZ w))) := by
      simpa only [add_zero] using summable_latticeGaussian (B_norm⁻¹)ᵀ hinvT_det (one_div_pos.mpr ht_pos) 0
    exact Summable.of_nonneg_of_le hf_nn (fun w => by dsimp only [fDual]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]) h0
  have hptail := dual_p_scaled_tail_le hp257 B_norm hR_tri hR_pos hdiag_65 ht8 hcDual_le1 hdual
  have hpm_ge : 257 ^ 40 ≤ e.val ^ m := by
    calc 257 ^ 40 ≤ e.val ^ 40 := Nat.pow_le_pow_left hp257 40
      _ ≤ e.val ^ m := Nat.pow_le_pow_right (by omega) hm40
  have hpm_109 : 10 ^ 9 ≤ e.val ^ m := le_trans (by decide : 10 ^ 9 ≤ 257 ^ 40) hpm_ge
  have hE_le : (∑' u : Fin m → ℤ, fDual (fun i => (e.val : ℤ) * u i)) +
      (((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * (∑' w : Fin m → ℤ, fDual w) ≤
      (cDual / e0 + 6 / 100000) * e0 := by
    have hterm1 : (∑' u : Fin m → ℤ, fDual (fun i => (e.val : ℤ) * u i)) ≤ 5 / 10 ^ 7 := by
      refine (le_of_eq (tsum_congr fun u => ?_)).trans hptail
      dsimp only [fDual]
      by_cases hu : u = 0
      · have hpu : (fun i => (e.val : ℤ) * u i) = 0 := funext fun i => by rw [hu]; simp only [Pi.zero_apply, mul_zero]
        rw [ite_eq_left hpu, ite_eq_left hu]
      · have hpu : (fun i => (e.val : ℤ) * u i) ≠ 0 := fun h0 => hu (funext fun i => by
          have hi := congrFun h0 i; simp only [Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (by omega)))
        rw [ite_eq_right hpu, ite_eq_right hu]
    have hsum_eq : (∑' w : Fin m → ℤ, fDual w) = dualGaussianMassNonzero B_norm t_real := rfl
    have hrat_le : (((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * (e.val : ℝ) ≤ 1 + 2 / 10 ^ 9 := by
      have hden_pos : (0 : ℝ) < ((e.val ^ m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < e.val ^ m - 1 by omega)
      have hsub : ((e.val ^ m - 1 : Nat) : ℝ) = ((e.val ^ m : Nat) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ e.val ^ m), Nat.cast_one]
      have hnum : ((e.val ^ (m - 1) : Nat) : ℝ) * (e.val : ℝ) = ((e.val ^ m : Nat) : ℝ) := by
        rw [← Nat.cast_mul, ← pow_succ, show m - 1 + 1 = m by omega]
      rw [div_mul_eq_mul_div, hnum, div_le_iff₀ hden_pos, hsub]
      have h109 : (10 ^ 9 : ℝ) ≤ ((e.val ^ m : Nat) : ℝ) := by exact_mod_cast hpm_109
      linarith only [h109]
    have hterm2 : (((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * (∑' w : Fin m → ℤ, fDual w) ≤
        cDual * (1 + 2 / 10 ^ 9) := by
      rw [hsum_eq]
      calc (((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * dualGaussianMassNonzero B_norm t_real
          ≤ (((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * (cDual * (e.val : ℝ)) :=
            mul_le_mul_of_nonneg_left hdual (by positivity)
        _ = cDual * ((((e.val ^ (m - 1) : Nat) : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)) * (e.val : ℝ)) := by ring
        _ ≤ cDual * (1 + 2 / 10 ^ 9) := mul_le_mul_of_nonneg_left hrat_le hcDual_nn
    have hrhs : (cDual / e0 + 6 / 100000) * e0 = cDual + (6 / 100000) * e0 := by field_simp [he0_pos.ne']
    rw [hrhs]
    nlinarith only [hterm1, hterm2, hcDual_le1, he0]
  have hmarkov := superlattice_dual_markov_zOfPsi hpPrime hm1 fDual hf_nn hf_sum he0_pos hE_le
  -- 2) Anti-concentration bound (`≤ 2 / 10^17`) via `superlattice_anticoncentration_zOfPsi` + `anticonc_dim_r1251_le_1e17`
  have hanti_raw := superlattice_anticoncentration_zOfPsi hpPrime hm1 B_norm hdet (by norm_num : (0 : ℝ) < 1251 / 10000)
  have hanti_le : (((nonzeroZMod e.val m).filter fun ψ =>
      ∃ y : Fin m → ℤ, primalSuperlatticeMem e.val (zOfPsi ψ) y ∧
        vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) ≤ ((1251 : ℝ) / 10000) ^ 2).card : ℝ) /
      ((e.val ^ m - 1 : Nat) : ℝ) ≤ 2 / 10 ^ 17 := by
    set sA : ℝ := ((1251 : ℝ) / 10000) * Real.sqrt (2 * Real.pi / (m : ℝ))
    have hsA_pos : 0 < sA := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hpR_pos : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast (show 0 < e.val by omega)
    have hlat_le : latticeGaussianMass (B_norm⁻¹)ᵀ (1 / ((e.val : ℝ) * sA)) 0 ≤
        (1 + (((dimEntry m).bNum : ℝ) / 10000) / ((e.val : ℝ) * sA)) ^ m := by
      have h1 := one_add_dualMass_le_prod B_norm B_norm hdet hR_tri hR_pos rfl (mul_pos hpR_pos hsA_pos)
      have hlat_eq : latticeGaussianMass (B_norm⁻¹)ᵀ (1 / ((e.val : ℝ) * sA)) 0 =
          1 + dualGaussianMassNonzero B_norm ((e.val : ℝ) * sA) := by
        unfold latticeGaussianMass dualGaussianMassNonzero
        have hsum := summable_latticeGaussian (B_norm⁻¹)ᵀ hinvT_det (one_div_pos.mpr (mul_pos hpR_pos hsA_pos)) 0
        rw [hsum.tsum_eq_add_tsum_ite 0]
        have hl0 : liftZ (0 : Fin m → ℤ) = 0 := funext fun _ => by simp only [liftZ, Pi.zero_apply, Int.cast_zero]
        simp only [add_zero, hl0, Matrix.mulVec_zero, gaussianRho_zero]
      rw [hlat_eq]
      refine h1.trans ?_
      calc (∏ i : Fin m, (1 + B_norm i i / ((e.val : ℝ) * sA)))
          ≤ ∏ _i : Fin m, (1 + (((dimEntry m).bNum : ℝ) / 10000) / ((e.val : ℝ) * sA)) :=
            Finset.prod_le_prod₀ (fun i _ => by have := hR_pos i; positivity)
              (fun i _ => add_le_add_right (div_le_div_of_nonneg_right (hdiag_bnum i) (mul_pos hpR_pos hsA_pos).le) 1)
        _ = (1 + (((dimEntry m).bNum : ℝ) / 10000) / ((e.val : ℝ) * sA)) ^ m := by
            rw [Finset.prod_const, Finset.card_fin]
    have h17 := anticonc_dim_r1251_le_1e17 hm40 hm65 hp257 hpHi'
    have hpr_le2 : (e.val : ℝ) / ((e.val - 1 : Nat) : ℝ) ≤ 2 := by
      have hden : (0 : ℝ) < ((e.val - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < e.val - 1 by omega)
      rw [div_le_iff₀ hden]; have hsub : ((e.val - 1 : Nat) : ℝ) = (e.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h257 : (257 : ℝ) ≤ (e.val : ℝ) := by exact_mod_cast hp257
      linarith only [hsub, h257]
    refine hanti_raw.trans ?_
    rw [hdet1, div_one]
    have hcore : (e.val : ℝ) * latticeGaussianMass (B_norm⁻¹)ᵀ (1 / ((e.val : ℝ) * sA)) 0 *
        (Real.sqrt (2 * Real.pi * Real.exp 1 / (m : ℝ)) * (1251 / 10000 : ℝ)) ^ m ≤ (10 : ℝ) ^ (-17 : ℤ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlat_le hpR_pos.le) (by positivity)).trans h17
    have hmul := mul_le_mul hpr_le2 hcore
      (mul_nonneg (mul_nonneg hpR_pos.le (tsum_nonneg fun _ => (gaussianRho_pos _ _).le)) (by positivity)) (by norm_num)
    have h10 : (2 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) = 2 / 10 ^ 17 := by norm_num
    linarith only [hmul, h10]
  -- 3) Union the two bad `ψ` sets and invoke `prEvent_drawPsi_bad_le`!
  let Bad1 : (Fin m → ZMod e.val) → Prop := fun ψ =>
    e0 < ∑' w : Fin m → ℤ, if dualSuperlatticePred e.val (zOfPsi ψ) w then fDual w else 0
  let Bad2 : (Fin m → ZMod e.val) → Prop := fun ψ =>
    ∃ y : Fin m → ℤ, primalSuperlatticeMem e.val (zOfPsi ψ) y ∧
      vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) ≤ ((1251 : ℝ) / 10000) ^ 2
  let Bad : (Fin m → ZMod e.val) → Prop := fun ψ => Bad1 ψ ∨ Bad2 ψ
  have hBad_card : (((Finset.univ.filter (fun ψ : Fin m → ZMod e.val => ψ ≠ 0 ∧ Bad ψ)).card : ℝ) /
      ((e.val ^ m - 1 : Nat) : ℝ)) ≤ cDual / e0 + 6 / 100000 + 2 / 10 ^ 17 := by
    have hsub : Finset.univ.filter (fun ψ : Fin m → ZMod e.val => ψ ≠ 0 ∧ Bad ψ) ⊆
        (nonzeroZMod e.val m).filter Bad1 ∪ (nonzeroZMod e.val m).filter Bad2 := by
      intro ψ hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, nonzeroZMod] at hψ ⊢
      rcases hψ.2 with h1 | h2
      · exact Or.inl ⟨hψ.1, h1⟩
      · exact Or.inr ⟨hψ.1, h2⟩
    have hc : (Finset.univ.filter (fun ψ : Fin m → ZMod e.val => ψ ≠ 0 ∧ Bad ψ)).card ≤
        ((nonzeroZMod e.val m).filter Bad1).card + ((nonzeroZMod e.val m).filter Bad2).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcR : ((Finset.univ.filter (fun ψ : Fin m → ZMod e.val => ψ ≠ 0 ∧ Bad ψ)).card : ℝ) ≤
        (((nonzeroZMod e.val m).filter Bad1).card : ℝ) + (((nonzeroZMod e.val m).filter Bad2).card : ℝ) := by
      exact_mod_cast hc
    have hden_pos : (0 : ℝ) < ((e.val ^ m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < e.val ^ m - 1 by omega)
    calc ((Finset.univ.filter (fun ψ : Fin m → ZMod e.val => ψ ≠ 0 ∧ Bad ψ)).card : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ)
        ≤ ((((nonzeroZMod e.val m).filter Bad1).card : ℝ) + (((nonzeroZMod e.val m).filter Bad2).card : ℝ)) /
            ((e.val ^ m - 1 : Nat) : ℝ) := div_le_div_of_nonneg_right hcR hden_pos.le
      _ = (((nonzeroZMod e.val m).filter Bad1).card : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ) +
          (((nonzeroZMod e.val m).filter Bad2).card : ℝ) / ((e.val ^ m - 1 : Nat) : ℝ) := add_div _ _ _
      _ ≤ (cDual / e0 + 6 / 100000) + 2 / 10 ^ 17 := add_le_add hmarkov hanti_le
  have hpsi_bd := prEvent_drawPsi_bad_le (δ := cDual / e0 + 6 / 100000 + 2 / 10 ^ 17)
    hLp1 hLp192 hLpLo hLpHi hm1 Bad (by positivity) (by linarith only [hlt1]) (by convert hBad_card)
  -- Relate `¬GoodPsi` on support of `drawPsiCoords` to `Bad`
  let _ : MeasurableSpace (Option (List Nat)) := ⊤
  have : DiscreteMeasurableSpace (Option (List Nat)) := ⟨fun _ => trivial⟩
  have hle_ev : Pr{let o ← drawPsiCoords e.val Lp m}[
        match o with | none => True | some xs => ¬GoodPsi H.hmk B_act e.val t_real e0 xs] ≤
      Pr{let o ← drawPsiCoords e.val Lp m}[
        match o with | none => True | some xs => ¬(∃ x ∈ xs, x ≠ 0) ∨ Bad (psiListToZMod m e.val xs)] := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
        ← lintegral_indicator_one MeasurableSet.of_discrete,
        ← lintegral_indicator_one MeasurableSet.of_discrete]
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support (drawPsiCoords e.val Lp m) _
      MeasurableSet.of_discrete fun o ho => ?_)
    cases o with
    | none => simp only [Set.indicator, Set.mem_ofPred_eq, ↓reduceIte, le_refl]
    | some xs =>
      by_cases hG : GoodPsi H.hmk B_act e.val t_real e0 xs
      · have hnm : some xs ∉ ({o : Option (List Nat) | match o with | none => True | some xs => ¬GoodPsi H.hmk B_act e.val t_real e0 xs} : Set _) := by
          simp only [Set.mem_ofPred_eq, not_not]; exact hG
        rw [Set.indicator_of_notMem hnm]; exact zero_le
      · have ⟨hlen, hlt⟩ := mem_support_drawPsiCoords_some ho
        have hBad_xs : ¬(∃ x ∈ xs, x ≠ 0) ∨ Bad (psiListToZMod m e.val xs) := by
          by_cases hnz : ∃ x ∈ xs, x ≠ 0
          · refine Or.inr ?_
            have hpsi_eq : (fun j : Fin m => (xs.getD j.val 0 : ZMod e.val)) = psiListToZMod m e.val xs := rfl
            by_contra hnbad
            apply hG
            refine ⟨hlen, hnz, hlt, ?_, ?_⟩
            · have hnb1 : ¬Bad1 (psiListToZMod m e.val xs) := fun h => hnbad (Or.inl h)
              dsimp only [Bad1] at hnb1
              rw [not_lt] at hnb1
              refine (le_of_eq (tsum_congr fun w => ?_)).trans hnb1
              rw [hpsi_eq]; dsimp only [fDual]
              by_cases hw : w = 0
              · subst hw; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, ite_self]
              · simp only [hw, ne_eq, not_false_eq_true, true_and, ↓reduceIte]; rfl
            · exact fun h => hnbad (Or.inr (hpsi_eq ▸ h))
          · exact Or.inl hnz
        have hm2 : some xs ∈ ({o : Option (List Nat) | match o with | none => True | some xs => ¬(∃ x ∈ xs, x ≠ 0) ∨ Bad (psiListToZMod m e.val xs)} : Set _) := hBad_xs
        rw [Set.indicator_of_mem hm2, Pi.one_apply]
        exact Set.indicator_le_self' (fun _ _ => zero_le) _
  -- Numeric sum: `(cDual / e0 + 3/10000 + 2/10^17) + 65 / 2^64 + 1 / 10^6 ≤ cDual / e0 + 1 / 1000`
  refine hle_ev.trans (hpsi_bd.trans ?_)
  have h1 : (m : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ 64) ≤ ENNReal.ofReal (65 / (2 : ℝ) ^ 64) := by
    have hm65E : (m : ℝ≥0∞) ≤ (65 : ℝ≥0∞) := by exact_mod_cast hm65
    have heq : ENNReal.ofReal (65 / (2 : ℝ) ^ 64) = (65 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ 64) := by
      rw [show (65 / (2 : ℝ) ^ 64) = 65 * (1 / 2 : ℝ) ^ 64 by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [heq]; exact mul_le_mul_of_nonneg_right hm65E zero_le
  have h2 : ((e.val ^ m : Nat) : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (1 / 10 ^ 9) := by
    have hleE : ((10 ^ 9 : Nat) : ℝ≥0∞) ≤ ((e.val ^ m : Nat) : ℝ≥0∞) := by exact_mod_cast hpm_109
    have heq : ENNReal.ofReal (1 / 10 ^ 9 : ℝ) = ((10 ^ 9 : Nat) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          show (10 : ℝ) ^ 9 = ((10 ^ 9 : Nat) : ℝ) by norm_num, ENNReal.ofReal_natCast, one_div]
    rw [heq]; exact ENNReal.inv_le_inv.mpr hleE
  have hsum := add_le_add (add_le_add (le_refl (ENNReal.ofReal (cDual / e0 + 6 / 100000 + 2 / 10 ^ 17))) h1) h2
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnum : (6 / 100000 : ℝ) + 2 / 10 ^ 17 + 65 / (2 : ℝ) ^ 64 + 1 / 10 ^ 9 ≤ 1 / 10000 := by norm_num
  linarith only [hnum]

end Submission.Tower
