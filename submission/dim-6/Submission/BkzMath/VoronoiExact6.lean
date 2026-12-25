import Submission.BkzMath.VoronoiExact6Simple
import Submission.BkzMath.VoronoiExact6E6Star
import Submission.BkzMath.VoronoiExact6E6

/-!
# Exact Voronoi Proof of Barnes's Constant in Dimension 6 (`γ_6^6 = 64/3`, Barnes 1957!)

Proves `exactHermite_6`: for any upper-triangular `R : Matrix (Fin 6) (Fin 6) ℝ` with positive
diagonal entries, there exists `v : Fin 6 → ℤ`, `v ≠ 0`, with
  `‖R v‖² ≤ (64 / 3)^(1 / 6) * (∏_i R_{ii}²)^(1 / 6)`.

Method: minimizes `tr(Uᵀ P_k U (Q Qᵀ))` over Barnes's 7 exact perfect forms `P_0..P_6` and
`U ∈ GL_6(ℤ)`, extracts an exact nonnegative conic decomposition of `Y = U_0 (Q Qᵀ) U_0ᵀ` over
the minimal vectors of `P_{k_0}` (via simplicial duality for `A_6, φ_6, φ_3`, direct 1-step DDM
for `φ_5`, 64-case signed-permutation switching + closed-form `K_6` edge weights for `D_6`, and
Depth-1 / Depth-2 Local-to-Global Polytope Completeness + pure-`ℤ` DDM for `E_6*` and `E_6`),
and closes by Hadamard + AM–GM (`det(R_s)² ≥ det(P_{k_0}) ≥ 3/64`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

namespace HermiteSVP.Bkz.VoronoiExact6

open scoped BigOperators Matrix
open HermiteSVP.Bkz.VoronoiExact6Engine
open HermiteSVP.Bkz.VoronoiExact6Forms
open HermiteSVP.Bkz.VoronoiExact6Simple
open HermiteSVP.Bkz.VoronoiExact6E6Star
open HermiteSVP.Bkz.VoronoiExact6E6

private theorem exactHermite_6_scaled (R_s Q_s : Matrix (Fin 6) (Fin 6) ℝ)
    (hRQ : R_s * Q_s = 1)
    (hmin_vec : ∀ v : Fin 6 → ℤ, v ≠ 0 → (1 : ℝ) ≤ ∑ i : Fin 6, (R_s.mulVec (fun j => (v j : ℝ)) i) ^ 2) :
    ((3 : ℝ) / 64) ≤ R_s.det ^ 2 := by
  obtain ⟨k0, U0, U0inv, hU0a, hU0b, hmin⟩ :=
    exists_voronoi_min (by decide : 0 < 7) P6R L6R Linv6R D6R R_s Q_s hRQ hD6R_pos hP6R_eq hLinv6R
  have hU0_rR : matZ2R U0 * matZ2R U0inv = 1 := by rw [← matZ2R_mul, hU0a, matZ2R_one]
  have hU0_det : (matZ2R U0).det ^ 2 = 1 := by
    have h1 : U0.det * U0inv.det = 1 := by
      have := congrArg Matrix.det hU0a; rwa [Matrix.det_mul, Matrix.det_one] at this
    have h2 : U0.det ^ 2 = 1 := by
      have := Int.eq_one_or_neg_one_of_mul_eq_one h1
      rcases this with h | h <;> simp [h]
    have hdetR : (matZ2R U0).det = (U0.det : ℝ) := ((Int.castRingHom ℝ).map_det U0).symm
    rw [hdetR]; exact_mod_cast h2
  have hH_min : ∀ v : Fin 6 → ℤ, v ≠ 0 →
      (1 : ℝ) ≤ ∑ i : Fin 6, ∑ j : Fin 6, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) := by
    intro v hv_ne
    let w : Fin 6 → ℤ := U0inv.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 => hv_ne (by
      have := congrArg U0.mulVec hw0; simp only [w, Matrix.mulVec_mulVec, hU0a, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this)
    have hmv : (matZ2R U0inv).mulVec (fun j => (v j : ℝ)) = fun j => (w j : ℝ) := by
      funext i; simp [w, Matrix.mulVec, dotProduct, matZ2R]
    have hquad : ∑ i : Fin 6, ∑ j : Fin 6, (v i : ℝ) * (((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) i j) * (v j : ℝ) =
        ∑ r : Fin 6, (R_s.mulVec (fun j => (w j : ℝ)) r) ^ 2 := by
      change quadVal ((matZ2R U0inv)ᵀ * (R_sᵀ * R_s) * matZ2R U0inv) (fun j => (v j : ℝ)) = _
      rw [quadVal_conj, hmv]
      have h1 : ∀ z : Fin 6 → ℝ, quadVal (R_sᵀ * R_s) z =
          ∑ r : Fin 6, (R_s.mulVec z r) ^ 2 := fun z => by
        have hq := quadVal_conj (1 : Matrix (Fin 6) (Fin 6) ℝ) R_s z
        rw [Matrix.mul_one] at hq
        rw [hq]
        unfold quadVal; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp [Matrix.one_apply, sq]
        · intro j _ hne; simp [Matrix.one_apply, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ r) h
      exact h1 (fun j => (w j : ℝ))
    rw [hquad]; exact hmin_vec w hw_ne
  let X : Matrix (Fin 6) (Fin 6) ℝ := Q_s * Q_sᵀ
  have hXsym : Xᵀ = X := by dsimp only [X]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  let Y : Matrix (Fin 6) (Fin 6) ℝ := matZ2R U0 * X * (matZ2R U0)ᵀ
  have hPY_pos : ∀ k : Fin 7, 0 < Matrix.trace (P6R k * Y) := by
    intro k
    have htr_frob : Matrix.trace (P6R k * Y) =
        frobSq (Matrix.diagonal (fun i => Real.sqrt (D6R k i)) * L6R k * matZ2R U0 * Q_s) := by
      have h1 := trace_utdu_eq_frob (L6R k) Q_s (D6R k) (hD6R_pos k) (matZ2R U0)
      rw [← hP6R_eq k] at h1
      have hcyc : Matrix.trace ((matZ2R U0)ᵀ * P6R k * matZ2R U0 * (Q_s * Q_sᵀ)) = Matrix.trace (P6R k * Y) := by
        calc Matrix.trace ((matZ2R U0)ᵀ * P6R k * matZ2R U0 * (Q_s * Q_sᵀ))
            = Matrix.trace ((matZ2R U0)ᵀ * (P6R k * matZ2R U0 * (Q_s * Q_sᵀ))) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((P6R k * matZ2R U0 * (Q_s * Q_sᵀ)) * (matZ2R U0)ᵀ) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (P6R k * Y) := by dsimp only [Y, X]; simp only [Matrix.mul_assoc]
      rw [← hcyc, h1]
    rw [htr_frob]
    let M := Matrix.diagonal (fun i => Real.sqrt (D6R k i)) * L6R k * matZ2R U0 * Q_s
    have hhad := det_sq_le_frobSq_div_pow (by decide : 0 < 6) M
    have hMdet_pos : 0 < M.det ^ 2 := by
      have hLdet : (L6R k).det = 1 := by rw [Matrix.det_of_isUpperTriangular (hL6R_ut k)]; exact Finset.prod_eq_one fun i _ => hL6R_diag k i
      have hQdet : Q_s.det ^ 2 ≠ 0 := fun h0 => by
        have h1 := congrArg Matrix.det hRQ; rw [Matrix.det_mul, Matrix.det_one] at h1
        have h2 : R_s.det ^ 2 * Q_s.det ^ 2 = 1 := by nlinarith only [h1]
        rw [h0, mul_zero] at h2; norm_num at h2
      have hMdet2 : M.det ^ 2 = (∏ i : Fin 6, D6R k i) * Q_s.det ^ 2 := by
        dsimp only [M]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hLdet, mul_one,
          mul_pow, mul_pow, hU0_det, mul_one, ← Finset.prod_pow]
        congr 1; refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hD6R_pos k i).le
      rw [hMdet2]
      exact mul_pos (Finset.prod_pos fun i _ => hD6R_pos k i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hQdet))
    by_contra hle; push Not at hle
    have hf0 : frobSq M = 0 := le_antisymm hle (frobSq_nonneg M)
    rw [hf0] at hhad; norm_num at hhad; rw [hhad] at hMdet_pos; norm_num at hMdet_pos
  have hprod_ge := hDet6_ge k0
  fin_cases k0
  · -- Form #0: `E_6` (`36` pairs, Depth-1 & Depth-2 Local-to-Global!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form0_decomp hU0a hU0b hXsym (hPY_pos 0) hmin
    have hne : ∀ r : Fin 36, E6_vs.getD r.val 0 ≠ 0 := fun r => by
      have hlt : r.val < E6_vs.length := by have := E6_basic_ok.1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact E6_basic_ok.2.2.2.2.1 _ (List.getElem_mem hlt)
    have hP : ∀ r : Fin 36, ∑ a : Fin 6, ∑ b : Fin 6, ((E6_vs.getD r.val 0) a : ℝ) * P6R 0 a b * ((E6_vs.getD r.val 0) b : ℝ) = 1 := fun r => by
      have hlt : r.val < E6_vs.length := by have := E6_basic_ok.1; omega
      have hmem : E6_vs.getD r.val 0 ∈ E6_vs := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have h := congrArg (Rat.cast : ℚ → ℝ) (E6_basic_ok.2.2.2.2.2.1 _ hmem)
      simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 0) (hL6R_diag 0) (hD6R_pos 0) (hP6R_eq 0) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 36 => E6_vs.getD r.val 0) lam hne hlam_nn hP hY_eq)
  · -- Form #1: `A_6` (simplicial!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form1_decomp hU0a hU0b hXsym hmin
    have hP : ∀ r : Fin 21, ∑ a : Fin 6, ∑ b : Fin 6, ((vs_1.getD r.val 0) a : ℝ) * P6R 1 a b * ((vs_1.getD r.val 0) b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_form1_vecs.2 r); simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 1) (hL6R_diag 1) (hD6R_pos 1) (hP6R_eq 1) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 21 => vs_1.getD r.val 0) lam check_form1_vecs.1 hlam_nn hP hY_eq)
  · -- Form #2: `D_6` (`30` roots, 64-case switching + closed-form `K_6`!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form2_decomp hU0a hU0b hXsym hmin
    have hP : ∀ r : Fin 30, ∑ a : Fin 6, ∑ b : Fin 6, (rootB6 r a : ℝ) * P6R 2 a b * (rootB6 r b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_D6_roots.2.2 r); simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 2) (hL6R_diag 2) (hD6R_pos 2) (hP6R_eq 2) hRQ hU0_rR hU0_det hH_min
      rootB6 lam check_D6_roots.1 hlam_nn hP hY_eq)
  · -- Form #3: `φ_6` (simplicial!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form3_decomp hU0a hU0b hXsym hmin
    have hP : ∀ r : Fin 21, ∑ a : Fin 6, ∑ b : Fin 6, ((vs_3.getD r.val 0) a : ℝ) * P6R 3 a b * ((vs_3.getD r.val 0) b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_form3_vecs.2 r); simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 3) (hL6R_diag 3) (hD6R_pos 3) (hP6R_eq 3) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 21 => vs_3.getD r.val 0) lam check_form3_vecs.1 hlam_nn hP hY_eq)
  · -- Form #4: `E_6*` (`27` pairs, Depth-1 & Depth-2 Local-to-Global!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form4_decomp hU0a hU0b hXsym (hPY_pos 4) hmin
    have hne : ∀ r : Fin 27, E6Star_vs.getD r.val 0 ≠ 0 := fun r => by
      have hlt : r.val < E6Star_vs.length := by have := E6Star_basic_ok.1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact E6Star_basic_ok.2.2.2.2.1 _ (List.getElem_mem hlt)
    have hP : ∀ r : Fin 27, ∑ a : Fin 6, ∑ b : Fin 6, ((E6Star_vs.getD r.val 0) a : ℝ) * P6R 4 a b * ((E6Star_vs.getD r.val 0) b : ℝ) = 1 := fun r => by
      have hlt : r.val < E6Star_vs.length := by have := E6Star_basic_ok.1; omega
      have hmem : E6Star_vs.getD r.val 0 ∈ E6Star_vs := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have h := congrArg (Rat.cast : ℚ → ℝ) (E6Star_basic_ok.2.2.2.2.2.1 _ hmem)
      simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 4) (hL6R_diag 4) (hD6R_pos 4) (hP6R_eq 4) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 27 => E6Star_vs.getD r.val 0) lam hne hlam_nn hP hY_eq)
  · -- Form #5: `φ_5` (`22` pairs, direct 1-step DDM!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form5_decomp hU0a hU0b hXsym (hPY_pos 5) hmin
    have hP : ∀ r : Fin 22, ∑ a : Fin 6, ∑ b : Fin 6, ((vs_5.getD r.val 0) a : ℝ) * P6R 5 a b * ((vs_5.getD r.val 0) b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_form5_vecs.2.1 r); simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 5) (hL6R_diag 5) (hD6R_pos 5) (hP6R_eq 5) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 22 => vs_5.getD r.val 0) lam check_form5_vecs.1 hlam_nn hP hY_eq)
  · -- Form #6: `φ_3 = A_6^(3)` (simplicial!)
    obtain ⟨lam, hlam_nn, hY_eq⟩ := form6_decomp hU0a hU0b hXsym hmin
    have hP : ∀ r : Fin 21, ∑ a : Fin 6, ∑ b : Fin 6, ((vs_6.getD r.val 0) a : ℝ) * P6R 6 a b * ((vs_6.getD r.val 0) b : ℝ) = 1 := fun r => by
      have h := congrArg (Rat.cast : ℚ → ℝ) (check_form6_vecs.2 r); simpa [P6R, matQ2R] using h
    exact hprod_ge.trans (det_ge_of_cone_decomp (by decide) (hL6R_ut 6) (hL6R_diag 6) (hD6R_pos 6) (hP6R_eq 6) hRQ hU0_rR hU0_det hH_min
      (fun r : Fin 21 => vs_6.getD r.val 0) lam check_form6_vecs.1 hlam_nn hP hY_eq)

/-- **Exact Hermite constant in dimension 6 (`γ_6^6 = 64/3`, i.e. `γ_6² ≤ (64/3)^(1/6)`, Barnes 1957!)** -/
theorem exactHermite_6 (R : Matrix (Fin 6) (Fin 6) ℝ)
    (hR_ut : R.IsUpperTriangular) (hR_pos : ∀ i : Fin 6, 0 < R i i) :
    ∃ v : Fin 6 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 6, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (((64 : ℝ) / 3) ^ ((1 : ℝ) / 6)) * (∏ i : Fin 6, R i i ^ 2) ^ ((1 : ℝ) / 6) := by
  have h := upperTriangular_of_scaled_det_ge (by decide : 0 < 6) (by norm_num : (0 : ℝ) < (3 : ℝ) / 64)
    exactHermite_6_scaled R hR_ut hR_pos
  have hc : ((3 : ℝ) / 64) ^ (-(1 : ℝ) / ((6 : Nat) : ℝ)) = ((64 : ℝ) / 3) ^ ((1 : ℝ) / 6) := by
    have hinv : ((3 : ℝ) / 64) = (((64 : ℝ) / 3))⁻¹ := by norm_num
    rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; norm_num
  rw [hc] at h; simpa only [Nat.cast_ofNat] using h

#print axioms exactHermite_6

end HermiteSVP.Bkz.VoronoiExact6
