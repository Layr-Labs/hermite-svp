import Challenge
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QR / Gram–Schmidt Bridge from Arbitrary Full-Rank Integer Bases to Upper-Triangular Bounds

Lifts any upper-triangular Hermite-constant certificate (`CohnElkiesCert.checkCeCertI_sound`,
`ZubrilinaCert.checkZubCertI_sound`, `ExactHermite.exactHermite_*`) on
`R : Matrix (Fin d) (Fin d) ℝ` to `∃ w : Vector d, w ≠ 0 ∧ InLattice B w ∧ (squaredNorm w : ℝ) ≤ C * (|B.det| : ℝ)^(2/d)`
for any full-rank integer lattice basis `B : Basis d` (`B.det ≠ 0`).
-/

set_option autoImplicit false

namespace HermiteSVP.Bkz.BasisQRBridge

open scoped BigOperators RealInnerProductSpace
open InnerProductSpace

/-- Lift an upper-triangular short-vector bound to an arbitrary full-rank integer `Basis d`. -/
theorem exists_short_sq_of_upperTriangular {d : Nat} (hd : 0 < d) {B : Basis d} (hB : B.det ≠ 0)
    {C : ℝ}
    (hUT : ∀ (R : _root_.Matrix (Fin d) (Fin d) ℝ),
      R.IsUpperTriangular → (∀ i : Fin d, 0 < R i i) →
      ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          C * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ))) :
    ∃ w : Vector d, w ≠ 0 ∧ InLattice B w ∧
      (squaredNorm w : ℝ) ≤ C * (|B.det| : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  let A : _root_.Matrix (Fin d) (Fin d) ℝ := B.map (Int.cast : Int → ℝ)
  have hdetA_eq : A.det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  have hdetA : A.det ≠ 0 := by rw [hdetA_eq]; exact Int.cast_ne_zero.mpr hB
  let e0 : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => A i j)
  have hf_eq : ∀ j : Fin d, f j = ∑ i : Fin d, A i j • e0 i := by
    intro j
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    ext r
    simp [f, e0, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hf_toMat : e0.toBasis.toMatrix f = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, hf_eq j, map_sum]
    simp
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    have h0 : A.mulVec (fun k => if k ∈ s then c k else 0) = 0 := by
      ext r
      have hr := congrArg (fun x => (EuclideanSpace.equiv (Fin d) ℝ x) r) hsum
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, f, ContinuousLinearEquiv.apply_symm_apply] at hr
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have : (∑ x : Fin d, A r x * (if x ∈ s then c x else 0)) = ∑ x ∈ s, c x * A r x := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ s) = s := by ext x; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [this, hr]
    let Alin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      Matrix.toLin' A |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
    have hvec0 : (fun k => if k ∈ s then c k else 0) = 0 :=
      Alin.injective (by change A.mulVec _ = Alin 0; rw [h0, map_zero])
    have hj0 := congrFun hvec0 j
    simpa [hj] using hj0
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    simp
  let ob : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    gramSchmidtOrthonormalBasis hcard f
  let R : _root_.Matrix (Fin d) (Fin d) ℝ := ob.toBasis.toMatrix f
  have hupper : R.IsUpperTriangular := gramSchmidtOrthonormalBasis_inv_isUpperTriangular hcard f
  have hdiag : ∀ i : Fin d, 0 < R i i := by
    intro i
    have hgs_ne : gramSchmidt ℝ f i ≠ 0 := gramSchmidt_ne_zero i hli
    have hnorm_pos : 0 < ‖gramSchmidt ℝ f i‖ := norm_pos_iff.mpr hgs_ne
    have hgn_ne : gramSchmidtNormed ℝ f i ≠ 0 := by
      unfold gramSchmidtNormed
      exact smul_ne_zero (inv_ne_zero hnorm_pos.ne') hgs_ne
    have hRii : R i i = ⟪ob i, f i⟫ := by
      change ob.toBasis.repr (f i) i = ⟪ob i, f i⟫
      simpa using ob.repr_apply_apply (f i) i
    rw [hRii, gramSchmidtOrthonormalBasis_apply hcard hgn_ne]
    unfold gramSchmidtNormed
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    have hinner : ⟪gramSchmidt ℝ f i, f i⟫ = ‖gramSchmidt ℝ f i‖ ^ 2 := by
      have hdecomp : f i = gramSchmidt ℝ f i + (f i - gramSchmidt ℝ f i) := by abel
      have hortho : ⟪gramSchmidt ℝ f i, f i - gramSchmidt ℝ f i⟫ = 0 := by
        have hsub : f i - gramSchmidt ℝ f i =
            ∑ k ∈ Finset.Iio i, ((ℝ ∙ gramSchmidt ℝ f k).starProjection (f i) : EuclideanSpace ℝ (Fin d)) := by
          rw [gramSchmidt_def ℝ f i]; abel
        rw [hsub, inner_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k < i := Finset.mem_Iio.mp hk
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (Submodule.starProjection_apply_mem (ℝ ∙ gramSchmidt ℝ f k) (f i))
        rw [← hc, inner_smul_right, gramSchmidt_orthogonal ℝ f hki.ne', mul_zero]
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, hortho, add_zero, real_inner_self_eq_norm_sq]
    rw [hinner]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    exact hnorm_pos
  obtain ⟨v, hv_ne, hv_bound⟩ := hUT R hupper hdiag
  let w : Vector d := fun r => ∑ j : Fin d, B r j * v j
  have hw_in : InLattice B w := ⟨v, fun r => rfl⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hmul0 : A.mulVec (fun j => (v j : ℝ)) = 0 := by
      ext r
      have hr : ∑ j : Fin d, B r j * v j = 0 := congrFun hw0 r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have : (∑ j : Fin d, (B r j : ℝ) * (v j : ℝ)) = ((∑ j : Fin d, B r j * v j : Int) : ℝ) := by
        push_cast; rfl
      rw [this, hr]; simp
    let Alin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      Matrix.toLin' A |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
    have hv0 : (fun j => (v j : ℝ)) = 0 :=
      Alin.injective (by change A.mulVec _ = Alin 0; rw [hmul0, map_zero])
    exact hv_ne (funext fun j => Int.cast_eq_zero.mp (congrFun hv0 j))
  have hnorm_eq : (squaredNorm w : ℝ) = ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
    let x : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d, (v j : ℝ) • f j
    have hx_coord : ∀ r : Fin d, (EuclideanSpace.equiv (Fin d) ℝ x) r = (w r : ℝ) := fun r => by
      simp only [x, w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        f, ContinuousLinearEquiv.apply_symm_apply, A, Matrix.map_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hlhs : (squaredNorm w : ℝ) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      unfold squaredNorm
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      change (w r : ℝ) ^ 2 = ((EuclideanSpace.equiv (Fin d) ℝ x) r) ^ 2
      rw [hx_coord r]
    have hrhs : ‖x‖ ^ 2 = ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
      have hparseval : ‖x‖ ^ 2 = ∑ i : Fin d, ‖ob.repr x i‖ ^ 2 := by
        rw [← ob.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      rw [hparseval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : ob.repr x i = ∑ j ∈ Finset.Ici i, R i j * (v j : ℝ) := by
        have h1 : ob.repr x i = ∑ j : Fin d, (v j : ℝ) * ob.repr (f j) i := by
          simp [x, map_sum, map_smul]
        rw [h1]
        have h2 : ∑ j : Fin d, (v j : ℝ) * ob.repr (f j) i =
            ∑ j ∈ Finset.Ici i, (v j : ℝ) * ob.repr (f j) i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hji : j < i := lt_of_not_ge (by simpa [Finset.mem_Ici] using hj)
          have hzero : ob.repr (f j) i = 0 := gramSchmidtOrthonormalBasis_inv_triangular' hcard f hji
          rw [hzero, mul_zero]
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_comm]; rfl
      rw [hcoord]
    rw [hlhs, hrhs]
  have hprod_eq : (∏ i : Fin d, R i i ^ 2) = (|B.det| : ℝ) ^ 2 := by
    have hRdet : R.det = ∏ i : Fin d, R i i := Matrix.det_of_isUpperTriangular hupper
    have hRmul : R = ob.toBasis.toMatrix e0.toBasis * e0.toBasis.toMatrix f := by
      dsimp only [R]
      exact (ob.toBasis.toMatrix_mul_toMatrix e0.toBasis f).symm
    have hdet_mul : R.det = (ob.toBasis.det e0) * (e0.toBasis.det f) := by
      rw [hRmul, Matrix.det_mul]
      rfl
    have hortho_sq : (ob.toBasis.det e0) ^ 2 = 1 := by
      rcases ob.det_to_matrix_orthonormalBasis_real e0 with h | h <;> simp [h]
    have he0_det : e0.toBasis.det f = (B.det : ℝ) := by
      change (e0.toBasis.toMatrix f).det = (B.det : ℝ)
      rw [hf_toMat, hdetA_eq]
    calc ∏ i : Fin d, R i i ^ 2
        = (∏ i : Fin d, R i i) ^ 2 := Finset.prod_pow _ _ _
      _ = R.det ^ 2 := by rw [hRdet]
      _ = (ob.toBasis.det e0) ^ 2 * (e0.toBasis.det f) ^ 2 := by rw [hdet_mul, mul_pow]
      _ = (B.det : ℝ) ^ 2 := by rw [hortho_sq, one_mul, he0_det]
      _ = (|B.det| : ℝ) ^ 2 := (sq_abs (B.det : ℝ)).symm
  have hrpow_eq : ((|B.det| : ℝ) ^ 2) ^ ((1 : ℝ) / (d : ℝ)) = (|B.det| : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast (|B.det| : ℝ) 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  refine ⟨w, hw_ne, hw_in, ?_⟩
  rw [hnorm_eq]
  rw [hprod_eq, hrpow_eq] at hv_bound
  exact hv_bound

end HermiteSVP.Bkz.BasisQRBridge
