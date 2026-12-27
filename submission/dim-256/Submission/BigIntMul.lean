import Challenge
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

section _mod_Submission_AnthropicLattice_GramCore
/-
Ported and refactored from `anthropics/formal-math/lattices/` (Apache 2.0, Copyright (c) 2026 Anthropic, PBC)
for direct integration with `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
-/

namespace HermiteSVP.AnthropicLattice

open Matrix Finset Real

/-! ## Real Cast, Column Gram Matrix, and Unimodular Lattice Equivalence -/

/-- Cast an integer `HermiteSVP.Basis n` entrywise to `ℝ`. -/
def realM {n : ℕ} (B : Basis n) : Matrix (Fin n) (Fin n) ℝ :=
  B.map (Int.cast : ℤ → ℝ)

/-- Integer column Gram matrix `G = Bᵀ B`, where `G i j = ⟨col i, col j⟩`. -/
def colGram {n : ℕ} (B : Basis n) : Matrix (Fin n) (Fin n) ℤ :=
  Bᵀ * B

/-- Real column Gram matrix `G_ℝ = (realM B)ᵀ * realM B`. -/
def colGramR {n : ℕ} (B : Basis n) : Matrix (Fin n) (Fin n) ℝ :=
  (realM B)ᵀ * realM B

theorem colGramR_eq_map {n : ℕ} (B : Basis n) :
    colGramR B = (colGram B).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [colGramR, colGram, realM, Matrix.mul_apply]

theorem colGram_diag_eq_squaredNorm {n : ℕ} (B : Basis n) (j : Fin n) :
    colGram B j j = squaredNorm (fun i => B i j) := by
  simp [colGram, squaredNorm, Matrix.mul_apply, sq]

theorem colGramR_diag_eq_squaredNorm {n : ℕ} (B : Basis n) (j : Fin n) :
    colGramR B j j = (squaredNorm (fun i => B i j) : ℝ) := by
  rw [colGramR_eq_map, Matrix.map_apply, colGram_diag_eq_squaredNorm]

theorem det_colGram {n : ℕ} (B : Basis n) : (colGram B).det = B.det ^ 2 := by
  rw [colGram, Matrix.det_mul, Matrix.det_transpose, sq]

theorem det_colGramR {n : ℕ} (B : Basis n) : (colGramR B).det = (B.det : ℝ) ^ 2 := by
  have h : (realM B).det = (B.det : ℝ) := by
    simpa [realM] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  rw [colGramR, Matrix.det_mul, Matrix.det_transpose, h, sq]

theorem det_realM_ne_zero {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : (realM B).det ≠ 0 := by
  have h : (realM B).det = (B.det : ℝ) := by
    simpa [realM] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  rw [h]
  exact Int.cast_ne_zero.mpr hB

theorem posDef_colGramR {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : (colGramR B).PosDef := by
  have hdet : IsUnit (realM B).det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
  have hinj : Function.Injective (realM B).mulVec := by
    intro x y hxy
    have h := congrArg (realM B)⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using h
  rw [colGramR]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · intro x hx
    have hBx : (realM B) *ᵥ x ≠ 0 := fun h0 => hx (hinj (by simpa using h0))
    have hdot : star x ⬝ᵥ ((realM B)ᵀ * realM B) *ᵥ x =
        ∑ i : Fin n, ((realM B *ᵥ x) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hdot]
    obtain ⟨i, hi⟩ : ∃ i, (realM B *ᵥ x) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hBx (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Two integer column bases generate the same lattice iff `C = B * U` for unimodular `U ∈ GL_n(ℤ)`. -/
def SameLattice {n : ℕ} (B C : Basis n) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ C = B * U

theorem SameLattice.refl {n : ℕ} (B : Basis n) : SameLattice B B :=
  ⟨1, by simp, by simp⟩

theorem SameLattice.trans {n : ℕ} {A B C : Basis n}
    (h1 : SameLattice A B) (h2 : SameLattice B C) : SameLattice A C := by
  obtain ⟨U, hU, rfl⟩ := h1
  obtain ⟨V, hV, rfl⟩ := h2
  exact ⟨U * V, by rw [Matrix.det_mul]; exact hU.mul hV, by rw [Matrix.mul_assoc]⟩

theorem SameLattice.symm {n : ℕ} {B C : Basis n} (h : SameLattice B C) : SameLattice C B := by
  obtain ⟨U, hU, rfl⟩ := h
  rcases Int.isUnit_iff.mp hU with h1 | h1
  · refine ⟨U.adjugate, ?_, ?_⟩
    · have hVU : U.adjugate * U = 1 := by rw [Matrix.adjugate_mul, h1, one_smul]
      have hdet : U.adjugate.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨U.det, hdet⟩
    · rw [Matrix.mul_assoc, Matrix.mul_adjugate, h1, one_smul, Matrix.mul_one]
  · refine ⟨-U.adjugate, ?_, ?_⟩
    · have hVU : (-U.adjugate) * U = 1 := by
        rw [Matrix.neg_mul, Matrix.adjugate_mul, h1, neg_smul, one_smul, neg_neg]
      have hdet : (-U.adjugate).det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨U.det, hdet⟩
    · rw [Matrix.mul_assoc, Matrix.mul_neg, Matrix.mul_adjugate, h1, neg_smul, one_smul,
        neg_neg, Matrix.mul_one]

theorem SameLattice.det_sq_eq {n : ℕ} {B C : Basis n} (h : SameLattice B C) :
    C.det ^ 2 = B.det ^ 2 := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [Matrix.det_mul, mul_pow]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> rw [h1] <;> ring

theorem SameLattice.det_abs_eq {n : ℕ} {B C : Basis n} (h : SameLattice B C) :
    |C.det| = |B.det| := by
  have hsq := h.det_sq_eq
  nlinarith [sq_abs C.det, sq_abs B.det, abs_nonneg C.det, abs_nonneg B.det]

theorem SameLattice.det_ne_zero {n : ℕ} {B C : Basis n} (h : SameLattice B C) (hB : B.det ≠ 0) :
    C.det ≠ 0 := by
  intro hC
  have := h.det_sq_eq
  rw [hC] at this
  exact hB (sq_eq_zero_iff.mp this.symm)

theorem SameLattice.col_inLattice {n : ℕ} {B C : Basis n} (h : SameLattice B C) (j : Fin n) :
    InLattice B (fun i => C i j) := by
  obtain ⟨U, _, rfl⟩ := h
  exact ⟨fun k => U k j, fun i => by simp [Matrix.mul_apply]⟩

theorem SameLattice.col_ne_zero {n : ℕ} {B C : Basis n}
    (h : SameLattice B C) (hB : B.det ≠ 0) (j : Fin n) :
    (fun i => C i j) ≠ 0 := by
  intro h0
  have hC : C.det ≠ 0 := h.det_ne_zero hB
  apply hC
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => congrFun h0 i)

/-- Elementary column size-reduction `C_i ← C_i - q * C_j` (`j ≠ i`). -/
def colUpdate {n : ℕ} (B : Basis n) (i j : Fin n) (q : ℤ) : Basis n :=
  fun r c => if c = i then B r i - q * B r j else B r c

theorem sameLattice_colUpdate {n : ℕ} (B : Basis n) {i j : Fin n} (hne : j ≠ i) (q : ℤ) :
    SameLattice B (colUpdate B i j q) := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection j i (-q)
  refine ⟨U, ?_, ?_⟩
  · simp [U, Matrix.det_transvection_of_ne j i hne]
  · ext r c
    by_cases hc : c = i
    · subst hc
      simp [colUpdate, U, Matrix.mul_transvection_apply_same, sub_eq_add_neg, mul_comm]
    · simp [colUpdate, U, Matrix.mul_transvection_apply_of_ne, hc]

/-- Elementary column swap `C_i ↔ C_j`. -/
def colSwap {n : ℕ} (B : Basis n) (i j : Fin n) : Basis n :=
  B.submatrix id (Equiv.swap i j)

theorem sameLattice_colSwap {n : ℕ} (B : Basis n) (i j : Fin n) :
    SameLattice B (colSwap B i j) := by
  let U : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Equiv.swap i j)
  have hUU : U * U = 1 := by
    ext a c
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  refine ⟨U, ?_, ?_⟩
  · have hdet : U.det * U.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨U.det, hdet⟩
  · ext r c
    simp [colSwap, U, Matrix.mul_apply, Matrix.one_apply]

/-! ## Leading Principal Minors, Volumes, and Gram–Schmidt Squared Norms -/

/-- Leading `k × k` principal submatrix of `G`. -/
def lead {α : Type*} {n k : ℕ} (G : Matrix (Fin n) (Fin n) α) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) α :=
  G.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Integer determinant of the leading `t × t` minor of `Bᵀ B` (equals `1` for `t > n`). -/
def intVol {n : ℕ} (B : Basis n) (t : ℕ) : ℤ :=
  if ht : t ≤ n then (lead (colGram B) ht).det else 1

/-- Real leading `t`-dimensional squared Gram volume `vol(B_[0..t))²`. -/
def vol {n : ℕ} (B : Basis n) (t : ℕ) : ℝ :=
  (intVol B t : ℝ)

theorem vol_zero {n : ℕ} (B : Basis n) : vol B 0 = 1 := by
  simp [vol, intVol, lead]

theorem vol_self {n : ℕ} (B : Basis n) : vol B n = (B.det : ℝ) ^ 2 := by
  have hlead : lead (colGram B) le_rfl = colGram B := by
    ext i j; simp [lead]
  simp [vol, intVol, hlead, det_colGram]

theorem vol_eq_det_lead {n t : ℕ} (B : Basis n) (ht : t ≤ n) :
    vol B t = (lead (colGramR B) ht).det := by
  have hmap : lead (colGramR B) ht = (lead (colGram B) ht).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [lead, colGramR_eq_map]
  have hdet : ((lead (colGram B) ht).map (Int.cast : ℤ → ℝ)).det =
      ((lead (colGram B) ht).det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) (lead (colGram B) ht)).symm
  rw [hmap, hdet]
  simp [vol, intVol, ht]

theorem posDef_lead {n k : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hk : k ≤ n) :
    (lead G hk).PosDef :=
  hG.submatrix (Fin.castLE_injective hk)

theorem one_le_intVol {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    1 ≤ intVol B t := by
  unfold intVol
  split_ifs with ht
  · have hpos : (0 : ℝ) < (lead (colGramR B) ht).det :=
      (posDef_lead (posDef_colGramR hB) ht).det_pos
    have heq : ((lead (colGram B) ht).det : ℝ) = (lead (colGramR B) ht).det := by
      have hvol := vol_eq_det_lead B ht
      simpa [vol, intVol, ht] using hvol
    have hgt : (0 : ℤ) < (lead (colGram B) ht).det := by
      exact_mod_cast (heq.symm ▸ hpos)
    omega
  · exact le_rfl

theorem one_le_vol {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    1 ≤ vol B t := by
  unfold vol
  exact_mod_cast one_le_intVol hB t

theorem vol_pos {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    0 < vol B t :=
  lt_of_lt_of_le zero_lt_one (one_le_vol hB t)

theorem vol_one {n : ℕ} (hn : 0 < n) (B : Basis n) :
    vol B 1 = (squaredNorm (fun i => B i ⟨0, hn⟩) : ℝ) := by
  have h1 : 1 ≤ n := hn
  have h0 : Fin.castLE h1 0 = ⟨0, hn⟩ := Fin.ext rfl
  rw [vol_eq_det_lead B h1, Matrix.det_fin_one, lead, Matrix.submatrix_apply, h0,
    colGramR_diag_eq_squaredNorm]

/-- Squared Gram–Schmidt norm `‖b_t*‖² = vol(t+1) / vol(t)`. -/
noncomputable def gsSq {n : ℕ} (B : Basis n) (t : ℕ) : ℝ :=
  vol B (t + 1) / vol B t

theorem gsSq_pos {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    0 < gsSq B t :=
  div_pos (vol_pos hB (t + 1)) (vol_pos hB t)

theorem vol_succ {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    vol B (t + 1) = vol B t * gsSq B t := by
  rw [gsSq, mul_div_cancel₀ _ (vol_pos hB t).ne']

theorem vol_eq_prod_gsSq {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (t : ℕ) :
    vol B t = ∏ i ∈ Finset.range t, gsSq B i := by
  induction t with
  | zero => simp [vol_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, vol_succ hB k]

theorem gsSq_zero {n : ℕ} (hn : 0 < n) (B : Basis n) :
    gsSq B 0 = (squaredNorm (fun i => B i ⟨0, hn⟩) : ℝ) := by
  rw [gsSq, vol_one hn B, vol_zero, div_one]

/-- Fischer's inequality for one leading step: `vol(t+1) ≤ vol(t) * ‖b_t‖²`, i.e., `‖b_t*‖² ≤ ‖b_t‖²`. -/
theorem vol_succ_le_vol_mul_diag {n t : ℕ} {B : Basis n} (hB : B.det ≠ 0) (ht : t < n) :
    vol B (t + 1) ≤ vol B t * colGramR B ⟨t, ht⟩ ⟨t, ht⟩ := by
  have hG : (colGramR B).PosDef := posDef_colGramR hB
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := lead (colGramR B) ht
  have hM : M.PosDef := posDef_lead hG ht
  let e : Fin t ⊕ Fin 1 ≃ Fin (t + 1) := finSumFinEquiv
  let Mblk : Matrix (Fin t ⊕ Fin 1) (Fin t ⊕ Fin 1) ℝ := M.submatrix e e
  have hdet_eq : M.det = Mblk.det := (Matrix.det_submatrix_equiv_self e M).symm
  let A : Matrix (Fin t) (Fin t) ℝ := Mblk.toBlocks₁₁
  let u : Matrix (Fin t) (Fin 1) ℝ := Mblk.toBlocks₁₂
  let v : Matrix (Fin 1) (Fin t) ℝ := Mblk.toBlocks₂₁
  let D : Matrix (Fin 1) (Fin 1) ℝ := Mblk.toBlocks₂₂
  have hA_eq : A = lead (colGramR B) (Nat.le_of_lt ht) := by
    ext i j
    change colGramR B (Fin.castLE ht (e (Sum.inl i)))
        (Fin.castLE ht (e (Sum.inl j))) =
      colGramR B (Fin.castLE (Nat.le_of_lt ht) i) (Fin.castLE (Nat.le_of_lt ht) j)
    congr 1
  have hA_pos : A.PosDef := hA_eq ▸ posDef_lead hG (Nat.le_of_lt ht)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne'
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA_unit
  have hMblk_eq : Mblk = Matrix.fromBlocks A u v D := (Matrix.fromBlocks_toBlocks Mblk).symm
  have hschur : Mblk.det = A.det * (D - v * A⁻¹ * u).det := by
    rw [hMblk_eq, Matrix.det_fromBlocks₁₁ A u v D, Matrix.invOf_eq_nonsing_inv]
  have hvu : v = uᵀ := by
    ext i j
    have hsym : M.IsHermitian := hM.isHermitian
    have h := congrFun (congrFun hsym (e (Sum.inr i))) (e (Sum.inl j))
    change M (e (Sum.inr i)) (e (Sum.inl j)) = M (e (Sum.inl j)) (e (Sum.inr i))
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hD_val : D 0 0 = colGramR B ⟨t, ht⟩ ⟨t, ht⟩ := by
    change colGramR B (Fin.castLE ht (e (Sum.inr 0)))
        (Fin.castLE ht (e (Sum.inr 0))) =
      colGramR B ⟨t, ht⟩ ⟨t, ht⟩
    congr 1
  have hquad_nonneg : 0 ≤ (uᵀ * A⁻¹ * u) 0 0 := by
    have hAinv : A⁻¹.PosDef := hA_pos.inv
    have hmul : (uᵀ * A⁻¹ * u) 0 0 = star (fun i => u i 0) ⬝ᵥ A⁻¹ *ᵥ (fun i => u i 0) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, star_trivial]
      calc ∑ x : Fin t, (∑ y : Fin t, u y 0 * A⁻¹ y x) * u x 0
          = ∑ x : Fin t, ∑ y : Fin t, u y 0 * (A⁻¹ y x * u x 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ y : Fin t, ∑ x : Fin t, u y 0 * (A⁻¹ y x * u x 0) := Finset.sum_comm
        _ = ∑ y : Fin t, u y 0 * ∑ x : Fin t, A⁻¹ y x * u x 0 := by
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
    rw [hmul]
    exact hAinv.posSemidef.dotProduct_mulVec_nonneg (fun i => u i 0)
  have hdet_le : (D - v * A⁻¹ * u).det ≤ colGramR B ⟨t, ht⟩ ⟨t, ht⟩ := by
    rw [Matrix.det_fin_one, Matrix.sub_apply, hD_val, hvu]
    linarith
  rw [vol_eq_det_lead B ht, vol_eq_det_lead B (Nat.le_of_lt ht)]
  change M.det ≤ (lead (colGramR B) (Nat.le_of_lt ht)).det * colGramR B ⟨t, ht⟩ ⟨t, ht⟩
  rw [hdet_eq, hschur, hA_eq]
  exact mul_le_mul_of_nonneg_left hdet_le (posDef_lead hG (Nat.le_of_lt ht)).det_pos.le

theorem gsSq_le_diag {n t : ℕ} {B : Basis n} (hB : B.det ≠ 0) (ht : t < n) :
    gsSq B t ≤ colGramR B ⟨t, ht⟩ ⟨t, ht⟩ := by
  rw [gsSq, div_le_iff₀ (vol_pos hB t), mul_comm]
  exact vol_succ_le_vol_mul_diag hB ht

theorem gsSq_le_squaredNorm {n t : ℕ} {B : Basis n} (hB : B.det ≠ 0) (ht : t < n) :
    gsSq B t ≤ (squaredNorm (fun i => B i ⟨t, ht⟩) : ℝ) := by
  rw [← colGramR_diag_eq_squaredNorm B ⟨t, ht⟩]
  exact gsSq_le_diag hB ht

theorem squaredNorm_le_of_entriesFit {n bits : ℕ} {B : Basis n}
    (hfit : EntriesFit bits B) (j : Fin n) :
    (squaredNorm (fun i => B i j) : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2 := by
  have hsq : ∀ i : Fin n, ((B i j : ℝ) ^ 2) ≤ ((2 : ℝ) ^ bits) ^ 2 := by
    intro i
    have habs : |(B i j : ℝ)| ≤ (2 : ℝ) ^ bits := by
      have hnat : (B i j).natAbs < 2 ^ bits := hfit i j
      have hcast : ((B i j).natAbs : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) := by exact_mod_cast hnat.le
      simpa [Int.cast_abs] using hcast
    nlinarith [sq_abs (B i j : ℝ), abs_nonneg (B i j : ℝ), pow_nonneg (zero_le_two (α := ℝ)) bits]
  calc (squaredNorm (fun i => B i j) : ℝ)
      = ∑ i : Fin n, (B i j : ℝ) ^ 2 := by simp [squaredNorm]
    _ ≤ ∑ _i : Fin n, ((2 : ℝ) ^ bits) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
    _ = (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2 := by simp

theorem vol_le_of_entriesFit {n bits t : ℕ} {B : Basis n}
    (hB : B.det ≠ 0) (hfit : EntriesFit bits B) (ht : t ≤ n) :
    vol B t ≤ ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ t := by
  induction t with
  | zero => simp [vol_zero]
  | succ k ih =>
    rw [vol_succ hB k, pow_succ]
    have hk : k < n := ht
    exact mul_le_mul (ih (Nat.le_of_lt hk))
      ((gsSq_le_squaredNorm hB hk).trans (squaredNorm_le_of_entriesFit hfit ⟨k, hk⟩))
      (gsSq_pos hB k).le (by positivity)

/-! ## Direct Bridge to `HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`) -/

/-- Convert a real squared-norm bound on column 0 of any lattice-equivalent basis `C`
into `HermiteSVP.HermiteShortVector a b B (col 0)`. -/
theorem hermiteShortVector_of_col0_sq {n a b : ℕ} {B C : Basis n} {γ : ℝ}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ (a : ℝ) / (b : ℝ))
    (hsq : (squaredNorm (fun i => C i ⟨0, hn⟩) : ℝ) ≤
      γ ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ))) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) := by
  refine ⟨hsame.col_ne_zero hB ⟨0, hn⟩, hsame.col_inLattice ⟨0, hn⟩, ?_⟩
  unfold HermiteLengthBound
  have hdet_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr hB
  have hnorm_nonneg : (0 : ℝ) ≤ (squaredNorm (fun i => C i ⟨0, hn⟩) : ℝ) := by
    rw [← colGramR_diag_eq_squaredNorm C ⟨0, hn⟩]
    exact (posDef_colGramR (hsame.det_ne_zero hB)).diag_pos.le
  have hrhs_eq : γ ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ)) =
      (γ * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hdet_pos.le]
    congr 2
    ring
  have hsqrt : Real.sqrt (squaredNorm (fun i => C i ⟨0, hn⟩) : ℝ) ≤
      γ * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) := by
    rw [hrhs_eq] at hsq
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hrpow_nonneg : 0 ≤ ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) := by positivity
  calc Real.sqrt (squaredNorm (fun i => C i ⟨0, hn⟩) : ℝ)
      ≤ γ * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) := hsqrt
    _ ≤ (a : ℝ) / (b : ℝ) * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hγ_le hrpow_nonneg
    _ = (a : ℝ) / (b : ℝ) * |(B.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        rw [Int.cast_abs]

/-- Logarithmic form matching `ALNS20` (`DualBKZ`): converts a `log (vol C 1)` bound
directly into `HermiteSVP.HermiteShortVector`. -/
theorem hermiteShortVector_of_logVol_one {n a b : ℕ} {B C : Basis n} {γ : ℝ}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (a : ℝ) / (b : ℝ))
    (hlog : Real.log (vol C 1) ≤ 2 * Real.log γ + Real.log (vol B n) / (n : ℝ)) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) := by
  apply hermiteShortVector_of_col0_sq hn hB hsame hγ_pos.le hγ_le
  have hC : C.det ≠ 0 := hsame.det_ne_zero hB
  have hvol1_pos : 0 < vol C 1 := vol_pos hC 1
  have hdet_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr hB
  have hvoln : vol B n = ((|B.det| : ℤ) : ℝ) ^ 2 := by
    rw [vol_self]
    simp [Int.cast_abs, sq_abs]
  rw [← vol_one hn C]
  rw [← Real.log_le_log_iff hvol1_pos (by positivity)]
  calc Real.log (vol C 1)
      ≤ 2 * Real.log γ + Real.log (vol B n) / (n : ℝ) := hlog
    _ = Real.log (γ ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ))) := by
        rw [hvoln, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_rpow hdet_pos]
        push_cast
        ring

end HermiteSVP.AnthropicLattice

end _mod_Submission_AnthropicLattice_GramCore

section _mod_Submission_AnthropicLattice_CohnElkies
/-
SPDX-License-Identifier: Apache-2.0

Self-contained pure-Mathlib (Lean v4.36.0) Cohn-Elkies linear programming bound for Hermite-SVP,
bridged directly to `HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`), together with a
Bessel-free proof of the Laguerre-Gaussian Fourier eigenfunction theorem via the Schwartz Laplacian
and explicit certified witnesses in all dimensions (`deg1`), dimension 4 (`123/100`), and
dimension 8 (`29/20`), both strictly beating the Blichfeldt bound.

Lattice Poisson summation, Fourier change of variables, and Gaussian/radial polynomial-Gaussian
Schwartz constructions are adapted from `TauCetiProject/TauCeti` (Apache 2.0, Copyright (c) 2026
The Tau Ceti contributors) and `google-deepmind/formal-papers`
(`PaperLib/Geometry/CohnElkies/PoissonBound.lean` and `RadialLaguerre.lean`, Apache 2.0),
rewritten to depend only on `AnthropicLattice.GramCore` and Mathlib v4.36.0.
-/

namespace HermiteSVP.AnthropicLattice.CohnElkies

open Complex Filter Finset MeasureTheory Module Set Topology UnitAddTorus
open scoped ContDiff FourierTransform LineDeriv Nat Polynomial Real RealInnerProductSpace SchwartzMap

/-! ## Section 1: Real-to-Complex Schwartz Embedding and Linear Fourier Change of Variables -/

section RealEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embed a real-valued Schwartz function into complex Schwartz space via `Complex.ofRealCLM`. -/
noncomputable def ofRealSchwartz (h : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  h.postcompCLM Complex.ofRealCLM

@[simp]
theorem ofRealSchwartz_apply (h : 𝓢(E, ℝ)) (x : E) :
    ofRealSchwartz h x = (h x : ℂ) := rfl

end RealEmbedding

section FourierChangeOfVariables

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real continuous linear automorphism `A : E ≃L[ℝ] E`. -/
theorem fourier_comp_equiv (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner : ∀ x : E,
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := fun x => by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have hcov := integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv
    (fun x : E => 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [← hcov]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    A.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hmap, integral_smul_measure]
  simp [abs_inv]

end FourierChangeOfVariables

/-! ## Section 2: Pure-Mathlib Lattice Poisson Summation on `EuclideanSpace ℝ (Fin n)` -/

section PoissonSummation

/-- Embed an integer vector `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

@[simp]
theorem intVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : intVec z i = (z i : ℝ) := rfl

@[simp]
theorem intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by
  ext i; simp [intVec]

theorem intVec_add {n : ℕ} (z w : Fin n → ℤ) : intVec (z + w) = intVec z + intVec w := by
  ext i; simp [intVec]

theorem intVec_neg {n : ℕ} (z : Fin n → ℤ) : intVec (-z) = -intVec z := by
  ext i; simp [intVec]

theorem intVec_injective {n : ℕ} : Function.Injective (intVec (n := n)) := by
  intro z w h
  ext i
  have hi : (z i : ℝ) = (w i : ℝ) := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact_mod_cast hi

theorem norm_sq_intVec {n : ℕ} (z : Fin n → ℤ) :
    ‖intVec z‖ ^ 2 = (squaredNorm z : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [squaredNorm, intVec]

theorem inner_intVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    ⟪x, intVec z⟫ = ∑ i : Fin n, x i * (z i : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, intVec, mul_comm]

private theorem summable_int_one_add_abs_sq_inv :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ 2)⁻¹) := by
    have hp : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun m => ?_
    push_cast
    ring_nf
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  · refine hnat.congr fun m => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

private theorem summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  (summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))).2
    ⟨fun x => hg.mul_left (f x), by
      simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)⟩

private theorem summable_fin_prod (f : ℤ → ℝ) (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k) :
    ∀ n : ℕ, Summable (fun z : Fin n → ℤ => ∏ i : Fin n, f (z i))
  | 0 => (hasSum_single (0 : Fin 0 → ℤ) fun z hz => absurd (Subsingleton.elim z 0) hz).summable
  | n + 1 => by
    have ih := summable_fin_prod f hf hf0 n
    have hprod := summable_prod_mul_nonneg hf ih hf0 (fun z => Finset.prod_nonneg fun i _ => hf0 (z i))
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        invFun := fun z => (z 0, fun i => z i.succ)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun z => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have heq : (fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i : Fin n, f (p.2 i)) =
        ((fun z : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f (z i)) ∘ e) := by
      funext ⟨a, b⟩
      change f a * ∏ i : Fin n, f (b i) = ∏ i : Fin (n + 1), f (Fin.cons (α := fun _ => ℤ) a b i)
      rw [Fin.prod_univ_succ]
      simp
    rw [heq] at hprod
    exact e.summable_iff.mp hprod

private theorem summable_pi_prod_inv (n : ℕ) :
    Summable (fun z : Fin n → ℤ => ∏ i : Fin n, ((1 + |(z i : ℝ)|) ^ 2)⁻¹) :=
  summable_fin_prod (fun k => ((1 + |(k : ℝ)|) ^ 2)⁻¹) summable_int_one_add_abs_sq_inv
    (fun _ => by positivity) n

private theorem summable_one_add_norm_intVec_pow_inv (n : ℕ) :
    Summable (fun z : Fin n → ℤ => ((1 + ‖intVec z‖) ^ (2 * n))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) (summable_pi_prod_inv n)
  have hle : ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2 ≤ (1 + ‖intVec z‖) ^ (2 * n) := by
    calc ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2
        ≤ ∏ _i : Fin n, (1 + ‖intVec z‖) ^ 2 := by
          gcongr with i
          simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      _ = ((1 + ‖intVec z‖) ^ 2) ^ n := by simp
      _ = (1 + ‖intVec z‖) ^ (2 * n) := by rw [← pow_mul]
  have hpos : 0 < ∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2 :=
    Finset.prod_pos fun _ _ => by positivity
  calc ((1 + ‖intVec z‖) ^ (2 * n))⁻¹
      ≤ (∏ i : Fin n, (1 + |(z i : ℝ)|) ^ 2)⁻¹ := inv_anti₀ hpos hle
    _ = ∏ i : Fin n, ((1 + |(z i : ℝ)|) ^ 2)⁻¹ :=
        (Finset.prod_inv_distrib (s := Finset.univ) (f := fun i : Fin n => (1 + |(z i : ℝ)|) ^ 2)).symm

/-- Uniform summable domination of translates `z ↦ f (x + intVec z)` on a closed ball. -/
theorem exists_summable_forall_norm_intVec_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (R : ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧
      ∀ z : Fin n → ℤ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖f (x + intVec z)‖ ≤ u z := by
  set k := 2 * n
  obtain ⟨C, hC⟩ : ∃ C, ∀ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ k * ‖f y‖ ≤ C :=
    ⟨_, fun y => by
      simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  have hsum := summable_one_add_norm_intVec_pow_inv n
  refine ⟨fun z => C * (1 + max R 0) ^ k * ((1 + ‖intVec z‖) ^ k)⁻¹, hsum.mul_left _, ?_⟩
  intro z x hx
  rw [mem_closedBall_zero_iff] at hx
  have hR' : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
  have hpeetre : 1 + ‖intVec z‖ ≤ (1 + max R 0) * (1 + ‖x + intVec z‖) := by
    have htri := norm_sub_le (x + intVec z) x
    rw [add_sub_cancel_left] at htri
    nlinarith [norm_nonneg x, norm_nonneg (x + intVec z), le_max_right R 0]
  have hpos : 0 < (1 + ‖intVec z‖) ^ k := by positivity
  have hRk : 0 ≤ (1 + max R 0) ^ k := by positivity
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f (x + intVec z)‖ * (1 + ‖intVec z‖) ^ k
      ≤ ‖f (x + intVec z)‖ * ((1 + max R 0) ^ k * (1 + ‖x + intVec z‖) ^ k) := by
        rw [← mul_pow]; gcongr
    _ = (1 + max R 0) ^ k * ((1 + ‖x + intVec z‖) ^ k * ‖f (x + intVec z)‖) := by ring
    _ ≤ (1 + max R 0) ^ k * C := by gcongr; exact hC (x + intVec z)
    _ = C * (1 + max R 0) ^ k := mul_comm _ _

theorem summable_norm_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (v : EuclideanSpace ℝ (Fin n)) :
    Summable (fun z : Fin n → ℤ => ‖f (v + intVec z)‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f ‖v‖
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => hle z v (mem_closedBall_zero_iff.mpr le_rfl)) hu

theorem summable_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) (v : EuclideanSpace ℝ (Fin n)) :
    Summable (fun z : Fin n → ℤ => f (v + intVec z)) :=
  (summable_norm_intVec f v).of_norm

theorem continuous_tsum_intVec {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => ∑' z : Fin n → ℤ, f (x + intVec z)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f (‖x₀‖ + 1)
  have hcontOn : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) => ∑' z : Fin n → ℤ, f (x + intVec z))
      (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun z => (f.continuous.comp (continuous_add_const _)).continuousOn) hu
      fun z x hx => hle z x <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- Coordinate reduction `ℝ^n → (ℝ/ℤ)^n = UnitAddTorus (Fin n)`. -/
private noncomputable def toTorus {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

private theorem isQuotientMap_toTorus (n : ℕ) : Topology.IsQuotientMap (toTorus (n := n)) := by
  have hpi : IsOpenQuotientMap (fun x : Fin n → ℝ => (fun i => (x i : UnitAddCircle) : UnitAddTorus (Fin n))) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact hpi.isQuotientMap.comp (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isQuotientMap

private theorem toTorus_eq_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    toTorus x = toTorus y ↔ ∃ z : Fin n → ℤ, x = y + intVec z := by
  constructor
  · intro h
    choose z hz using fun i => AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h i))
    refine ⟨z, ?_⟩
    ext i
    have hi := hz i
    simp only [zsmul_eq_mul, mul_one] at hi
    simp only [PiLp.add_apply, intVec_apply]
    linarith
  · rintro ⟨z, rfl⟩
    ext i
    simp [toTorus, intVec]

private theorem toTorus_add_intVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    toTorus (x + intVec z) = toTorus x :=
  toTorus_eq_iff.2 ⟨z, rfl⟩

private theorem mFourier_toTorus {n : ℕ} (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mFourier m (toTorus x) = 𝐞 ⟪x, intVec m⟫ := by
  rw [inner_intVec, mFourier, ContinuousMap.coe_mk, Real.fourierChar_apply]
  have hprod : ∏ i : Fin n, fourier (m i) (toTorus x i) =
      ∏ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [toTorus, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [hprod, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem mFourier_neg_toTorus {n : ℕ} (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mFourier (-m) (toTorus x) = 𝐞 (-⟪x, intVec m⟫) := by
  rw [mFourier_toTorus, intVec_neg, inner_neg_right]

private noncomputable def stdPeriodizationAux {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    C(EuclideanSpace ℝ (Fin n), ℂ) :=
  ⟨fun x => ∑' z : Fin n → ℤ, f (x + intVec z), continuous_tsum_intVec f⟩

private theorem factorsThrough_stdPeriodizationAux {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Function.FactorsThrough (stdPeriodizationAux f) (toTorus (n := n)) := fun x y h => by
  obtain ⟨z₀, rfl⟩ := toTorus_eq_iff.1 h
  dsimp only [stdPeriodizationAux, ContinuousMap.coe_mk]
  have heq : (fun z : Fin n → ℤ => f (y + intVec z₀ + intVec z)) =
      (fun z : Fin n → ℤ => f (y + intVec (z₀ + z))) := by
    ext z; rw [add_assoc, intVec_add]
  rw [heq]
  exact (Equiv.addLeft z₀).tsum_eq fun z => f (y + intVec z)

private noncomputable def stdPeriodization {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    C(UnitAddTorus (Fin n), ℂ) :=
  (isQuotientMap_toTorus n).lift
    (f := ⟨toTorus, (isQuotientMap_toTorus n).continuous⟩)
    (stdPeriodizationAux f) (factorsThrough_stdPeriodizationAux f)

private theorem stdPeriodization_toTorus {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    stdPeriodization f (toTorus x) = ∑' z : Fin n → ℤ, f (x + intVec z) :=
  DFunLike.congr_fun ((isQuotientMap_toTorus n).lift_comp
    (f := ⟨toTorus, (isQuotientMap_toTorus n).continuous⟩)
    (stdPeriodizationAux f) (factorsThrough_stdPeriodizationAux f)) x

private theorem mFourierCoeff_stdPeriodization {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (m : Fin n → ℤ) :
    mFourierCoeff (stdPeriodization f) m = 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m) := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let D := ZSpan.fundamentalDomain o.toBasis
  let coords : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving coords :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : coords ⁻¹' {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =ᵐ[volume] D := by
    have hcube : {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =ᵐ[volume]
        Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 := by
      have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
      simpa [Set.pi, volume_pi] using this
    have hset : coords ⁻¹' (Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1) = D := by
      ext x
      simp [coords, D, ZSpan.mem_fundamentalDomain, o]
    rw [← hset]
    exact hmp.quasiMeasurePreserving.preimage_ae_eq hcube
  -- Step 1: rewrite `mFourierCoeff` as a set integral over `D`.
  have hstep1 : mFourierCoeff (stdPeriodization f) m =
      ∫ x in D, mFourier (-m) (toTorus x) * ∑' z : Fin n → ℤ, f (x + intVec z) := by
    rw [mFourierCoeff_eq_integral _ m 0,
      ← hmp.setIntegral_preimage_emb coords.measurableEmbedding,
      setIntegral_congr_set hpre]
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ => ?_
    simp only [coords, MeasurableEquiv.toLp_symm_apply, smul_eq_mul]
    change mFourier (-m) (toTorus x) * stdPeriodization f (toTorus x) = _
    rw [stdPeriodization_toTorus]
  -- Step 2: swap integral over bounded `D` and `tsum`.
  have hD_bdd : Bornology.IsBounded D := ZSpan.fundamentalDomain_isBounded o.toBasis
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_intVec_le f R
  have hχ : Continuous fun x : EuclideanSpace ℝ (Fin n) => mFourier (-m) (toTorus x) :=
    (mFourier (-m)).continuous.comp (isQuotientMap_toTorus n).continuous
  have hint : ∀ z : Fin n → ℤ,
      Integrable (fun x => mFourier (-m) (toTorus x) * f (x + intVec z)) (volume.restrict D) :=
    fun z => ((hχ.mul (f.continuous.comp (continuous_add_const _))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hR
  have hsum_int : Summable fun z : Fin n → ℤ =>
      ∫ x in D, ‖mFourier (-m) (toTorus x) * f (x + intVec z)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun z => ?_) (hu.mul_right (volume.real D))
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
      (f := fun x => ‖mFourier (-m) (toTorus x) * f (x + intVec z)‖) (C := u z)
      hD_bdd.measure_lt_top fun x hx => by
        simpa [mFourier_neg_toTorus] using hle z x (hR hx)
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hbd
  have hstep2 : ∫ x in D, mFourier (-m) (toTorus x) * ∑' z : Fin n → ℤ, f (x + intVec z) =
      ∑' z : Fin n → ℤ, ∫ x in D, mFourier (-m) (toTorus x) * f (x + intVec z) := by
    simp_rw [← tsum_mul_left]
    exact (integral_tsum_of_summable_integral_norm hint hsum_int).symm
  -- Step 3: reassemble translates of `D` over `span ℤ (range o.toBasis)` into the full integral.
  let eL : (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range o.toBasis) :=
    ((o.toBasis.restrictScalars ℤ).equivFun.symm).toEquiv
  have heL_coe : ∀ z : Fin n → ℤ, ((eL z : Submodule.span ℤ (Set.range o.toBasis)) : EuclideanSpace ℝ (Fin n)) = intVec z := by
    intro z
    ext i
    have hrepr : o.repr ((eL z : Submodule.span ℤ (Set.range o.toBasis)) : EuclideanSpace ℝ (Fin n)) i = (z i : ℝ) := by
      rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
        ← Module.Basis.equivFun_apply]
      change ((o.toBasis.restrictScalars ℤ).equivFun
        ((o.toBasis.restrictScalars ℤ).equivFun.symm z) i : ℝ) = (z i : ℝ)
      rw [LinearEquiv.apply_symm_apply]
    simpa [o, intVec] using hrepr
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range o.toBasis)) (EuclideanSpace ℝ (Fin n)) volume :=
    inferInstanceAs (VAddInvariantMeasure (Submodule.span ℤ (Set.range o.toBasis)).toAddSubgroup
      (EuclideanSpace ℝ (Fin n)) volume)
  rw [hstep1, hstep2, Real.fourier_eq,
    (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _
      ((Real.fourierIntegral_convergent_iff _).2 f.integrable),
    ← eL.tsum_eq]
  refine tsum_congr fun z => ?_
  refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ => ?_
  simp only [Submodule.vadd_def, vadd_eq_add, heL_coe, Circle.smul_def, smul_eq_mul,
    add_comm (intVec z) x]
  rw [← mFourier_neg_toTorus, toTorus_add_intVec]

/-- **Multidimensional Poisson summation formula on `ℤ^n`** for a complex-valued Schwartz function. -/
theorem poisson_summation_int {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑' z : Fin n → ℤ, f (v + intVec z) =
      ∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪v, intVec m⟫) := by
  have hcoeff : Summable (mFourierCoeff (stdPeriodization f)) := by
    have hsum : Summable (fun m : Fin n → ℤ => 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
      simpa [SchwartzMap.fourier_coe] using summable_intVec (𝓕 f) 0
    exact hsum.congr fun m => (mFourierCoeff_stdPeriodization f m).symm
  have h := hasSum_mFourier_series_apply_of_summable hcoeff (toTorus v)
  rw [stdPeriodization_toTorus] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [mFourierCoeff_stdPeriodization, mFourier_toTorus, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

/-- **Real-part lattice Poisson summation** for any real-valued Schwartz function `h` and any
real continuous linear automorphism `A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`:
`∑' z, h (A (intVec z)) = |det A|⁻¹ * ∑' m, (𝓕 h.ofRealSchwartz (A.symm† (intVec m))).re`. -/
theorem poisson_summation_linearEquiv {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∑' z : Fin n → ℤ, h (A (intVec z))) =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        ∑' m : Fin n → ℤ,
          (𝓕 (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ)
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re := by
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (ofRealSchwartz h)
  have hleft : Summable (fun z : Fin n → ℤ => g (intVec z)) := by
    simpa [zero_add] using summable_intVec g 0
  have hright : Summable (fun m : Fin n → ℤ => 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
    simpa [zero_add, SchwartzMap.fourier_coe] using summable_intVec (𝓕 g) 0
  have hpois := poisson_summation_int g 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpois
  have hre := congrArg Complex.reCLM hpois
  rw [Complex.reCLM.map_tsum hleft, Complex.reCLM.map_tsum hright] at hre
  have hlhs : (∑' z : Fin n → ℤ, Complex.reCLM (g (intVec z))) =
      ∑' z : Fin n → ℤ, h (A (intVec z)) := by
    refine tsum_congr fun z => ?_
    simp [g]
  have hrhs : (∑' m : Fin n → ℤ, Complex.reCLM (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m))) =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        ∑' m : Fin n → ℤ,
          (𝓕 (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ)
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hcomp : (g : EuclideanSpace ℝ (Fin n) → ℂ) =
        (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ) ∘ A := rfl
    rw [hcomp, fourier_comp_equiv A (ofRealSchwartz h : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hlhs, ← hrhs]
  exact hre

end PoissonSummation

/-! ## Section 3: Cohn-Elkies LP Bound and `Challenge.lean` Bridge -/

section CohnElkiesBound

/-- A Cohn-Elkies LP test function witness in dimension `n`.
No normalization `fn 0 = (𝓕 fn 0).re` is required; the effective Hermite factor is
`radius * (fn 0 / (𝓕 fn 0).re)^(1/n)`, which collapses to `radius` whenever `fn 0 = (𝓕 fn 0).re`. -/
structure CohnElkiesWitness (n : ℕ) where
  fn : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  fourier_re_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
    0 ≤ (𝓕 (ofRealSchwartz fn : EuclideanSpace ℝ (Fin n) → ℂ) y).re
  fourier_zero_re_pos :
    0 < (𝓕 (ofRealSchwartz fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re
  fn_nonpos_of_norm_ge : ∀ x : EuclideanSpace ℝ (Fin n), radius ≤ ‖x‖ → fn x ≤ 0

/-- Core Cohn-Elkies determinant inequality: if every nonzero lattice vector `A (intVec z)` has
norm at least `w.radius`, then `|det A|⁻¹ * (𝓕 w.fn 0).re ≤ w.fn 0`. -/
theorem CohnElkiesWitness.det_inv_mul_fourier_zero_le {n : ℕ} (w : CohnElkiesWitness n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hmin : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖) :
    |A.toLinearEquiv.toLinearMap.det|⁻¹ *
        (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤ w.fn 0 := by
  let gR : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A w.fn
  let gC : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (ofRealSchwartz w.fn)
  have hsum_left : Summable (fun z : Fin n → ℤ => w.fn (A (intVec z))) := by
    simpa [gR, zero_add] using summable_intVec gR 0
  have hsum_right : Summable (fun m : Fin n → ℤ =>
      (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ)
        (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (intVec m))).re) := by
    have hC : Summable (fun m : Fin n → ℤ => 𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)) := by
      simpa [zero_add, SchwartzMap.fourier_coe] using summable_intVec (𝓕 gC) 0
    have hdet_ne : |A.toLinearEquiv.toLinearMap.det| ≠ 0 :=
      abs_ne_zero.mpr A.toLinearEquiv.isUnit_det'.ne_zero
    have hre := (Complex.reCLM.summable hC).mul_left |A.toLinearEquiv.toLinearMap.det|
    refine hre.congr fun m => ?_
    have hcomp : (gC : EuclideanSpace ℝ (Fin n) → ℂ) =
        (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) ∘ A := rfl
    rw [hcomp, fourier_comp_equiv A (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) (intVec m)]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
  have hpois := poisson_summation_linearEquiv w.fn A
  have hlower : |A.toLinearEquiv.toLinearMap.det|⁻¹ *
      (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤
      ∑' z : Fin n → ℤ, w.fn (A (intVec z)) := by
    rw [hpois]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
    have h0 := hsum_right.le_tsum (0 : Fin n → ℤ) (fun m _ => w.fourier_re_nonneg _)
    simpa only [intVec_zero, map_zero] using h0
  have hsplit : (∑' z : Fin n → ℤ, w.fn (A (intVec z))) =
      w.fn 0 + ∑' z : {z : Fin n → ℤ // z ≠ 0}, w.fn (A (intVec z.1)) := by
    classical
    rw [hsum_left.tsum_eq_add_tsum_ite (0 : Fin n → ℤ), intVec_zero, map_zero]
    congr 1
    have hsub := tsum_subtype {z : Fin n → ℤ | z ≠ 0} (fun z => w.fn (A (intVec z)))
    refine Eq.trans ?_ hsub.symm
    refine tsum_congr fun z => ?_
    by_cases hz : z = 0 <;> simp [Set.indicator, hz]
  have htail : (∑' z : {z : Fin n → ℤ // z ≠ 0}, w.fn (A (intVec z.1))) ≤ 0 :=
    tsum_nonpos fun z => w.fn_nonpos_of_norm_ge _ (hmin z.1 z.2)
  linarith

/-- Any Cohn-Elkies witness necessarily satisfies `0 < w.fn 0`. -/
theorem CohnElkiesWitness.fn_zero_pos {n : ℕ} (w : CohnElkiesWitness n) : 0 < w.fn 0 := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) w.radius w.radius_pos.ne').toContinuousLinearEquiv
  have hmin : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖ := by
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have h1 : (1 : ℝ) ≤ ‖intVec z‖ := by
      have hcoord : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      have hzi : (1 : ℝ) ≤ |(z i : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hi
      exact hzi.trans hcoord
    have hA : A (intVec z) = w.radius • intVec z := rfl
    rw [hA, norm_smul, Real.norm_of_nonneg w.radius_pos.le]
    nlinarith [w.radius_pos]
  have hle := w.det_inv_mul_fourier_zero_le A hmin
  have hdet_pos : 0 < |A.toLinearEquiv.toLinearMap.det| :=
    abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hdet_pos) w.fourier_zero_re_pos) hle

/-- Effective Hermite factor `r * (fn 0 / (𝓕 fn 0).re)^(1/n)` certified by a Cohn-Elkies witness. -/
noncomputable def CohnElkiesWitness.hermiteFactor {n : ℕ} (w : CohnElkiesWitness n) : ℝ :=
  w.radius * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) ^ ((n : ℝ)⁻¹)

theorem CohnElkiesWitness.hermiteFactor_pos {n : ℕ} (w : CohnElkiesWitness n) :
    0 < w.hermiteFactor :=
  mul_pos w.radius_pos (Real.rpow_pos_of_pos (div_pos w.fn_zero_pos w.fourier_zero_re_pos) _)

theorem CohnElkiesWitness.hermiteFactor_le_radius {n : ℕ} (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) :
    w.hermiteFactor ≤ w.radius := by
  unfold hermiteFactor
  have hrat : w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤ 1 :=
    (div_le_one w.fourier_zero_re_pos).mpr hnorm
  have hpow : (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) ^ ((n : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one (div_pos w.fn_zero_pos w.fourier_zero_re_pos).le hrat (by positivity)
  nlinarith [w.radius_pos]

/-- Build the invertible continuous linear automorphism `x ↦ c • (realM B *ᵥ x)` on
`EuclideanSpace ℝ (Fin n)` for a full-rank `B : Basis n` and nonzero scale `c : ℝ`. -/
noncomputable def scaledBasisEquiv {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let M : Matrix (Fin n) (Fin n) ℝ := realM B
  have hdetM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let L_M : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdetM, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdetM, Matrix.one_mulVec])
  let A_B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (L_M.trans e.symm)
  let S_c : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) c hc
  (A_B.trans S_c).toContinuousLinearEquiv

theorem scaledBasisEquiv_apply_intVec {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (z : Fin n → ℤ) :
    scaledBasisEquiv hB hc (intVec z) = c • intVec (fun i => ∑ j, B i j * z j) := by
  ext i
  simp [scaledBasisEquiv, realM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, intVec]

theorem det_scaledBasisEquiv {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (scaledBasisEquiv hB hc).toLinearEquiv.toLinearMap.det = c ^ n * (B.det : ℝ) := by
  let M : Matrix (Fin n) (Fin n) ℝ := realM B
  have hdetM : M.det = (B.det : ℝ) := by
    simpa [M, realM] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hB_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let L_M : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => funext fun i => by
        change (M.mulVec (M⁻¹.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hB_unit, Matrix.one_mulVec])
      (LinearMap.ext fun v => funext fun i => by
        change (M⁻¹.mulVec (M.mulVec v)) i = v i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hB_unit, Matrix.one_mulVec])
  let A_B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (L_M.trans e.symm)
  have hdetAB : A_B.toLinearMap.det = (B.det : ℝ) := by
    have hconj : A_B.toLinearMap =
        e.symm.toLinearMap.comp (L_M.toLinearMap.comp e.symm.symm.toLinearMap) := rfl
    rw [hconj, LinearMap.det_conj L_M.toLinearMap e.symm]
    have hLM : L_M.toLinearMap = Matrix.toLin' M := rfl
    rw [hLM, LinearMap.det_toLin', hdetM]
  have hcomp : (scaledBasisEquiv hB hc).toLinearEquiv.toLinearMap =
      (c • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).comp
        A_B.toLinearMap := by
    ext x i
    simp [scaledBasisEquiv, A_B, L_M, M, e]
  rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin, hdetAB]

theorem squaredNorm_pos_of_ne_zero {n : ℕ} {v : Vector n} (hv : v ≠ 0) :
    0 < squaredNorm v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Every full-rank integer basis `B : Basis n` (`0 < n`) attains a shortest nonzero lattice vector. -/
theorem exists_shortest_inLattice {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u := by
  classical
  let P : ℕ → Prop := fun k => ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧ squaredNorm v = (k : ℤ)
  have hex : ∃ k : ℕ, P k := by
    let v0 : Vector n := fun i => B i ⟨0, hn⟩
    have hv0_ne : v0 ≠ 0 := (SameLattice.refl B).col_ne_zero hB ⟨0, hn⟩
    have hv0_in : InLattice B v0 := (SameLattice.refl B).col_inLattice ⟨0, hn⟩
    have hv0_pos : 0 ≤ squaredNorm v0 := (squaredNorm_pos_of_ne_zero hv0_ne).le
    refine ⟨(squaredNorm v0).toNat, v0, hv0_ne, hv0_in, (Int.toNat_of_nonneg hv0_pos).symm⟩
  let k0 := Nat.find hex
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ := Nat.find_spec hex
  refine ⟨v, hv_ne, hv_in, fun u hu_ne hu_in => ?_⟩
  have hu_nonneg : 0 ≤ squaredNorm u := (squaredNorm_pos_of_ne_zero hu_ne).le
  have hk_le : k0 ≤ (squaredNorm u).toNat :=
    Nat.find_min' hex ⟨u, hu_ne, hu_in, (Int.toNat_of_nonneg hu_nonneg).symm⟩
  rw [hv_sq, ← Int.toNat_of_nonneg hu_nonneg]
  exact_mod_cast hk_le

/-- **Cohn-Elkies Shortest-Vector Bound**: any shortest nonzero lattice vector `v` of a full-rank
integer basis `B : Basis n` (`0 < n`) satisfies `√(‖v‖²) ≤ w.hermiteFactor * |B.det|^(1/n)`. -/
theorem shortest_vector_le_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) {v : Vector n} (hv_ne : v ≠ 0)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    Real.sqrt (squaredNorm v : ℝ) ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  set lam1 : ℝ := Real.sqrt (squaredNorm v : ℝ)
  have hsq_pos : (0 : ℝ) < (squaredNorm v : ℝ) := by
    exact_mod_cast squaredNorm_pos_of_ne_zero hv_ne
  have hlam1_pos : 0 < lam1 := Real.sqrt_pos.mpr hsq_pos
  set c : ℝ := w.radius / lam1
  have hc_pos : 0 < c := div_pos w.radius_pos hlam1_pos
  let A := scaledBasisEquiv hB hc_pos.ne'
  have hminA : ∀ z : Fin n → ℤ, z ≠ 0 → w.radius ≤ ‖A (intVec z)‖ := by
    intro z hz
    rw [scaledBasisEquiv_apply_intVec, norm_smul, Real.norm_of_nonneg hc_pos.le]
    let u : Vector n := fun i => ∑ j, B i j * z j
    have hu_in : InLattice B u := ⟨z, fun _ => rfl⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      have hdet : IsUnit (realM B).det := isUnit_iff_ne_zero.mpr (det_realM_ne_zero hB)
      have hmv : (realM B).mulVec (fun j => (z j : ℝ)) = 0 := by
        ext i
        have hi : (u i : ℝ) = 0 := by rw [congrFun h0 i]; simp
        simpa [u, realM, Matrix.mulVec, dotProduct] using hi
      have hinv := congrArg (realM B)⁻¹.mulVec hmv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hz (funext fun j => by
        have hj : (z j : ℝ) = 0 := congrFun hinv j
        exact_mod_cast hj)
    have hle_sq : (squaredNorm v : ℝ) ≤ (squaredNorm u : ℝ) := by
      exact_mod_cast hv_min u hu_ne hu_in
    have hnorm_u : ‖intVec u‖ = Real.sqrt (squaredNorm u : ℝ) := by
      have hsq : ‖intVec u‖ ^ 2 = (squaredNorm u : ℝ) := norm_sq_intVec u
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hlam1_le : lam1 ≤ ‖intVec u‖ := by
      rw [hnorm_u]
      exact Real.sqrt_le_sqrt hle_sq
    calc w.radius = c * lam1 := by simp [c, div_mul_cancel₀ _ hlam1_pos.ne']
      _ ≤ c * ‖intVec u‖ := mul_le_mul_of_nonneg_left hlam1_le hc_pos.le
  have hbound := w.det_inv_mul_fourier_zero_le A hminA
  have hdetA : |A.toLinearEquiv.toLinearMap.det| = c ^ n * |(B.det : ℝ)| := by
    rw [det_scaledBasisEquiv, abs_mul, abs_of_pos (pow_pos hc_pos n)]
  have hdetB_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have hdetA_pos : 0 < |A.toLinearEquiv.toLinearMap.det| := by
    rw [hdetA]; positivity
  have hmul : (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ≤
      w.fn 0 * (c ^ n * |(B.det : ℝ)|) := by
    rw [← hdetA]
    have := mul_le_mul_of_nonneg_left hbound hdetA_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hdetA_pos.ne', one_mul, mul_comm] at this
  have hpow_le : lam1 ^ n ≤
      w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
        |(B.det : ℝ)| := by
    have hcn : c ^ n = w.radius ^ n / lam1 ^ n := div_pow w.radius lam1 n
    rw [hcn] at hmul
    have h1 : (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re * lam1 ^ n ≤
        w.fn 0 * w.radius ^ n * |(B.det : ℝ)| := by
      have hmul' := mul_le_mul_of_nonneg_right hmul (pow_pos hlam1_pos n).le
      have hcancel : w.fn 0 * (w.radius ^ n / lam1 ^ n * |(B.det : ℝ)|) * lam1 ^ n =
          w.fn 0 * w.radius ^ n * |(B.det : ℝ)| := by
        field_simp
      linarith
    have h2 := (le_div_iff₀' w.fourier_zero_re_pos).mpr h1
    calc lam1 ^ n ≤ w.fn 0 * w.radius ^ n * |(B.det : ℝ)| /
            (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := h2
      _ = w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
            |(B.det : ℝ)| := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrhs_eq :
      (w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
        |(B.det : ℝ)|) ^ ((n : ℝ)⁻¹) =
      w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
    have hrat_pos : 0 < w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re :=
      div_pos w.fn_zero_pos w.fourier_zero_re_pos
    have hrad_pow : 0 ≤ w.radius ^ n := pow_nonneg w.radius_pos.le n
    rw [Real.mul_rpow (mul_nonneg hrad_pow hrat_pos.le) hdetB_pos.le,
      Real.mul_rpow hrad_pow hrat_pos.le,
      ← Real.rpow_natCast w.radius n, ← Real.rpow_mul w.radius_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rfl
  have hlhs_eq : (lam1 ^ n) ^ ((n : ℝ)⁻¹) = lam1 := by
    rw [← Real.rpow_natCast lam1 n, ← Real.rpow_mul hlam1_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  calc lam1 = (lam1 ^ n) ^ ((n : ℝ)⁻¹) := hlhs_eq.symm
    _ ≤ (w.radius ^ n * (w.fn 0 / (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) *
          |(B.det : ℝ)|) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    _ = w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := hrhs_eq

/-- **Finite-Dimension Cohn-Elkies LP Theorem**: for any `0 < n`, any full-rank `B : Basis n`,
and any Cohn-Elkies witness `w`, there exists a nonzero lattice vector `v` of `B` with
`√(‖v‖²) ≤ w.hermiteFactor * |B.det|^(1/n)`. -/
theorem exists_short_vector_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      Real.sqrt (squaredNorm v : ℝ) ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨v, hv_ne, hv_in, hv_min⟩ := exists_shortest_inLattice hn hB
  exact ⟨v, hv_ne, hv_in, shortest_vector_le_of_cohnElkies hn hB w hv_ne hv_min⟩

/-- Squared-norm form of `exists_short_vector_of_cohnElkies`. -/
theorem exists_short_vector_sq_of_cohnElkies {n : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ w.hermiteFactor ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ)) := by
  obtain ⟨v, hv_ne, hv_in, hle⟩ := exists_short_vector_of_cohnElkies hn hB w
  refine ⟨v, hv_ne, hv_in, ?_⟩
  have hdet_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hB
  have hsq_nonneg : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (squaredNorm_pos_of_ne_zero hv_ne).le
  have hle' : Real.sqrt (squaredNorm v : ℝ) ≤
      w.hermiteFactor * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹) := by
    simpa [Int.cast_abs] using hle
  have hsq := (Real.sqrt_le_iff.mp hle').2
  calc (squaredNorm v : ℝ)
      ≤ (w.hermiteFactor * ((|B.det| : ℤ) : ℝ) ^ ((n : ℝ)⁻¹)) ^ 2 := hsq
    _ = w.hermiteFactor ^ 2 * ((|B.det| : ℤ) : ℝ) ^ (2 / (n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hdet_pos.le]
        congr 2; ring

/-- Normalized Cohn-Elkies theorem: when `w.fn 0 ≤ (𝓕 w.fn 0).re` (in particular when
`w.fn 0 = (𝓕 w.fn 0).re`), the bound holds directly with radius `w.radius`. -/
theorem exists_short_vector_of_cohnElkies_normalized {n : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) :
    ∃ v : Vector n, v ≠ 0 ∧ InLattice B v ∧
      Real.sqrt (squaredNorm v : ℝ) ≤ w.radius * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨v, hv_ne, hv_in, hle⟩ := exists_short_vector_of_cohnElkies hn hB w
  refine ⟨v, hv_ne, hv_in, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (w.hermiteFactor_le_radius hnorm) (by positivity)

/-- **Direct `Challenge.lean` bridge**: given a Cohn-Elkies witness `w` with effective Hermite
factor `≤ a / b`, any exact shortest nonzero lattice vector `v` of `B` satisfies
`HermiteSVP.HermiteShortVector a b B v`. -/
theorem hermiteShortVector_of_cohnElkies {n a b : ℕ} (hn : 0 < n) {B : Basis n} (hB : B.det ≠ 0)
    (w : CohnElkiesWitness n) {v : Vector n} (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u)
    (hfac : w.hermiteFactor ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B v := by
  refine ⟨hv_ne, hv_in, ?_⟩
  unfold HermiteLengthBound
  calc Real.sqrt (squaredNorm v : ℝ)
      ≤ w.hermiteFactor * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) :=
        shortest_vector_le_of_cohnElkies hn hB w hv_ne hv_min
    _ ≤ (a : ℝ) / (b : ℝ) * (|B.det| : ℝ) ^ ((n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)

/-- Normalized `Challenge.lean` bridge when `w.fn 0 ≤ (𝓕 w.fn 0).re` and `w.radius ≤ a / b`. -/
theorem hermiteShortVector_of_cohnElkies_normalized {n a b : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n)
    (hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    {v : Vector n} (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector n, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u)
    (hr : w.radius ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B v :=
  hermiteShortVector_of_cohnElkies hn hB w hv_ne hv_in hv_min
    ((w.hermiteFactor_le_radius hnorm).trans hr)

/-- Existence form of the `Challenge.lean` bridge. -/
theorem exists_hermiteShortVector_of_cohnElkies {n a b : ℕ} (hn : 0 < n) {B : Basis n}
    (hB : B.det ≠ 0) (w : CohnElkiesWitness n) (hfac : w.hermiteFactor ≤ (a : ℝ) / (b : ℝ)) :
    ∃ v : Vector n, HermiteShortVector a b B v := by
  obtain ⟨v, hv_ne, hv_in, hv_min⟩ := exists_shortest_inLattice hn hB
  exact ⟨v, hermiteShortVector_of_cohnElkies hn hB w hv_ne hv_in hv_min hfac⟩

end CohnElkiesBound

/-! ## Section 4: Pure-Mathlib Gaussian and Radial Polynomial-Gaussian Schwartz Functions -/

section RadialPolyGaussian

private theorem norm_iteratedFDeriv_real_cexp (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← ((Complex.contDiff_exp (𝕜 := ℂ) (n := n)).contDiffAt).restrictScalars_iteratedFDeriv
      (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

private theorem one_add_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ} :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
  set u := 1 + r
  rcases lt_or_ge |u| 1 with hu | hu
  · have h := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) m
    rw [div_le_iff₀ (by positivity)] at h
    have hC : 1 ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc (a / 2) ^ m ≤ Real.exp (a / 2) * (m ! : ℝ) := h
        _ ≤ Real.exp a * (m ! : ℝ) := by gcongr; linarith
        _ = (m ! : ℝ) * Real.exp a := mul_comm _ _
    refine le_trans ?_ hC
    calc u ^ m * Real.exp (-a * r ^ 2) ≤ |u| ^ m * Real.exp (-a * r ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow u m))
            (Real.exp_pos _).le
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg u) hu.le)
          (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · have hexp : Real.exp (-a * r ^ 2) ≤ Real.exp a * Real.exp (-(a / 2 * u ^ 2)) := by
      rw [← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg (r - 1)]
    have hpow : u ^ m ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (x := a / 2 * u ^ 2) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      calc u ^ m ≤ |u| ^ m := (le_abs_self _).trans_eq (abs_pow u m)
        _ ≤ (|u| ^ 2) ^ m := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hu (by omega)
        _ = (u ^ 2) ^ m := by rw [sq_abs]
        _ = (a / 2) ^ m * (u ^ 2) ^ m / (a / 2) ^ m := by field_simp
        _ ≤ Real.exp (a / 2 * u ^ 2) * (m ! : ℝ) / (a / 2) ^ m := by gcongr
        _ = (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by ring
    calc u ^ m * Real.exp (-a * r ^ 2)
        ≤ (m ! : ℝ) / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) *
            (Real.exp a * Real.exp (-(a / 2 * u ^ 2))) := by gcongr
      _ = (m ! : ℝ) / (a / 2) ^ m * Real.exp a := by
        rw [mul_assoc, mul_left_comm (Real.exp (a / 2 * u ^ 2)), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex Gaussian `x ↦ exp (-b * ‖x‖ ^ 2)` as a Schwartz function (`0 < b.re`). -/
noncomputable def gaussianSchwartz {b : ℂ} (hb : 0 < b.re) : 𝓢(E, ℂ) where
  toFun x := Complex.exp (-b * (‖x‖ : ℂ) ^ 2)
  smooth' := by
    have h : ContDiff ℝ ∞ fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    simp only [Complex.ofReal_pow] at h
    exact Complex.contDiff_exp.comp (contDiff_const.mul h)
  decay' k n := by
    set f : E → ℂ := fun x => -b * (‖x‖ : ℂ) ^ 2
    have hf : f.HasTemperateGrowth := by
      have : f = fun x => (-b) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by ext; simp [f]
      rw [this]
      exact (Function.HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E))
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    set m := k + k₁ * n
    refine ⟨(n ! : ℝ) * (1 + C₁) ^ n * ((m ! : ℝ) / (b.re / 2) ^ m * Real.exp b.re), fun x => ?_⟩
    have hfx : ‖Complex.exp (f x)‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [f, ← Complex.ofReal_pow]
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := by
      intro i hi hin
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp [hC₁])
            (one_le_pow₀ (by simp))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ => (norm_iteratedFDeriv_real_cexp i (f x)).le) hD
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k *
            ((n ! : ℝ) * Real.exp (-b.re * ‖x‖ ^ 2) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by
          rw [← hfx]
          gcongr
          · simp
          · exact hcomp
      _ = (n ! : ℝ) * (1 + C₁) ^ n * ((1 + ‖x‖) ^ m * Real.exp (-b.re * ‖x‖ ^ 2)) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_pow_mul_exp_neg_mul_sq_le hb m) (by positivity)

@[simp]
theorem gaussianSchwartz_apply {b : ℂ} (hb : 0 < b.re) (x : E) :
    gaussianSchwartz hb x = Complex.exp (-b * (‖x‖ : ℂ) ^ 2) := rfl

/-- Real Gaussian `x ↦ exp (-a * ‖x‖ ^ 2)` as a real-valued Schwartz function (`0 < a`). -/
noncomputable def realGaussian {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) :=
  (gaussianSchwartz (E := E) (b := (a : ℂ)) (by simpa using ha)).postcompCLM Complex.reCLM

@[simp]
theorem realGaussian_apply {a : ℝ} (ha : 0 < a) (x : E) :
    realGaussian ha x = Real.exp (-a * ‖x‖ ^ 2) := by
  simp only [realGaussian, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    gaussianSchwartz_apply]
  have hexp : -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma hasTemperateGrowth_eval_mul_norm_sq (p : ℝ[X]) (c : ℝ) :
    Function.HasTemperateGrowth (fun x : E => p.eval (c * ‖x‖ ^ 2)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr
    simp_rw [Polynomial.eval_add]
    exact hq.add hr
  · intro m b
    simp_rw [Polynomial.eval_monomial]
    exact (Function.HasTemperateGrowth.const b).mul
      (((Function.HasTemperateGrowth.const c).mul (Function.hasTemperateGrowth_norm_sq E)).pow m)

/-- Radial polynomial-Gaussian Schwartz function `x ↦ p.eval (c * ‖x‖ ^ 2) * exp (-a * ‖x‖ ^ 2)`. -/
noncomputable def radialPolyGaussian (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : E => p.eval (c * ‖x‖ ^ 2)) (realGaussian (E := E) ha)

@[simp]
theorem radialPolyGaussian_apply (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    radialPolyGaussian p c ha x = p.eval (c * ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2) := by
  rw [radialPolyGaussian, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_mul_norm_sq p c)]
  simp only [realGaussian, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    gaussianSchwartz_apply, smul_eq_mul]
  congr 1
  have hexp : -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem radialPolyGaussian_add (p q : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (p + q) c ha =
      radialPolyGaussian p c ha + radialPolyGaussian q c ha := by
  ext x; simp [add_mul]

theorem radialPolyGaussian_sub (p q : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (p - q) c ha =
      radialPolyGaussian p c ha - radialPolyGaussian q c ha := by
  ext x; simp [sub_mul]

theorem radialPolyGaussian_C_mul (r : ℝ) (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (Polynomial.C r * p) c ha = r • radialPolyGaussian p c ha := by
  ext x; simp [mul_assoc]

theorem radialPolyGaussian_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (c : ℝ) {a : ℝ}
    (ha : 0 < a) :
    radialPolyGaussian (E := E) (∑ i ∈ s, f i) c ha =
      ∑ i ∈ s, radialPolyGaussian (f i) c ha := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, radialPolyGaussian_add, ih, Finset.sum_insert hi]

end RadialPolyGaussian

/-! ## Section 5: Bessel-Free Laguerre-Gaussian Fourier Eigenfunction Theorem via Laplacian -/

section LaguerreFourier

/-- Standard unit coordinate vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def eVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private theorem inner_eVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, eVec i⟫ = x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [eVec, dotProduct]

/-- Schwartz Laplacian `Δ f = ∑_i ∂_{e_i} (∂_{e_i} f)` on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def schwartzLaplacian {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ i : Fin n, ∂_{eVec i} (∂_{eVec i} f)

private theorem fourier_schwartzLaplacian {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (schwartzLaplacian f : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((-(4 * Real.pi ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by
  have hsum : 𝓕 (schwartzLaplacian f) = ∑ i : Fin n, 𝓕 (∂_{eVec i} (∂_{eVec i} f)) := by
    unfold schwartzLaplacian
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
    simp
  have hval : 𝓕 (schwartzLaplacian f : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ∑ i : Fin n, (𝓕 (∂_{eVec i} (∂_{eVec i} f)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) y := by
    rw [← SchwartzMap.fourier_coe, hsum]
    simp
  rw [hval]
  have hterm : ∀ i : Fin n,
      (𝓕 (∂_{eVec i} (∂_{eVec i} f)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) y =
        ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by
    intro i
    rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    have htg : (inner ℝ · (eVec i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg, inner_eVec_right, SchwartzMap.fourier_coe]
    simp only [smul_eq_mul, Complex.real_smul]
    have hI : (2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ)) =
        ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((y i : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * ((y i : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y)))
        = ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * (y i : ℂ))) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by ring
      _ = ((-(4 * Real.pi ^ 2 * (y i) ^ 2) : ℝ) : ℂ) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) y := by rw [hI]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Helper: compute `∂_m f x` from a 1D `HasDerivAt` along `s ↦ f (x + s • m)`. -/
private theorem lineDerivOp_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E, F)) (m x : E) (v : F)
    (hv : HasDerivAt (fun s : ℝ => f (x + s • m)) v 0) :
    (∂_{m} f : 𝓢(E, F)) x = v := by
  rw [SchwartzMap.lineDerivOp_apply]
  exact hv.deriv

/-- Complex radial polynomial-Gaussian `φ p x = p(2π‖x‖²) * exp(-π‖x‖²)`. -/
private noncomputable def phiC {n : ℕ} (p : ℝ[X]) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ofRealSchwartz (radialPolyGaussian p (2 * Real.pi) Real.pi_pos)

private theorem phiC_apply {n : ℕ} (p : ℝ[X]) (x : EuclideanSpace ℝ (Fin n)) :
    phiC p x = ((p.eval (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  simp [phiC]

private theorem norm_sq_add_smul_eVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    ‖x + s • eVec i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * s + s ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, inner_eVec_right]
  have he : ‖eVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [eVec]
  rw [he, mul_one, sq_abs]
  ring

private theorem hasDerivAt_poly_mul_exp (P Q : ℝ[X]) (s : ℝ) :
    HasDerivAt (fun u : ℝ => P.eval u * Real.exp (Q.eval u))
      ((P.derivative.eval s + P.eval s * Q.derivative.eval s) * Real.exp (Q.eval s)) s := by
  have hP : HasDerivAt (fun u : ℝ => P.eval u) (P.derivative.eval s) s := P.hasDerivAt s
  have hQ : HasDerivAt (fun u : ℝ => Real.exp (Q.eval u))
      (Real.exp (Q.eval s) * Q.derivative.eval s) s := (Q.hasDerivAt s).exp
  have hmul := hP.mul hQ
  have hval : P.derivative.eval s * Real.exp (Q.eval s) +
      P.eval s * (Real.exp (Q.eval s) * Q.derivative.eval s) =
      (P.derivative.eval s + P.eval s * Q.derivative.eval s) * Real.exp (Q.eval s) := by ring
  rw [hval] at hmul
  exact hmul

private noncomputable def tLinePoly {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ[X] :=
  Polynomial.C (2 * Real.pi * ‖x‖ ^ 2) +
    Polynomial.C (4 * Real.pi * x i) * Polynomial.X +
    Polynomial.C (2 * Real.pi) * Polynomial.X ^ 2

private theorem eval_tLinePoly {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    (tLinePoly x i).eval s = 2 * Real.pi * ‖x + s • eVec i‖ ^ 2 := by
  rw [norm_sq_add_smul_eVec]
  simp only [tLinePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

private theorem eval_tLinePoly_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tLinePoly x i).eval 0 = 2 * Real.pi * ‖x‖ ^ 2 := by
  rw [eval_tLinePoly, zero_smul, add_zero]

private theorem eval_deriv_tLinePoly_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tLinePoly x i).derivative.eval 0 = 4 * Real.pi * x i := by
  simp only [tLinePoly, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_pow]
  ring

private theorem lineDeriv_phiC {n : ℕ} (p : ℝ[X]) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{eVec i} (phiC (n := n) p) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      ((4 * Real.pi * x i *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  refine lineDerivOp_eq_of_hasDerivAt (phiC (n := n) p) (eVec i) x _ ?_
  set P : ℝ[X] := p.comp (tLinePoly x i)
  set Q : ℝ[X] := Polynomial.C (-(1 / 2 : ℝ)) * tLinePoly x i
  have heq : (fun s : ℝ => phiC (n := n) p (x + s • eVec i)) =
      (fun s : ℝ => ((P.eval s * Real.exp (Q.eval s) : ℝ) : ℂ)) := by
    funext s
    rw [phiC_apply]
    simp only [P, Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, eval_tLinePoly]
    congr 2
    ring
  rw [heq]
  have hd := (hasDerivAt_poly_mul_exp P Q 0).ofReal_comp
  have hval : (P.derivative.eval 0 + P.eval 0 * Q.derivative.eval 0) * Real.exp (Q.eval 0) =
      4 * Real.pi * x i *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
    simp only [P, Q, Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_sub, eval_tLinePoly_zero, eval_deriv_tLinePoly_zero]
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 := by ring
    rw [hexp]
    ring
  rw [hval] at hd
  exact hd

private theorem lineDeriv_lineDeriv_phiC {n : ℕ} (p : ℝ[X]) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{eVec i} (∂_{eVec i} (phiC (n := n) p)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      ((4 * Real.pi *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
          4 * Real.pi * (x i) ^ 2 *
            ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
              (2 * Real.pi * ‖x‖ ^ 2))) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  set q : ℝ[X] := p.derivative - Polynomial.C (1 / 2) * p
  set lin : ℝ[X] := Polynomial.C (4 * Real.pi * x i) + Polynomial.C (4 * Real.pi) * Polynomial.X
  set P : ℝ[X] := lin * q.comp (tLinePoly x i)
  set Q : ℝ[X] := Polynomial.C (-(1 / 2 : ℝ)) * tLinePoly x i
  refine lineDerivOp_eq_of_hasDerivAt (∂_{eVec i} (phiC (n := n) p)) (eVec i) x _ ?_
  have heq : (fun s : ℝ => (∂_{eVec i} (phiC (n := n) p) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x + s • eVec i)) =
      (fun s : ℝ => ((P.eval s * Real.exp (Q.eval s) : ℝ) : ℂ)) := by
    funext s
    rw [lineDeriv_phiC]
    have hcoord : (x + s • eVec i) i = x i + s := by simp [eVec]
    rw [hcoord]
    simp only [P, Q, lin, q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, eval_tLinePoly]
    congr 1
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x + s • eVec i‖ ^ 2) =
        -Real.pi * ‖x + s • eVec i‖ ^ 2 := by ring
    rw [hexp]
    ring
  rw [heq]
  have hd := (hasDerivAt_poly_mul_exp P Q 0).ofReal_comp
  have hlin0 : lin.eval 0 = 4 * Real.pi * x i := by
    simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hlin'0 : lin.derivative.eval 0 = 4 * Real.pi := by
    simp only [lin, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, Polynomial.eval_one]
    ring
  have hval : (P.derivative.eval 0 + P.eval 0 * Q.derivative.eval 0) * Real.exp (Q.eval 0) =
      4 * Real.pi *
        ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
          4 * Real.pi * (x i) ^ 2 *
            ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
              (2 * Real.pi * ‖x‖ ^ 2))) *
        Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    simp only [P, Q, Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, hlin0, hlin'0, eval_tLinePoly_zero, eval_deriv_tLinePoly_zero]
    have hqd : q.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) =
        p.derivative.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) -
          (1 / 2 : ℝ) * p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) := by
      simp only [q, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hq0 : q.eval (2 * Real.pi * ‖x‖ ^ 2) =
        p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) -
          (1 / 2 : ℝ) * p.eval (2 * Real.pi * ‖x‖ ^ 2) := by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hexp : -(1 / 2 : ℝ) * (2 * Real.pi * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 := by ring
    rw [hqd, hq0, hexp]
    simp only [Polynomial.eval_sub]
    ring
  rw [hval] at hd
  exact hd

private theorem schwartzLaplacian_phiC {n : ℕ} (p : ℝ[X]) (x : EuclideanSpace ℝ (Fin n)) :
    schwartzLaplacian (phiC p) x =
      ((4 * Real.pi *
        (2 * (2 * Real.pi * ‖x‖ ^ 2) * p.derivative.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) +
          ((n : ℝ) - 2 * (2 * Real.pi * ‖x‖ ^ 2)) * p.derivative.eval (2 * Real.pi * ‖x‖ ^ 2) +
          ((2 * Real.pi * ‖x‖ ^ 2) / 2 - (n : ℝ) / 2) * p.eval (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  unfold schwartzLaplacian
  rw [sum_apply]
  have hsum_eq : (∑ i : Fin n, (∂_{eVec i} (∂_{eVec i} (phiC p)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x) =
      ∑ i : Fin n,
        ((4 * Real.pi *
          ((p.derivative - Polynomial.C (1 / 2) * p).eval (2 * Real.pi * ‖x‖ ^ 2) +
            4 * Real.pi * (x i) ^ 2 *
              ((p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval
                (2 * Real.pi * ‖x‖ ^ 2))) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ => lineDeriv_lineDeriv_phiC p i x
  rw [hsum_eq, ← Complex.ofReal_sum]
  congr 1
  set t : ℝ := 2 * Real.pi * ‖x‖ ^ 2
  set A : ℝ := (p.derivative - Polynomial.C (1 / 2) * p).eval t
  set B : ℝ := (p.derivative.derivative - p.derivative + Polynomial.C (1 / 4) * p).eval t
  set E : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)
  have hsum_sq : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrew : (∑ i : Fin n, 4 * Real.pi * (A + 4 * Real.pi * (x i) ^ 2 * B) * E) =
      ∑ i : Fin n, (4 * Real.pi * A * E + (16 * Real.pi ^ 2 * B * E) * (x i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsum_sq]
  simp only [A, B, t, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-! ### Generalized Laguerre Polynomials `L_k^{(α)}(X)` -/

/-- Descending Pochhammer product `x (x - 1) ... (x - m + 1)`. -/
noncomputable def descPoch (x : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (x - (i : ℝ))

private theorem descPoch_zero (x : ℝ) : descPoch x 0 = 1 := by simp [descPoch]

private theorem descPoch_succ (x : ℝ) (m : ℕ) :
    descPoch x (m + 1) = descPoch x m * (x - (m : ℝ)) := by
  simp [descPoch, Finset.prod_range_succ]

private theorem descPoch_succ_left (x : ℝ) (m : ℕ) :
    descPoch (x + 1) (m + 1) = (x + 1) * descPoch x m := by
  induction m with
  | zero => simp [descPoch]
  | succ m ih =>
    rw [descPoch_succ, ih, descPoch_succ]
    push_cast
    ring

/-- `j`-th coefficient of the generalized Laguerre polynomial `L_k^{(α)}(X)`. -/
noncomputable def genLaguerreCoeff (α : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then
    (-1 : ℝ) ^ j * descPoch (α + (k : ℝ)) (k - j) /
      (((k - j).factorial * j.factorial : ℕ) : ℝ)
  else 0

/-- Generalized Laguerre polynomial `L_k^{(α)}(X)`. -/
noncomputable def genLaguerre (α : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (genLaguerreCoeff α k j) * Polynomial.X ^ j

theorem coeff_genLaguerre (α : ℝ) (k j : ℕ) :
    (genLaguerre α k).coeff j = genLaguerreCoeff α k j := by
  unfold genLaguerre
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ k
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · simp [genLaguerreCoeff, hj]
    · intro b hb
      have hb' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hne : j ≠ b := fun h => hj (h ▸ hb')
      simp [hne]

theorem genLaguerre_zero (α : ℝ) : genLaguerre α 0 = 1 := by
  ext j
  rw [coeff_genLaguerre]
  rcases j with _ | j
  · simp [genLaguerreCoeff, descPoch_zero]
  · simp [genLaguerreCoeff, Polynomial.coeff_one]

theorem genLaguerre_one (α : ℝ) : genLaguerre α 1 = Polynomial.C (α + 1) - Polynomial.X := by
  ext j
  rw [coeff_genLaguerre, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X]
  match j with
  | 0 => simp [genLaguerreCoeff, descPoch]
  | 1 => simp [genLaguerreCoeff, descPoch_zero]
  | j + 2 => simp [genLaguerreCoeff]

/-- Laguerre differential equation: `X L_k'' + (α + 1 - X) L_k' + k L_k = 0`. -/
theorem genLaguerre_ode (α : ℝ) (k : ℕ) :
    Polynomial.X * (genLaguerre α k).derivative.derivative +
      (Polynomial.C (α + 1) - Polynomial.X) * (genLaguerre α k).derivative +
      Polynomial.C (k : ℝ) * genLaguerre α k = 0 := by
  ext j
  have hstep : ((j + 1 : ℕ) : ℝ) * (α + ((j + 1 : ℕ) : ℝ)) * genLaguerreCoeff α k (j + 1) =
      -((k : ℝ) - (j : ℝ)) * genLaguerreCoeff α k j := by
    by_cases hjk : j + 1 ≤ k
    · have hjk0 : j ≤ k := by omega
      simp only [genLaguerreCoeff, hjk, hjk0, ↓reduceIte]
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hdp : descPoch (α + (k : ℝ)) (k - j) =
          descPoch (α + (k : ℝ)) (k - (j + 1)) * (α + ((j + 1 : ℕ) : ℝ)) := by
        rw [hsub, descPoch_succ]
        have hnat : ((k - (j + 1) : ℕ) : ℝ) = (k : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hjk]
        rw [hnat]
        ring
      have hfac1 : ((k - j).factorial : ℝ) =
          ((k : ℝ) - (j : ℝ)) * ((k - (j + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
        have : ((k - (j + 1) + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          have h1 : k - (j + 1) + 1 = k - j := by omega
          rw [h1, Nat.cast_sub hjk0]
        rw [this]
      have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfk_ne : ((k - (j + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfj_ne : (j.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkj_ne : (k : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (k : ℝ) := by exact_mod_cast (show j < k by omega)
        linarith
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hdp, Nat.cast_mul, Nat.cast_mul, hfac1, hfac2, pow_succ]
      field_simp
    · by_cases hjeq : j = k
      · subst hjeq
        simp [genLaguerreCoeff]
      · have hgt : ¬ j ≤ k := by omega
        simp [genLaguerreCoeff, hjk, hgt]
  rcases j with _ | j
  · simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul_zero,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      coeff_genLaguerre, Nat.cast_zero, zero_add] at hstep ⊢
    push_cast at hstep ⊢
    linarith
  · simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      coeff_genLaguerre]
    push_cast at hstep ⊢
    linarith

/-- Generalized Laguerre 3-term recurrence:
`(k + 2) L_{k+2} = (2k + α + 3 - X) L_{k+1} - (k + α + 1) L_k`. -/
theorem genLaguerre_succ_succ (α : ℝ) (k : ℕ) :
    Polynomial.C ((k + 2 : ℕ) : ℝ) * genLaguerre α (k + 2) =
      (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ) + α + 1) - Polynomial.X) * genLaguerre α (k + 1) -
        Polynomial.C (((k + 1 : ℕ) : ℝ) + α) * genLaguerre α k := by
  ext j
  rcases j with _ | j
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_X_mul_zero,
      coeff_genLaguerre, genLaguerreCoeff, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
      Nat.sub_zero, Nat.factorial_zero, mul_one, sub_zero]
    have hdp2 : descPoch (α + ((k + 2 : ℕ) : ℝ)) (k + 2) =
        (α + ((k + 2 : ℕ) : ℝ)) * descPoch (α + ((k + 1 : ℕ) : ℝ)) (k + 1) := by
      have h := descPoch_succ_left (α + ((k + 1 : ℕ) : ℝ)) (k + 1)
      have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hdp1 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        (α + ((k + 1 : ℕ) : ℝ)) * descPoch (α + (k : ℝ)) k := by
      have h := descPoch_succ_left (α + (k : ℝ)) k
      have heq : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hf2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    rw [hdp2, hdp1, hf2, hf1]
    field_simp
    push_cast
    ring
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_X_mul,
      coeff_genLaguerre]
    by_cases hj : j + 1 ≤ k + 2
    · by_cases htop : j = k + 1
      · subst j
        have h1 : ¬ k + 2 ≤ k + 1 := by omega
        have h2 : ¬ k + 2 ≤ k := by omega
        simp only [genLaguerreCoeff, le_refl, h1, h2, ↓reduceIte, Nat.sub_self, descPoch_zero,
          Nat.factorial_zero, one_mul, mul_zero, zero_sub, sub_zero]
        have hf : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hf1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hf, pow_succ]
        field_simp
      · by_cases hmid : j = k
        · subst j
          have h2 : ¬ k + 1 ≤ k := by omega
          have h0 : k + 1 ≤ k + 2 := by omega
          have h1 : k + 1 ≤ k + 1 := le_rfl
          have h3 : k ≤ k + 1 := by omega
          simp only [genLaguerreCoeff, h0, h1, h2, h3, ↓reduceIte, Nat.sub_self, descPoch_zero,
            Nat.factorial_zero, one_mul, mul_zero, sub_zero]
          have hsub1 : k + 2 - (k + 1) = 1 := by omega
          have hsub2 : k + 1 - k = 1 := by omega
          rw [hsub1, hsub2]
          simp only [descPoch, Finset.prod_range_one, Nat.cast_zero, sub_zero, Nat.factorial_one,
            one_mul]
          have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [hf1, pow_succ]
          field_simp
          push_cast
          ring
        · have hle0 : j + 1 ≤ k := by omega
          have hle1 : j + 1 ≤ k + 1 := by omega
          have hle2 : j + 1 ≤ k + 2 := by omega
          have hle3 : j ≤ k + 1 := by omega
          simp only [genLaguerreCoeff, hle0, hle1, hle2, hle3, ↓reduceIte]
          set m : ℕ := k - (j + 1)
          have hm1 : k + 1 - (j + 1) = m + 1 := by omega
          have hm2 : k + 2 - (j + 1) = m + 2 := by omega
          have hm3 : k + 1 - j = m + 2 := by omega
          rw [hm1, hm2, hm3]
          have hdp1 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) =
              (α + ((k + 1 : ℕ) : ℝ)) * descPoch (α + (k : ℝ)) m := by
            have h := descPoch_succ_left (α + (k : ℝ)) m
            have heq : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            rwa [heq] at h
          have hdp2 : descPoch (α + ((k + 2 : ℕ) : ℝ)) (m + 2) =
              (α + ((k + 2 : ℕ) : ℝ)) * descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) := by
            have h := descPoch_succ_left (α + ((k + 1 : ℕ) : ℝ)) (m + 1)
            have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
            rwa [heq] at h
          have hdp3 : descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 2) =
              descPoch (α + ((k + 1 : ℕ) : ℝ)) (m + 1) * (α + ((j + 1 : ℕ) : ℝ)) := by
            rw [descPoch_succ]
            have hmval : ((m + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) := by
              rw [← hm1, Nat.cast_sub hle1]
            rw [hmval]
            ring
          have hfm2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfj1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hfm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hfj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hm_eq : (m : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
            have : m + j + 1 = k := by omega
            have hcast : ((m + j + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
            push_cast at hcast
            linarith
          rw [hdp2, hdp3, hdp1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            hfm2, hfm1, hfj1, pow_succ]
          field_simp
          push_cast
          rw [hm_eq]
          ring
    · have h0 : ¬ j + 1 ≤ k + 2 := hj
      have h1 : ¬ j + 1 ≤ k + 1 := by omega
      have h2 : ¬ j + 1 ≤ k := by omega
      have h3 : ¬ j ≤ k + 1 := by omega
      simp [genLaguerreCoeff, h0, h1, h2, h3]

private theorem fourier_phiC_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (phiC (n := n) 1 : EuclideanSpace ℝ (Fin n) → ℂ) y = phiC (n := n) 1 y := by
  have hpi : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hcoe : (phiC (n := n) 1 : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x => Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    rw [phiC_apply]
    simp only [Polynomial.eval_one, one_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  conv_lhs => rw [hcoe]
  rw [fourier_gaussian_innerProductSpace hpi y, phiC_apply]
  simp only [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul,
    Polynomial.eval_one, Complex.ofReal_exp]
  congr 1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]
  push_cast
  ring

private theorem schwartzLaplacian_genLaguerre {n : ℕ} (k : ℕ) :
    schwartzLaplacian (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k)) =
      phiC (n := n) ((Polynomial.C (2 * Real.pi) * Polynomial.X -
        Polynomial.C (2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)))) *
          genLaguerre ((n : ℝ) / 2 - 1) k) := by
  set p := genLaguerre ((n : ℝ) / 2 - 1) k
  have hode := genLaguerre_ode ((n : ℝ) / 2 - 1) k
  ext x
  rw [schwartzLaplacian_phiC, phiC_apply]
  congr 1
  set t : ℝ := 2 * Real.pi * ‖x‖ ^ 2
  have hode_eval := congrArg (fun q : ℝ[X] => q.eval t) hode
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at hode_eval
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have h2ode : 2 * t * p.derivative.derivative.eval t +
      ((n : ℝ) - 2 * t) * p.derivative.eval t = -2 * (k : ℝ) * p.eval t := by
    linarith
  rw [h2ode]
  ring

private theorem fourier_X_mul_genLaguerre {n : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) k) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((4 * (k : ℝ) + (n : ℝ) - 2 * Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ)) *
        𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) :
          EuclideanSpace ℝ (Fin n) → ℂ) y := by
  set p := genLaguerre ((n : ℝ) / 2 - 1) k
  have hlap := schwartzLaplacian_genLaguerre (n := n) k
  have hlin : schwartzLaplacian (phiC (n := n) p) =
      ((2 * Real.pi : ℝ) : ℂ) • phiC (n := n) (Polynomial.X * p) -
        ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) • phiC (n := n) p := by
    rw [hlap]
    ext x
    simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  have hf := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) =>
    𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) y) hlin
  rw [fourier_schwartzLaplacian] at hf
  have hsub : 𝓕 (((((2 * Real.pi : ℝ) : ℂ) • phiC (n := n) (Polynomial.X * p) -
        ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) • phiC (n := n) p :
          𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ)) y =
      ((2 * Real.pi : ℝ) : ℂ) *
        𝓕 (phiC (n := n) (Polynomial.X * p) : EuclideanSpace ℝ (Fin n) → ℂ) y -
      ((2 * Real.pi * (4 * (k : ℝ) + (n : ℝ)) : ℝ) : ℂ) *
        𝓕 (phiC (n := n) p : EuclideanSpace ℝ (Fin n) → ℂ) y := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
      map_smul, map_smul]
    simp [SchwartzMap.fourier_coe]
  rw [hsub] at hf
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ h2pi_ne
  push_cast at hf ⊢
  linear_combination -hf

/-- **Cohn-Elkies Laguerre-Gaussian Fourier Eigenfunction Theorem** (proved without Bessel
functions, purely via the Laplacian-Fourier identity and Laguerre ODE / 3-term recurrence):
for every dimension `n : ℕ` and degree `k : ℕ`,
`𝓕 (x ↦ L_k^{(n/2 - 1)}(2π‖x‖²) exp(-π‖x‖²))(y) = (-1)^k L_k^{(n/2 - 1)}(2π‖y‖²) exp(-π‖y‖²)`. -/
theorem fourier_radialLaguerre {n : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (ofRealSchwartz (radialPolyGaussian (genLaguerre ((n : ℝ) / 2 - 1) k)
        (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) *
        ((radialPolyGaussian (genLaguerre ((n : ℝ) / 2 - 1) k)
          (2 * Real.pi) Real.pi_pos y : ℝ) : ℂ) := by
  change 𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) : EuclideanSpace ℝ (Fin n) → ℂ) y =
    (((-1 : ℝ) ^ k : ℝ) : ℂ) * phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) y
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [genLaguerre_zero, pow_zero, Complex.ofReal_one, one_mul]
      exact fourier_phiC_one y
    | 1 =>
      have h1 : genLaguerre ((n : ℝ) / 2 - 1) 1 =
          Polynomial.C ((n : ℝ) / 2) - Polynomial.X := by
        rw [genLaguerre_one]
        congr 1; ring
      have hphi1 : phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) 1) =
          (((n : ℝ) / 2 : ℝ) : ℂ) • phiC (n := n) 1 -
            phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) 0) := by
        rw [h1, genLaguerre_zero, mul_one]
        ext x
        simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        push_cast; ring
      rw [hphi1, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
        map_smul]
      simp only [sub_apply, smul_apply, smul_eq_mul,
        SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      rw [fourier_phiC_one y, fourier_X_mul_genLaguerre 0 y, genLaguerre_zero,
        fourier_phiC_one y]
      simp only [phiC_apply, Polynomial.eval_X, Polynomial.eval_one,
        mul_one, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add]
      push_cast; ring
    | k + 2 =>
      have hih0 := ih k (by omega)
      have hih1 := ih (k + 1) (by omega)
      have hrec := genLaguerre_succ_succ ((n : ℝ) / 2 - 1) k
      have hphi_rec : (((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) =
          ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) := by
        ext x
        have hev := congrArg (fun q : ℝ[X] => q.eval (2 * Real.pi * ‖x‖ ^ 2)) hrec
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X] at hev
        simp only [phiC_apply, sub_apply, smul_apply, smul_eq_mul,
          Polynomial.eval_mul, Polynomial.eval_X]
        have hcast := congrArg (fun r : ℝ => (r : ℂ) * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)) hev
        push_cast at hcast ⊢
        linear_combination hcast
      have hf := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) =>
        𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) y) hphi_rec
      have hlhs : 𝓕 (((((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) y =
          (((k + 2 : ℕ) : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y := by
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul]
        simp [SchwartzMap.fourier_coe]
      let gRHS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k)
      have hrhs : 𝓕 (gRHS : EuclideanSpace ℝ (Fin n) → ℂ) y =
          ((2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y -
          𝓕 (phiC (n := n) (Polynomial.X * genLaguerre ((n : ℝ) / 2 - 1) (k + 1)) :
              EuclideanSpace ℝ (Fin n) → ℂ) y -
          ((((k + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) *
            𝓕 (phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) k) :
              EuclideanSpace ℝ (Fin n) → ℂ) y := by
        dsimp only [gRHS]
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
          map_sub, map_smul, map_smul]
        simp [SchwartzMap.fourier_coe]
      change 𝓕 (((((k + 2 : ℕ) : ℝ) : ℂ) •
            phiC (n := n) (genLaguerre ((n : ℝ) / 2 - 1) (k + 2)) :
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) y =
        𝓕 (gRHS : EuclideanSpace ℝ (Fin n) → ℂ) y at hf
      rw [hlhs, hrhs, fourier_X_mul_genLaguerre (k + 1) y, hih1, hih0] at hf
      have hk2_ne : (((k + 2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1)))
      apply mul_left_cancel₀ hk2_ne
      have hevy := congrArg (fun q : ℝ[X] => q.eval (2 * Real.pi * ‖y‖ ^ 2)) hrec
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X] at hevy
      have hcasty := congrArg (fun r : ℝ =>
        (((-1 : ℝ) ^ (k + 2) : ℝ) : ℂ) * (r : ℂ) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) hevy
      rw [hf]
      simp only [phiC_apply] at hcasty ⊢
      push_cast at hcasty ⊢
      rw [pow_succ (-1 : ℂ), pow_succ (-1 : ℂ)] at hcasty ⊢
      linear_combination -hcasty

/-- Linear combination of Laguerre polynomials `∑_{k=0}^M c_k L_k^{(α)}(X)`. -/
noncomputable def laguerreCombo (α : ℝ) (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (M + 1), Polynomial.C (c k) * genLaguerre α k

/-- Sign-twisted dual combination `∑_{k=0}^M (-1)^k c_k L_k^{(α)}(X)`. -/
noncomputable def laguerreDualCombo (α : ℝ) (M : ℕ) (c : Fin (M + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (M + 1), Polynomial.C ((-1 : ℝ) ^ (k : ℕ) * c k) * genLaguerre α k

/-- Fourier transform of a Laguerre-Gaussian linear combination flips the sign of odd terms. -/
theorem fourier_radialLaguerreCombo {n M : ℕ} (c : Fin (M + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo ((n : ℝ) / 2 - 1) M c)
        (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((radialPolyGaussian (laguerreDualCombo ((n : ℝ) / 2 - 1) M c)
        (2 * Real.pi) Real.pi_pos y : ℝ) : ℂ) := by
  have hlin : ofRealSchwartz (radialPolyGaussian (E := EuclideanSpace ℝ (Fin n))
        (laguerreCombo ((n : ℝ) / 2 - 1) M c) (2 * Real.pi) Real.pi_pos) =
      ∑ k : Fin (M + 1), (c k : ℂ) •
        ofRealSchwartz (radialPolyGaussian (E := EuclideanSpace ℝ (Fin n))
          (genLaguerre ((n : ℝ) / 2 - 1) k) (2 * Real.pi) Real.pi_pos) := by
    ext x
    simp only [laguerreCombo, radialPolyGaussian_apply, ofRealSchwartz_apply,
      sum_apply, smul_apply, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlin, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
  simp only [map_smul, sum_apply, smul_apply, smul_eq_mul,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  simp_rw [fourier_radialLaguerre]
  simp only [laguerreDualCombo, radialPolyGaussian_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring

end LaguerreFourier

/-! ## Section 6: Concrete Verified Cohn-Elkies Witnesses and `HermiteShortVector` Certificates -/

section ConcreteWitnesses

/-- Helper: construct a `CohnElkiesWitness n` from a Laguerre coefficient vector `c` once we
verify polynomial evaluations `P(t) ≤ 0` for `t ≥ t₀`, `P̂(t) ≥ 0` for `t ≥ 0`, and `P̂(0) > 0`. -/
noncomputable def mkLaguerreWitness {n M : ℕ} (c : Fin (M + 1) → ℝ) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hhat_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo ((n : ℝ) / 2 - 1) M c).eval t)
    (hhat_zero : 0 < (laguerreDualCombo ((n : ℝ) / 2 - 1) M c).eval 0)
    (hfn_nonpos : ∀ t : ℝ, t₀ ≤ t → (laguerreCombo ((n : ℝ) / 2 - 1) M c).eval t ≤ 0) :
    CohnElkiesWitness n where
  fn := radialPolyGaussian (laguerreCombo ((n : ℝ) / 2 - 1) M c) (2 * Real.pi) Real.pi_pos
  radius := Real.sqrt (t₀ / (2 * Real.pi))
  radius_pos := Real.sqrt_pos.mpr (div_pos ht₀ (by positivity))
  fourier_re_nonneg y := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    exact mul_nonneg (hhat_nonneg (2 * Real.pi * ‖y‖ ^ 2) (by positivity)) (Real.exp_pos _).le
  fourier_zero_re_pos := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simpa using hhat_zero
  fn_nonpos_of_norm_ge x hx := by
    rw [radialPolyGaussian_apply]
    have ht : t₀ ≤ 2 * Real.pi * ‖x‖ ^ 2 := by
      have hsq : t₀ / (2 * Real.pi) ≤ ‖x‖ ^ 2 := by
        have hle := Real.sqrt_le_iff.mp hx
        have h2 : Real.sqrt (t₀ / (2 * Real.pi)) ^ 2 ≤ ‖x‖ ^ 2 := by
          nlinarith [Real.sqrt_nonneg (t₀ / (2 * Real.pi)), norm_nonneg x]
        rwa [Real.sq_sqrt (div_pos ht₀ (by positivity)).le] at h2
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      rwa [mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)] at this
    exact mul_nonpos_of_nonpos_of_nonneg (hfn_nonpos _ ht) (Real.exp_pos _).le

/-- Universal degree-1 Laguerre-Gaussian witness in every dimension `n ≥ 1`:
`P(t) = (n + 2) - t`, `P̂(t) = 2 + t`, radius `√((n + 2) / (2π))`, ratio `(n + 2) / 2`. -/
noncomputable def cohnElkiesWitness_deg1 (n : ℕ) : CohnElkiesWitness n :=
  let c : Fin 2 → ℝ := ![(n : ℝ) / 2 + 2, 1]
  mkLaguerreWitness c ((n : ℝ) + 2) (by positivity)
    (fun t ht => by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)
    (by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)
    (fun t ht => by
      rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, genLaguerre_zero, genLaguerre_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)

theorem hermiteFactor_deg1 (n : ℕ) :
    (cohnElkiesWitness_deg1 n).hermiteFactor =
      Real.sqrt (((n : ℝ) + 2) / (2 * Real.pi)) * (((n : ℝ) + 2) / 2) ^ ((n : ℝ)⁻¹) := by
  unfold CohnElkiesWitness.hermiteFactor cohnElkiesWitness_deg1 mkLaguerreWitness
  dsimp only
  rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
    radialPolyGaussian_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  rw [laguerreCombo, laguerreDualCombo, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, genLaguerre_zero, genLaguerre_one,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  ring

/-! ### Dimension 4 Explicit Integer Cubic Witness (Beats Blichfeldt and Minkowski) -/

private theorem eval_genLaguerre_dim4_0 (t : ℝ) :
    (genLaguerre (1 : ℝ) 0).eval t = 1 := by
  rw [genLaguerre_zero]; simp

private theorem eval_genLaguerre_dim4_1 (t : ℝ) :
    (genLaguerre (1 : ℝ) 1).eval t = 2 - t := by
  rw [genLaguerre_one]; simp; ring

private theorem eval_genLaguerre_dim4_2 (t : ℝ) :
    (genLaguerre (1 : ℝ) 2).eval t = 3 - 3 * t + t ^ 2 / 2 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (1 : ℝ) 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim4_3 (t : ℝ) :
    (genLaguerre (1 : ℝ) 3).eval t = 4 - 6 * t + 2 * t ^ 2 - t ^ 3 / 6 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (1 : ℝ) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2] at h
  norm_num at h
  linarith

private def dim4Coeffs : Fin 4 → ℝ := ![236, -12, -12, 6]

private theorem eval_dim4_primal (t : ℝ) :
    (laguerreCombo (1 : ℝ) 3 dim4Coeffs).eval t =
      200 + 12 * t + 6 * t ^ 2 - t ^ 3 := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_four]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim4Coeffs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change 236 * (genLaguerre (1 : ℝ) 0).eval t +
      -12 * (genLaguerre (1 : ℝ) 1).eval t +
      -12 * (genLaguerre (1 : ℝ) 2).eval t +
      6 * (genLaguerre (1 : ℝ) 3).eval t = _
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2,
    eval_genLaguerre_dim4_3]
  ring

private theorem eval_dim4_dual (t : ℝ) :
    (laguerreDualCombo (1 : ℝ) 3 dim4Coeffs).eval t =
      (t - 10) ^ 2 * (t + 2) := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_four]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim4Coeffs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change (-1) ^ 0 * 236 * (genLaguerre (1 : ℝ) 0).eval t +
      (-1) ^ 1 * -12 * (genLaguerre (1 : ℝ) 1).eval t +
      (-1) ^ 2 * -12 * (genLaguerre (1 : ℝ) 2).eval t +
      (-1) ^ 3 * 6 * (genLaguerre (1 : ℝ) 3).eval t = _
  rw [eval_genLaguerre_dim4_0, eval_genLaguerre_dim4_1, eval_genLaguerre_dim4_2,
    eval_genLaguerre_dim4_3]
  ring

/-- Concrete normalized Cohn-Elkies witness in dimension 4:
`P(t) = 200 + 12t + 6t^2 - t^3`, `P̂(t) = (t - 10)^2 (t + 2)`, `P(0) = P̂(0) = 200`,
radius `r = √(19 / (4π)) ≈ 1.2296 < 123/100` (strictly beating Blichfeldt `1.2488`). -/
noncomputable def cohnElkiesWitness_dim4 : CohnElkiesWitness 4 :=
  have hα : ((4 : ℕ) : ℝ) / 2 - 1 = 1 := by norm_num
  mkLaguerreWitness dim4Coeffs (19 / 2) (by norm_num)
    (fun t ht => by
      rw [hα, eval_dim4_dual]
      exact mul_nonneg (sq_nonneg _) (by linarith))
    (by
      rw [hα, eval_dim4_dual]; norm_num)
    (fun t ht => by
      rw [hα, eval_dim4_primal]
      set s : ℝ := t - 19 / 2
      have hs : 0 ≤ s := sub_nonneg.mpr ht
      have ht_eq : t = 19 / 2 + s := by ring
      rw [ht_eq]
      have hid : 200 + 12 * (19 / 2 + s) + 6 * (19 / 2 + s) ^ 2 - (19 / 2 + s) ^ 3 =
          -(15 / 8 + 579 / 4 * s + 45 / 2 * s ^ 2 + s ^ 3) := by ring
      rw [hid]
      nlinarith [sq_nonneg s, pow_nonneg hs 3])

theorem hermiteFactor_dim4_le :
    cohnElkiesWitness_dim4.hermiteFactor ≤ (123 : ℝ) / 100 := by
  have hα : ((4 : ℕ) : ℝ) / 2 - 1 = 1 := by norm_num
  have hnorm : cohnElkiesWitness_dim4.fn 0 ≤
      (𝓕 (ofRealSchwartz cohnElkiesWitness_dim4.fn :
        EuclideanSpace ℝ (Fin 4) → ℂ) 0).re := by
    unfold cohnElkiesWitness_dim4 mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
      radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα, eval_dim4_primal, eval_dim4_dual]
    norm_num
  refine (cohnElkiesWitness_dim4.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt ((19 / 2 : ℝ) / (2 * Real.pi)) ≤ (123 : ℝ) / 100
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Dimension 4 Certified Cohn-Elkies Bound (`123/100 = 1.23`, beats Blichfeldt `1.2488`)**:
every shortest nonzero vector of a full-rank 4D integer basis satisfies `HermiteShortVector 123 100`. -/
theorem hermiteShortVector_dim4_cohnElkies {B : Basis 4} (hB : B.det ≠ 0) {v : Vector 4}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 4, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 123 100 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim4 hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim4_le)

theorem exists_hermiteShortVector_dim4_cohnElkies {B : Basis 4} (hB : B.det ≠ 0) :
    ∃ v : Vector 4, HermiteShortVector 123 100 B v :=
  exists_hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim4
    (by simpa using hermiteFactor_dim4_le)

/-! ### Dimension 8 Explicit Integer Quintic Witness (Beats Blichfeldt and Minkowski) -/

private theorem eval_genLaguerre_dim8_0 (t : ℝ) :
    (genLaguerre (3 : ℝ) 0).eval t = 1 := by
  rw [genLaguerre_zero]; simp

private theorem eval_genLaguerre_dim8_1 (t : ℝ) :
    (genLaguerre (3 : ℝ) 1).eval t = 4 - t := by
  rw [genLaguerre_one]; simp; ring

private theorem eval_genLaguerre_dim8_2 (t : ℝ) :
    (genLaguerre (3 : ℝ) 2).eval t = 10 - 5 * t + t ^ 2 / 2 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_3 (t : ℝ) :
    (genLaguerre (3 : ℝ) 3).eval t = 20 - 15 * t + 3 * t ^ 2 - t ^ 3 / 6 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_4 (t : ℝ) :
    (genLaguerre (3 : ℝ) 4).eval t =
      35 - 35 * t + 21 / 2 * t ^ 2 - 7 / 6 * t ^ 3 + t ^ 4 / 24 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 2)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_2, eval_genLaguerre_dim8_3] at h
  norm_num at h
  linarith

private theorem eval_genLaguerre_dim8_5 (t : ℝ) :
    (genLaguerre (3 : ℝ) 5).eval t =
      56 - 70 * t + 28 * t ^ 2 - 14 / 3 * t ^ 3 + 1 / 3 * t ^ 4 - t ^ 5 / 120 := by
  have h := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (3 : ℝ) 3)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4] at h
  norm_num at h
  linarith

private def dim8Coeffs : Fin 6 → ℝ := ![69680, -14720, 1264, 960, -528, 120]

private theorem eval_dim8_primal (t : ℝ) :
    (laguerreCombo (3 : ℝ) 5 dim8Coeffs).eval t =
      30880 + 4080 * t + 1328 * t ^ 2 - 104 * t ^ 3 + 18 * t ^ 4 - t ^ 5 := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, Fin.sum_univ_six]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim8Coeffs]
  change 69680 * (genLaguerre (3 : ℝ) 0).eval t +
      -14720 * (genLaguerre (3 : ℝ) 1).eval t +
      1264 * (genLaguerre (3 : ℝ) 2).eval t +
      960 * (genLaguerre (3 : ℝ) 3).eval t +
      -528 * (genLaguerre (3 : ℝ) 4).eval t +
      120 * (genLaguerre (3 : ℝ) 5).eval t = _
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2,
    eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4, eval_genLaguerre_dim8_5]
  ring

private theorem eval_dim8_dual (t : ℝ) :
    (laguerreDualCombo (3 : ℝ) 5 dim8Coeffs).eval t =
      (t - 10) ^ 2 * (t - 22) ^ 2 * (t + 2) := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, Fin.sum_univ_six]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, dim8Coeffs]
  change (-1) ^ 0 * 69680 * (genLaguerre (3 : ℝ) 0).eval t +
      (-1) ^ 1 * -14720 * (genLaguerre (3 : ℝ) 1).eval t +
      (-1) ^ 2 * 1264 * (genLaguerre (3 : ℝ) 2).eval t +
      (-1) ^ 3 * 960 * (genLaguerre (3 : ℝ) 3).eval t +
      (-1) ^ 4 * -528 * (genLaguerre (3 : ℝ) 4).eval t +
      (-1) ^ 5 * 120 * (genLaguerre (3 : ℝ) 5).eval t = _
  rw [eval_genLaguerre_dim8_0, eval_genLaguerre_dim8_1, eval_genLaguerre_dim8_2,
    eval_genLaguerre_dim8_3, eval_genLaguerre_dim8_4, eval_genLaguerre_dim8_5]
  ring

/-- Concrete Cohn-Elkies quintic witness in dimension 8:
`P̂(t) = (t - 10)^2 (t - 22)^2 (t + 2)`, `t₀ = 35/2`, effective Hermite factor
`√(35 / (4π)) * (193 / 605)^(1/8) ≈ 1.4468 < 29/20 = 1.45` (strictly beating Blichfeldt `1.4516`). -/
noncomputable def cohnElkiesWitness_dim8 : CohnElkiesWitness 8 :=
  have hα : ((8 : ℕ) : ℝ) / 2 - 1 = 3 := by norm_num
  mkLaguerreWitness dim8Coeffs (35 / 2) (by norm_num)
    (fun t ht => by
      rw [hα, eval_dim8_dual]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))
    (by
      rw [hα, eval_dim8_dual]; norm_num)
    (fun t ht => by
      rw [hα, eval_dim8_primal]
      set s : ℝ := t - 35 / 2
      have hs : 0 ≤ s := sub_nonneg.mpr ht
      have ht_eq : t = 35 / 2 + s := by ring
      rw [ht_eq]
      have hid : 30880 + 4080 * (35 / 2 + s) + 1328 * (35 / 2 + s) ^ 2 -
          104 * (35 / 2 + s) ^ 3 + 18 * (35 / 2 + s) ^ 4 - (35 / 2 + s) ^ 5 =
          -(48015 / 32 + 2048965 / 16 * s + 98603 / 4 * s ^ 2 +
            3813 / 2 * s ^ 3 + 139 / 2 * s ^ 4 + s ^ 5) := by ring
      rw [hid]
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      have h3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
      have h4 : 0 ≤ s ^ 4 := pow_nonneg hs 4
      have h5 : 0 ≤ s ^ 5 := pow_nonneg hs 5
      linarith)

theorem hermiteFactor_dim8_le :
    cohnElkiesWitness_dim8.hermiteFactor ≤ (29 : ℝ) / 20 := by
  have hα : ((8 : ℕ) : ℝ) / 2 - 1 = 3 := by norm_num
  have hfac_eq : cohnElkiesWitness_dim8.hermiteFactor =
      Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) * ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹) := by
    unfold CohnElkiesWitness.hermiteFactor cohnElkiesWitness_dim8 mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
      radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα, eval_dim8_primal, eval_dim8_dual]
    norm_num
  rw [hfac_eq]
  have hpow8 : (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) *
      ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 ≤ ((29 : ℝ) / 20) ^ 8 := by
    have hsqrt8 : (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 8 =
        ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 := by
      have hnn : 0 ≤ (35 / 2 : ℝ) / (2 * Real.pi) := by positivity
      calc (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 8
          = ((Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi))) ^ 2) ^ 4 := by ring
        _ = ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 := by rw [Real.sq_sqrt hnn]
    have hrat8 : (((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 = (193 : ℝ) / 605 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, hsqrt8, hrat8]
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hfrac : (35 / 2 : ℝ) / (2 * Real.pi) ≤ (35 / 2 : ℝ) / (2 * 3.1415) := by
      gcongr
    calc ((35 / 2 : ℝ) / (2 * Real.pi)) ^ 4 * (193 / 605)
        ≤ ((35 / 2 : ℝ) / (2 * 3.1415)) ^ 4 * (193 / 605) := by gcongr
      _ ≤ ((29 : ℝ) / 20) ^ 8 := by norm_num
  by_contra hlt
  push Not at hlt
  have hpow_gt : ((29 : ℝ) / 20) ^ 8 <
      (Real.sqrt ((35 / 2 : ℝ) / (2 * Real.pi)) * ((193 : ℝ) / 605) ^ ((8 : ℝ)⁻¹)) ^ 8 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

/-- **Dimension 8 Certified Cohn-Elkies Bound (`29/20 = 1.45`, beats Blichfeldt `1.4516`)**:
every shortest nonzero vector of a full-rank 8D integer basis satisfies `HermiteShortVector 29 20`. -/
theorem hermiteShortVector_dim8_cohnElkies {B : Basis 8} (hB : B.det ≠ 0) {v : Vector 8}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 8, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 29 20 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8 hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim8_le)

theorem exists_hermiteShortVector_dim8_cohnElkies {B : Basis 8} (hB : B.det ≠ 0) :
    ∃ v : Vector 8, HermiteShortVector 29 20 B v :=
  exists_hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8
    (by simpa using hermiteFactor_dim8_le)

end ConcreteWitnesses

end HermiteSVP.AnthropicLattice.CohnElkies

end _mod_Submission_AnthropicLattice_CohnElkies

section _mod_Submission_AnthropicLattice_CohnElkiesCerts
/-
Copyright (c) 2026 Anthropic, PBC / Google DeepMind (adapted for `HermiteSVP`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Fast kernel-verified pure-integer (`List ℤ`) Cohn-Elkies radial Laguerre certificates
for dimensions:
  - 8  (deg-19, `≤ 1.414475`, near-E8)
  - 16 (deg-23, `≤ 1.740116`, above `Blichfeldt(15)`)
  - 23 (deg-15, `≤ 1.983406`, half-integer `α = 21/2`)
  - 24 (deg-27, `≤ 2.001801`, near-Leech)
  - 31 (deg-15, `≤ 2.225283`, half-integer `α = 29/2`)
  - 32 (deg-27, `≤ 2.229117`)
Uses pure integer polynomial arithmetic reduced in the kernel via `decide` (zero `native_decide`,
zero custom axioms, zero `ring` blowup).
-/

namespace HermiteSVP.AnthropicLattice.CohnElkies

open scoped FourierTransform Polynomial
open MeasureTheory Real

/-! ## Pure-Integer (`List ℤ`) Polynomial Evaluator and Laguerre Engine -/

/-- Evaluate an integer polynomial `a_0 + a_1 t + ... + a_k t^k` at `t : ℝ`. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, t => (a : ℝ) + t * evalZ as t

private theorem evalZ_nil (t : ℝ) : evalZ [] t = 0 := rfl

private theorem evalZ_cons (a : ℤ) (as : List ℤ) (t : ℝ) :
    evalZ (a :: as) t = (a : ℝ) + t * evalZ as t := rfl

private theorem evalZ_zero (p : List ℤ) : evalZ p 0 = (p.headD 0 : ℝ) := by
  cases p with
  | nil => simp [evalZ]
  | cons a as => simp [evalZ]

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : ℤ) : List ℤ → List ℤ :=
  List.map (fun a => c * a)

def polyNeg : List ℤ → List ℤ :=
  List.map (fun a => -a)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyMulXPow : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => 0 :: polyMulXPow k p

def polyTrimRev : List ℤ → List ℤ
  | [] => []
  | 0 :: xs => polyTrimRev xs
  | xs => xs

def polyTrim (p : List ℤ) : List ℤ :=
  (polyTrimRev p.reverse).reverse

private theorem evalZ_polyAdd (p q : List ℤ) (t : ℝ) :
    evalZ (polyAdd p q) t = evalZ p t + evalZ q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalZ]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalZ]
    | cons b qs =>
      simp only [polyAdd, evalZ, ih, Int.cast_add]
      ring

private theorem evalZ_polyScale (c : ℤ) (p : List ℤ) (t : ℝ) :
    evalZ (polyScale c p) t = (c : ℝ) * evalZ p t := by
  induction p with
  | nil => simp [polyScale, evalZ]
  | cons a ps ih =>
    simp only [polyScale, List.map_cons, evalZ, Int.cast_mul]
    rw [show evalZ (List.map (fun a => c * a) ps) t = evalZ (polyScale c ps) t from rfl, ih]
    ring

private theorem evalZ_polyNeg (p : List ℤ) (t : ℝ) :
    evalZ (polyNeg p) t = -evalZ p t := by
  induction p with
  | nil => simp [polyNeg, evalZ]
  | cons a ps ih =>
    simp only [polyNeg, List.map_cons, evalZ, Int.cast_neg]
    rw [show evalZ (List.map (fun a => -a) ps) t = evalZ (polyNeg ps) t from rfl, ih]
    ring

private theorem evalZ_polyMul (p q : List ℤ) (t : ℝ) :
    evalZ (polyMul p q) t = evalZ p t * evalZ q t := by
  induction p with
  | nil => simp [polyMul, evalZ]
  | cons a ps ih =>
    simp only [polyMul, evalZ_polyAdd, evalZ_polyScale, evalZ_cons, Int.cast_zero, zero_add, ih]
    ring

private theorem evalZ_polyMulXPow (k : ℕ) (p : List ℤ) (t : ℝ) :
    evalZ (polyMulXPow k p) t = t ^ k * evalZ p t := by
  induction k with
  | zero => simp [polyMulXPow]
  | succ m ih =>
    simp only [polyMulXPow, evalZ_cons, Int.cast_zero, zero_add, ih, pow_succ']
    ring

private theorem evalZ_append_zero (p : List ℤ) (t : ℝ) :
    evalZ (p ++ [0]) t = evalZ p t := by
  induction p with
  | nil => simp [evalZ]
  | cons a ps ih => simp [evalZ, ih]

private theorem evalZ_polyTrim (p : List ℤ) (t : ℝ) :
    evalZ (polyTrim p) t = evalZ p t := by
  unfold polyTrim
  suffices ∀ r : List ℤ, evalZ (polyTrimRev r).reverse t = evalZ r.reverse t by
    simpa [List.reverse_reverse] using this p.reverse
  intro r
  induction r with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | ofNat n =>
      cases n with
      | zero =>
        have hzero : Int.ofNat 0 = 0 := rfl
        rw [hzero, polyTrimRev, List.reverse_cons, evalZ_append_zero, ih]
      | succ m => rfl
    | negSucc m => rfl

/-- Exact integer polynomial `lagZ α k` representing `k! * L_k^(α)(t)` for integer `α`. -/
def lagZAux (α : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1 + α, -1])
  | k + 1 =>
    let (p0, p1) := lagZAux α k
    let c1 : ℤ := 2 * (k : ℤ) + 3 + α
    let c0 : ℤ := ((k : ℤ) + 1) * ((k : ℤ) + 1 + α)
    let p2 := polyAdd (polyMul [c1, -1] p1) (polyScale (-c0) p0)
    (p1, p2)

def lagZ (α : ℤ) (k : ℕ) : List ℤ :=
  (lagZAux α k).1

private theorem evalZ_lagZAux (α : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagZAux α k).1 t = (k.factorial : ℝ) * (genLaguerre (α : ℝ) k).eval t ∧
    evalZ (lagZAux α k).2 t = ((k + 1).factorial : ℝ) * (genLaguerre (α : ℝ) (k + 1)).eval t := by
  induction k with
  | zero =>
    constructor
    · simp [lagZAux, evalZ, genLaguerre_zero]
    · simp [lagZAux, evalZ, genLaguerre_one]; ring
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    simp only [lagZAux, evalZ_polyAdd, evalZ_polyMul, evalZ_polyScale, evalZ_cons, evalZ_nil,
      mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    rw [ih0, ih1]
    have hrec := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (α : ℝ) m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at hrec
    have hrec' : ((m : ℝ) + 2) * (genLaguerre (α : ℝ) (m + 2)).eval t =
        (2 * (m : ℝ) + 3 + (α : ℝ) - t) * (genLaguerre (α : ℝ) (m + 1)).eval t -
          ((m : ℝ) + 1 + (α : ℝ)) * (genLaguerre (α : ℝ) m).eval t := by
      push_cast at hrec
      linarith
    have hfac1 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + 2).factorial : ℕ) : ℝ) = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac2]
    calc ((2 * (m : ℝ) + 3 + (α : ℝ)) + t * -1) *
            ((((m + 1).factorial : ℕ) : ℝ) * (genLaguerre (α : ℝ) (m + 1)).eval t) +
          -(((m : ℝ) + 1) * ((m : ℝ) + 1 + (α : ℝ))) *
            ((m.factorial : ℝ) * (genLaguerre (α : ℝ) m).eval t)
        = (((m + 1).factorial : ℕ) : ℝ) *
            ((2 * (m : ℝ) + 3 + (α : ℝ) - t) * (genLaguerre (α : ℝ) (m + 1)).eval t -
              ((m : ℝ) + 1 + (α : ℝ)) * (genLaguerre (α : ℝ) m).eval t) := by
            rw [hfac1]; ring
      _ = (((m + 1).factorial : ℕ) : ℝ) *
            (((m : ℝ) + 2) * (genLaguerre (α : ℝ) (m + 2)).eval t) := by
            rw [← hrec']
      _ = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) *
            (genLaguerre (α : ℝ) (m + 2)).eval t := by ring

private theorem evalZ_lagZ (α : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagZ α k) t = (k.factorial : ℝ) * (genLaguerre (α : ℝ) k).eval t :=
  (evalZ_lagZAux α k t).1

/-- Exact integer polynomial `lagHalfZ a k` representing `2^k * k! * L_k^(a/2)(t)`
for odd-dimension half-integer Laguerre parameter `α = a / 2`. -/
def lagHalfZAux (a : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [2 + a, -2])
  | k + 1 =>
    let (p0, p1) := lagHalfZAux a k
    let c1 : ℤ := 4 * (k : ℤ) + 6 + a
    let c0 : ℤ := 2 * ((k : ℤ) + 1) * (2 * (k : ℤ) + 2 + a)
    let p2 := polyAdd (polyMul [c1, -2] p1) (polyScale (-c0) p0)
    (p1, p2)

def lagHalfZ (a : ℤ) (k : ℕ) : List ℤ :=
  (lagHalfZAux a k).1

private theorem evalZ_lagHalfZAux (a : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagHalfZAux a k).1 t =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) k).eval t ∧
    evalZ (lagHalfZAux a k).2 t =
      (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) (k + 1)).eval t := by
  induction k with
  | zero =>
    constructor
    · simp [lagHalfZAux, evalZ, genLaguerre_zero]
    · simp [lagHalfZAux, evalZ, genLaguerre_one]; ring
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    simp only [lagHalfZAux, evalZ_polyAdd, evalZ_polyMul, evalZ_polyScale, evalZ_cons, evalZ_nil,
      mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    rw [ih0, ih1]
    have hrec := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ ((a : ℝ) / 2) m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at hrec
    have hrec' : ((m : ℝ) + 2) * (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t =
        (2 * (m : ℝ) + 3 + (a : ℝ) / 2 - t) * (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t -
          ((m : ℝ) + 1 + (a : ℝ) / 2) * (genLaguerre ((a : ℝ) / 2) m).eval t := by
      push_cast at hrec
      linarith
    have hfac1 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + 2).factorial : ℕ) : ℝ) = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
    have hpow2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
    rw [hfac2, hpow2]
    calc ((4 * (m : ℝ) + 6 + (a : ℝ)) + t * -2) *
            ((2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
              (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t) +
          -(2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 2 + (a : ℝ))) *
            ((2 : ℝ) ^ m * (m.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) m).eval t)
        = 2 * (2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
            ((2 * (m : ℝ) + 3 + (a : ℝ) / 2 - t) * (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t -
              ((m : ℝ) + 1 + (a : ℝ) / 2) * (genLaguerre ((a : ℝ) / 2) m).eval t) := by
            rw [hfac1, hpow1]; ring
      _ = 2 * (2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
            (((m : ℝ) + 2) * (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t) := by
            rw [← hrec']
      _ = 2 * (2 : ℝ) ^ (m + 1) * (((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ)) *
            (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t := by ring

private theorem evalZ_lagHalfZ (a : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagHalfZ a k) t =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) k).eval t :=
  (evalZ_lagHalfZAux a k t).1

def primalComboAux (α : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    polyAdd (primalComboAux α cs k) (polyScale (cs.getD k 0) (lagZ α k))

def dualComboAux (α : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    polyAdd (dualComboAux α cs k) (polyScale (sgn * cs.getD k 0) (lagZ α k))

def primalComboZ (α : ℤ) (cs : List ℤ) : List ℤ :=
  primalComboAux α cs cs.length

def dualComboZ (α : ℤ) (cs : List ℤ) : List ℤ :=
  dualComboAux α cs cs.length

def primalHalfComboAux (a : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    polyAdd (primalHalfComboAux a cs k) (polyScale (cs.getD k 0) (lagHalfZ a k))

def dualHalfComboAux (a : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    polyAdd (dualHalfComboAux a cs k) (polyScale (sgn * cs.getD k 0) (lagHalfZ a k))

def primalHalfComboZ (a : ℤ) (cs : List ℤ) : List ℤ :=
  primalHalfComboAux a cs cs.length

def dualHalfComboZ (a : ℤ) (cs : List ℤ) : List ℤ :=
  dualHalfComboAux a cs cs.length

private theorem evalZ_primalComboAux (α : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (primalComboAux α cs m) t =
      ∑ k ∈ Finset.range m, ((cs.getD k 0 : ℝ) * (k.factorial : ℝ)) * (genLaguerre (α : ℝ) k).eval t := by
  induction m with
  | zero => simp [primalComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, primalComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagZ]
    ring

private theorem evalZ_dualComboAux (α : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (dualComboAux α cs m) t =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * ((cs.getD k 0 : ℝ) * (k.factorial : ℝ)) * (genLaguerre (α : ℝ) k).eval t := by
  induction m with
  | zero => simp [dualComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, dualComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagZ]
    have hsgn : (if k % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · simp [pow_add, pow_mul]
    push_cast
    rw [hsgn]
    ring

private theorem evalZ_primalHalfComboAux (a : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (primalHalfComboAux a cs m) t =
      ∑ k ∈ Finset.range m,
        ((cs.getD k 0 : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          (genLaguerre ((a : ℝ) / 2) k).eval t := by
  induction m with
  | zero => simp [primalHalfComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, primalHalfComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagHalfZ]
    ring

private theorem evalZ_dualHalfComboAux (a : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (dualHalfComboAux a cs m) t =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * ((cs.getD k 0 : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          (genLaguerre ((a : ℝ) / 2) k).eval t := by
  induction m with
  | zero => simp [dualHalfComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, dualHalfComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagHalfZ]
    have hsgn : (if k % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · simp [pow_add, pow_mul]
    push_cast
    rw [hsgn]
    ring

/-- Shift `P(u_num / u_den + s)` scaled by `u_den ^ (P.length - 1)` into pure `List ℤ` in `s`. -/
def polyShiftRatAux (u_num u_den : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: as =>
    let recPoly := polyShiftRatAux u_num u_den as
    let degRest := as.length - 1
    let powDen : ℤ := u_den ^ (degRest + 1)
    polyAdd [a * powDen] (polyMul [u_num, u_den] recPoly)

def polyShiftRat (u_num u_den : ℤ) (p : List ℤ) : List ℤ :=
  polyShiftRatAux u_num u_den p

private theorem evalZ_polyShiftRatAux (u_num u_den : ℤ) (hden : (u_den : ℝ) ≠ 0)
    (p : List ℤ) (hp : p ≠ []) (s : ℝ) :
    evalZ (polyShiftRatAux u_num u_den p) s =
      (u_den : ℝ) ^ (p.length - 1) * evalZ p ((u_num : ℝ) / (u_den : ℝ) + s) := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a as ih =>
    cases as with
    | nil => simp [polyShiftRatAux, evalZ]
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hrec := ih hne
      simp only [polyShiftRatAux, evalZ_polyAdd, evalZ_polyMul, evalZ_cons, evalZ_nil,
        mul_zero, add_zero, hrec, List.length_cons, Nat.add_sub_cancel]
      push_cast
      have hlin : (u_num : ℝ) + s * (u_den : ℝ) = (u_den : ℝ) * ((u_num : ℝ) / (u_den : ℝ) + s) := by
        field_simp
      rw [hlin, pow_succ']
      ring

/-- Build `∏ (d_i * t - n_i)^2` in `List ℤ`. -/
def sqRootsPoly : List (ℤ × ℤ) → List ℤ
  | [] => [1]
  | (d, n) :: rs => polyMul [n * n, -2 * d * n, d * d] (sqRootsPoly rs)

private theorem evalZ_sqRootsPoly_nonneg (rs : List (ℤ × ℤ)) (t : ℝ) :
    0 ≤ evalZ (sqRootsPoly rs) t := by
  induction rs with
  | nil => simp [sqRootsPoly, evalZ]
  | cons r rs ih =>
    rcases r with ⟨d, n⟩
    simp only [sqRootsPoly, evalZ_polyMul, evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hsq : (n * n : ℤ) + t * ((-2 * d * n : ℤ) + t * (d * d : ℤ)) =
        ((d : ℝ) * t - (n : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) ih

/-- Build `∏ (a_i * s + b_i)^2` in `List ℤ`. -/
def sqShiftPoly : List (ℤ × ℤ) → List ℤ
  | [] => [1]
  | (a, b) :: rs => polyMul [b * b, 2 * a * b, a * a] (sqShiftPoly rs)

private theorem evalZ_sqShiftPoly_nonneg (rs : List (ℤ × ℤ)) (s : ℝ) :
    0 ≤ evalZ (sqShiftPoly rs) s := by
  induction rs with
  | nil => simp [sqShiftPoly, evalZ]
  | cons r rs ih =>
    rcases r with ⟨a, b⟩
    simp only [sqShiftPoly, evalZ_polyMul, evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hsq : (b * b : ℤ) + s * ((2 * a * b : ℤ) + s * (a * a : ℤ)) =
        ((a : ℝ) * s + (b : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) ih

/-- Build `∑ w_i * t^{e_i} * (d_i * t - n_i)^2 + rem(t)` in `List ℤ`. -/
def sosPolyZ (sqs : List (ℕ × ℤ × ℤ × ℤ)) (rem : List ℤ) : List ℤ :=
  sqs.foldr (fun ⟨e, w, d, n⟩ acc =>
    polyAdd (polyScale w (polyMulXPow e [n * n, -2 * d * n, d * d])) acc) rem

private theorem evalZ_nonneg_of_all (p : List ℤ) (hall : p.all (fun x => decide (0 ≤ x)) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ evalZ p t := by
  induction p with
  | nil => simp [evalZ]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    rw [evalZ_cons]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hall.1
    exact add_nonneg ha (mul_nonneg ht (ih hall.2))

private theorem evalZ_sosPolyZ_nonneg (sqs : List (ℕ × ℤ × ℤ × ℤ)) (rem : List ℤ)
    (hsq : sqs.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem : rem.all (fun x => decide (0 ≤ x)) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ evalZ (sosPolyZ sqs rem) t := by
  induction sqs with
  | nil => exact evalZ_nonneg_of_all rem hrem ht
  | cons item rest ih =>
    rcases item with ⟨e, w, d, n⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsq
    simp only [sosPolyZ, List.foldr_cons, evalZ_polyAdd, evalZ_polyScale, evalZ_polyMulXPow,
      evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hsq.1
    have hq : (n * n : ℤ) + t * ((-2 * d * n : ℤ) + t * (d * d : ℤ)) =
        ((d : ℝ) * t - (n : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hq]
    exact add_nonneg (mul_nonneg hw (mul_nonneg (pow_nonneg ht e) (sq_nonneg _))) (ih hsq.2)

/-- Generic builder converting a verified pure-`List ℤ` certificate (even `n`, integer `α`)
into a `CohnElkiesWitness n`. -/
noncomputable def mkIntLaguerreWitness {n M : ℕ} {α : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (α : ℝ))
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualComboZ α cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0) (hP0 : (primalComboZ α cs).headD 0 = D0)
    (hQ0 : (dualComboZ α cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalComboZ α cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true) :
    CohnElkiesWitness n := by
  let cR : Fin (M + 1) → ℝ := fun k => (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ)
  have hprimal_eval : ∀ t : ℝ, (laguerreCombo (α : ℝ) M cR).eval t = evalZ (primalComboZ α cs) t := by
    intro t
    rw [laguerreCombo, Polynomial.eval_finsetSum, primalComboZ, hlen, evalZ_primalComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hdual_eval : ∀ t : ℝ, (laguerreDualCombo (α : ℝ) M cR).eval t = evalZ (dualComboZ α cs) t := by
    intro t
    rw [laguerreDualCombo, Polynomial.eval_finsetSum, dualComboZ, hlen, evalZ_dualComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hu0_pos : (0 : ℝ) < (u_num : ℝ) / (u_den : ℝ) := by
    exact div_pos (by exact_mod_cast hu_num) (by exact_mod_cast hu_den)
  have hSQ_pos : (0 : ℝ) < (S_Q : ℝ) := by exact_mod_cast hSQ
  have hLP_pos : (0 : ℝ) < (L_P : ℝ) := by exact_mod_cast hLP
  have huden_pos : (0 : ℝ) < (u_den : ℝ) := by exact_mod_cast hu_den
  refine mkLaguerreWitness cR ((u_num : ℝ) / (u_den : ℝ)) hu0_pos ?_ ?_ ?_
  · intro t ht
    rw [hα, hdual_eval]
    have hEq := congrArg (fun p => evalZ p t) hdual_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, evalZ_polyMul] at hEq
    have hrhs : 0 ≤ evalZ (sqRootsPoly qRoots) t * evalZ (sosPolyZ qSq qRem) t :=
      mul_nonneg (evalZ_sqRootsPoly_nonneg qRoots t) (evalZ_sosPolyZ_nonneg qSq qRem hsq_nn hrem_nn ht)
    rw [← hEq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hSQ_pos
  · rw [hα, hdual_eval, evalZ_zero, hQ0]
    exact_mod_cast hD0
  · intro t ht
    rw [hα, hprimal_eval]
    set s : ℝ := t - (u_num : ℝ) / (u_den : ℝ)
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    have ht_eq : t = (u_num : ℝ) / (u_den : ℝ) + s := by ring
    rw [ht_eq]
    have hPne : primalComboZ α cs ≠ [] := by
      intro hnil
      rw [hnil] at hP0
      simp only [List.headD_nil] at hP0
      omega
    have hEq := congrArg (fun p => evalZ p s) hprimal_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, polyShiftRat,
      evalZ_polyShiftRatAux u_num u_den huden_pos.ne' _ hPne s,
      evalZ_polyNeg, evalZ_polyMul] at hEq
    have hpos : 0 ≤ evalZ (sqShiftPoly pRoots) s * evalZ pRem s :=
      mul_nonneg (evalZ_sqShiftPoly_nonneg pRoots s) (evalZ_nonneg_of_all pRem hp_nn hs)
    have hprod_le : (L_P : ℝ) * ((u_den : ℝ) ^ ((primalComboZ α cs).length - 1) *
        evalZ (primalComboZ α cs) ((u_num : ℝ) / (u_den : ℝ) + s)) ≤ 0 := by
      linarith
    have hfac_pos : 0 < (L_P : ℝ) * (u_den : ℝ) ^ ((primalComboZ α cs).length - 1) :=
      mul_pos hLP_pos (pow_pos huden_pos _)
    have hprod_le' : ((L_P : ℝ) * (u_den : ℝ) ^ ((primalComboZ α cs).length - 1)) *
        evalZ (primalComboZ α cs) ((u_num : ℝ) / (u_den : ℝ) + s) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_le' hfac_pos

theorem hermiteFactor_mkIntLaguerreWitness_le {n M a b : ℕ} {α : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (α : ℝ))
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualComboZ α cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0)
    (hP0 : (primalComboZ α cs).headD 0 = D0)
    (hQ0 : (dualComboZ α cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalComboZ α cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true)
    (ha : 0 ≤ (a : ℝ)) (hb : 0 < (b : ℝ))
    (hbound : ((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi) ≤ ((a : ℝ) / (b : ℝ)) ^ 2) :
    (mkIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
      hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn).hermiteFactor ≤
      (a : ℝ) / (b : ℝ) := by
  let w := mkIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
    hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn
  have hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
    unfold w mkIntLaguerreWitness mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα]
    have hpe : (laguerreCombo (α : ℝ) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ))).eval 0 = (D0 : ℝ) := by
      rw [laguerreCombo, Polynomial.eval_finsetSum, ← hP0, ← evalZ_zero]
      rw [primalComboZ, hlen, evalZ_primalComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hqe : (laguerreDualCombo (α : ℝ) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ))).eval 0 = (D0 : ℝ) := by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, ← hQ0, ← evalZ_zero]
      rw [dualComboZ, hlen, evalZ_dualComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hpe, hqe]
  refine (w.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt (((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi)) ≤ (a : ℝ) / (b : ℝ)
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg ha hb.le, hbound⟩

/-- Generic builder converting a verified pure-`List ℤ` half-integer certificate (odd `n`,
`α = twoAlpha / 2`) into a `CohnElkiesWitness n`. -/
noncomputable def mkHalfIntLaguerreWitness {n M : ℕ} {twoAlpha : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (twoAlpha : ℝ) / 2)
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualHalfComboZ twoAlpha cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0) (hP0 : (primalHalfComboZ twoAlpha cs).headD 0 = D0)
    (hQ0 : (dualHalfComboZ twoAlpha cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalHalfComboZ twoAlpha cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true) :
    CohnElkiesWitness n := by
  let cR : Fin (M + 1) → ℝ :=
    fun k => (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))
  have hprimal_eval : ∀ t : ℝ,
      (laguerreCombo ((twoAlpha : ℝ) / 2) M cR).eval t = evalZ (primalHalfComboZ twoAlpha cs) t := by
    intro t
    rw [laguerreCombo, Polynomial.eval_finsetSum, primalHalfComboZ, hlen, evalZ_primalHalfComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hdual_eval : ∀ t : ℝ,
      (laguerreDualCombo ((twoAlpha : ℝ) / 2) M cR).eval t = evalZ (dualHalfComboZ twoAlpha cs) t := by
    intro t
    rw [laguerreDualCombo, Polynomial.eval_finsetSum, dualHalfComboZ, hlen, evalZ_dualHalfComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hu0_pos : (0 : ℝ) < (u_num : ℝ) / (u_den : ℝ) := by
    exact div_pos (by exact_mod_cast hu_num) (by exact_mod_cast hu_den)
  have hSQ_pos : (0 : ℝ) < (S_Q : ℝ) := by exact_mod_cast hSQ
  have hLP_pos : (0 : ℝ) < (L_P : ℝ) := by exact_mod_cast hLP
  have huden_pos : (0 : ℝ) < (u_den : ℝ) := by exact_mod_cast hu_den
  refine mkLaguerreWitness cR ((u_num : ℝ) / (u_den : ℝ)) hu0_pos ?_ ?_ ?_
  · intro t ht
    rw [hα, hdual_eval]
    have hEq := congrArg (fun p => evalZ p t) hdual_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, evalZ_polyMul] at hEq
    have hrhs : 0 ≤ evalZ (sqRootsPoly qRoots) t * evalZ (sosPolyZ qSq qRem) t :=
      mul_nonneg (evalZ_sqRootsPoly_nonneg qRoots t) (evalZ_sosPolyZ_nonneg qSq qRem hsq_nn hrem_nn ht)
    rw [← hEq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hSQ_pos
  · rw [hα, hdual_eval, evalZ_zero, hQ0]
    exact_mod_cast hD0
  · intro t ht
    rw [hα, hprimal_eval]
    set s : ℝ := t - (u_num : ℝ) / (u_den : ℝ)
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    have ht_eq : t = (u_num : ℝ) / (u_den : ℝ) + s := by ring
    rw [ht_eq]
    have hPne : primalHalfComboZ twoAlpha cs ≠ [] := by
      intro hnil
      rw [hnil] at hP0
      simp only [List.headD_nil] at hP0
      omega
    have hEq := congrArg (fun p => evalZ p s) hprimal_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, polyShiftRat,
      evalZ_polyShiftRatAux u_num u_den huden_pos.ne' _ hPne s,
      evalZ_polyNeg, evalZ_polyMul] at hEq
    have hpos : 0 ≤ evalZ (sqShiftPoly pRoots) s * evalZ pRem s :=
      mul_nonneg (evalZ_sqShiftPoly_nonneg pRoots s) (evalZ_nonneg_of_all pRem hp_nn hs)
    have hprod_le : (L_P : ℝ) * ((u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1) *
        evalZ (primalHalfComboZ twoAlpha cs) ((u_num : ℝ) / (u_den : ℝ) + s)) ≤ 0 := by
      linarith
    have hfac_pos : 0 < (L_P : ℝ) * (u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1) :=
      mul_pos hLP_pos (pow_pos huden_pos _)
    have hprod_le' : ((L_P : ℝ) * (u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1)) *
        evalZ (primalHalfComboZ twoAlpha cs) ((u_num : ℝ) / (u_den : ℝ) + s) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_le' hfac_pos

theorem hermiteFactor_mkHalfIntLaguerreWitness_le {n M a b : ℕ} {twoAlpha : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (twoAlpha : ℝ) / 2)
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualHalfComboZ twoAlpha cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0)
    (hP0 : (primalHalfComboZ twoAlpha cs).headD 0 = D0)
    (hQ0 : (dualHalfComboZ twoAlpha cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalHalfComboZ twoAlpha cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true)
    (ha : 0 ≤ (a : ℝ)) (hb : 0 < (b : ℝ))
    (hbound : ((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi) ≤ ((a : ℝ) / (b : ℝ)) ^ 2) :
    (mkHalfIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
      hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn).hermiteFactor ≤
      (a : ℝ) / (b : ℝ) := by
  let w := mkHalfIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
    hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn
  have hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
    unfold w mkHalfIntLaguerreWitness mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα]
    have hpe : (laguerreCombo ((twoAlpha : ℝ) / 2) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ)))).eval 0 = (D0 : ℝ) := by
      rw [laguerreCombo, Polynomial.eval_finsetSum, ← hP0, ← evalZ_zero]
      rw [primalHalfComboZ, hlen, evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hqe : (laguerreDualCombo ((twoAlpha : ℝ) / 2) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ)))).eval 0 = (D0 : ℝ) := by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, ← hQ0, ← evalZ_zero]
      rw [dualHalfComboZ, hlen, evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hpe, hqe]
  refine (w.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt (((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi)) ≤ (a : ℝ) / (b : ℝ)
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg ha hb.le, hbound⟩

/-! ### Dimension 8 Certified Degree-19 Cohn-Elkies Witness (`1414475/1000000`) -/

private def coeffsZ_dim8_tight : List ℤ :=
  [149479433054050229605960789408951485743551943504529794018886961984708175368639100899600598351738195928748469662691150822639245088150864846919973730278400, -6841225901515667196705151036024284347269856724004669877658393734056703426245438575615105544360778936659843057406456325472010424839560377469323814502400, -2662212014383004130233204888911179804104251312088916218748194627160355602695296094244154993035904333939544959938839347389225658495790899348263036070400, 309897936231183437199003729093297844662831936441757950859753029188354270479198812948347075877531046497775873308933970196878814550807131005521413734400, 15047993882584534674944964567853753410458703760266359457952950441891897226797438261747945132406777702189129895876983215178902093143960407962907651200, -2181881412090299146523491600679821969343896735465281273758910741593346555891075185853168450188193351413805440459829880866580885627541020440595251200, -53594967261816640929233535356464202355846554997656993884035238137748439762833261800071707773178053595423160227440171053394011305505295798578420800, 11076547012296808778691258936509690236847905558795780597804784670350082549695566445976602993773112960839473868169334303822755196307730531399639040, 130343482442362137064106573311111745979913753998737291780983970184380543985810510816834754366097303332120515594938200739498036869188675211585960, -34969122512292211840237497102784586245385705624029191444335699459623249551505323359877497050576956766257315616403775201934649948276933383505920, -240545165394718066788724643236225995426140690804579093097444334927592486619873201561062453418103082758995347417353533198202193567197343522268, 88658471462074337995795087970406293079653695237563492533950777357087569410257564627052645506840706168883842866066425286690454083299367856128, 336769454596495812771158653999976215419867989840123947352904737464186745968519466953807238791481456746381846637074209573092693625742068449, -161770293660586379940941652354237265304485621205725516008435230444160553948663215360665936666513211816727389555141119711051770423470189408, -373575299563039078438985007382799712251714601284503929973278761539898781024610673468856759758841684134922151659437499731677390272625208, 255437304138037953330116342289375353596780573281161102036207725196927880118091966527206464367804140845152954016829950450676472153226448, 294842470291314139166574068133705532725797062514096404486618904397059793634319483141972688860415169268268146417595719210288982165423, -272406589153057473740449448795997670534982503592990777381322568104174668413519648683960347372197890917640735563916218678264386768064, -159422461960861104668343795157187604656908771560445456382669503558390226960132037412503974747052499710876570092365288061042401908, 244646817923626442103289986878949466455002993053391679109190670005572282615540350097688365831577022424310564827310384402851976208]

private def qRoots_dim8_tight : List (ℤ × ℤ) :=
  [(2, 25), (1, 25), (1, 38), (1, 52), (1, 70)]

private def qSosSq_dim8_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 7022940297192364786289143542593124205392214262019886269448845241269156050274500029630239165663377546693492896076735835917765134455356810571114296383373476718501380408085340591776555485766026261500304796035253608586020317305618645115367727207783569546972435311, 40774469653937740350548331146491577742500498842231946518198445000928713769256725016281394305262837070718427471218397400475329368, 482191606183689106087001124447752111093498134315704506324504576140546060593130007471611365739443667955834963426708677443886487891), (5, 1, 2340980099064121595429714514197708068464071420673295423149615080423052016758166676543413055221125848897830965358911945305921711485118936857038098794457825572833793469361780197258851828588675420500101598678417869528673439101872881705122575735927856515657478437, 6412478120809071130761239095483582903008301168142298083136568874585890612711500724512352168730989592054449303758374839881842028771963541022815981823442727452676097409206055381004462059921472810781735758488950426968779948072188473234394387444501669092858219496)]

private def qSosRem_dim8_tight : List ℤ :=
  [2715499813117604564807426995949812914192580481932141552122550157765936047827185490112449715392454228882481389666780455167638937120412178153809571833186339105607274196797168288816802431527023094413879632482384729856495937952840797272680362998901932917788914078244661035896982898003429388049673647554068548373724518554956208658107330602933396757868867894434941707349818350787679130471691715976746033413398557818758741368292084826410615997109993687113180380104694110474481693897147700286938798722895578824192176932133051156480, 1697430141407422613464405610638302057463128299834716031428556303917823768842041848795084668230247731194993039732234346615440341886300485444848494901740825495828139393367434276198823329353081380805877054599917013814695602617707211476286995206527579170664790772103729845815842285806745711367248020942637612519978998313656793203334196009861191563396477577041617494432343775772626494046899342590621540539795476839997463116460758784552389554574450009997588412523008023312438596147331756632717136897674593716317910331008193664000, 379513886624387168102878351653685490440129216885532957998390599833263532991169510112851479402876879382740315865493716406658160639766939014025075449422966903687271968817945540777549791467001722673231984487494724338429002106636047236174434139177012864772319094059683773275863448864104382758642606037456047372306707552917503891666917466329571001014139500655014153040941724957937911401092007210216937624659745678946911755152836516945770189348653374932306566500482388177632675149602424654985134323950037932694912964725465342720, 59880953412456535326692050655252069084681776789592842734329538168948643002765007240156580851512986407517064310422448855717073672261383211438296523973170827023487971093015889850301555525410430095220551132761105251745753308394378043563717686999917392625715449888697970869870855702851260748519923593569952465747744426365275555648044652178697025918654129903198002974980493796999780916974927769585312917929374530440273798612544307874564925283633829513152654317885150664290947984204284312854619043631695695012487668777545390080, 4185555844053238317719501378808227050884620441041858605329432852197783924853342268094192086045440020361839690411515497048515912730493545166351244868130582019076444816994536369147029659429948130126075011078616847298168239149006518034519576361875090116297673355694612867556855268904962968135349444381407229583791679864833099578488268232224968038161650109912294217505049766035821449928871907328665088530491546313665779803687893775972589670695559814368308138882665821033839031830780379705644697462985520152032892552456810240, 759641598507095084297157667851317956473755962260343619165722264043466398181628796108271631345824342478052398153804526003493492227770263117693276440755214771597990292885494991610973113240168023618813933814956713915913621032644269046947352817714294961296022416295775448793188125581084036954155660955102392783595926748097887360206856906621252064289604547909100095921681497279302416997603517436444029287686772150362090721479746570643213012919633602071938140770962229504032708636743999094174019702755155388577072528760087808, 0, 0, 0, 0]

private def pShiftRoots_dim8_tight : List (ℤ × ℤ) :=
  [(1000, -12429), (1000, -25429), (1000, -39429), (1000, -57429)]

private def pShiftRem_dim8_tight : List ℤ :=
  [9361711763116845386274261585134084733229383447319924697485839418103743393412143603437148178426711392397035924785671190656462685503202280044745110984968271558638824396368, 149050610118436158020599320990847670368121696672803200227315327682163532960737470588906280815500922328432993629966044802308513058848653983795481574982963464626266793563888000, 63256124582797688606416318254948035321673704315264790803387565251363876404679114645003653266093149278888054348610882694290964732719894549096339539909208478566472374640000000, 13050892967217396010986407654930137971844047927016624275124747412745193053645976863067119754280089945006005083257519183427589247368629521212765894301739555075037520000000000, 1731888967424904219046832429326768785119379282443658079831885158768182174326090769304398259554358862079348057074628548330523145991649957408380660696123554078240000000000000, 165132071414013967710818315291758595841381211296732560197636433846448855071458157933187091891138315399447655410277962515615266109861353352380889774708472416000000000000000, 11967595487280363825716974765631330740923678749124467235601400818039998965377600115959181789198380834447446303465422525961732651136056457176679709065696000000000000000000, 677882724811349877742668963402977087061169677446688795035701443332576970877117668172128937462966962565813592662859624846758912672054068996779943840000000000000000000000, 30037588966319062675737644513496769820227244897315310702410690989192831309096806553007424219189258680931999679897786534837622388469021530725520000000000000000000000000, 999580030613961008192738430337375462818633766064651206342084700835088715525343322683270457940404116789612682389415140794835190555547589040000000000000000000000000000, 22246381830923779924195467100575624385681033987413699638039512382331461473773730384581907330387657661200058673266774102334921665942448000000000000000000000000000000, 244646817923626442103289986878949466455002993053391679109190670005572282615540350097688365831577022424310564827310384402851976208000000000000000000000000000000000]

private theorem dual_eq_dim8_tight :
    polyTrim (polyScale 190904444019524382385347788625165402405854447909548925593845545088721890638170831188623637222061373341751926687419122860327302980528875295703473543197824649123034818704792721738907337591312891983232453893158977540591354389364864380839811279947461029746462706722510987955334884347255693721359723462048356661596483544830716845954450891355130610685195070456680926828636678758030259865675632 (dualComboZ 3 coeffsZ_dim8_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim8_tight) (sosPolyZ qSosSq_dim8_tight qSosRem_dim8_tight)) := by
  decide

private theorem dual_nonneg_check_dim8_tight :
    qSosSq_dim8_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim8_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim8_tight :
    polyTrim (polyScale 1 (polyShiftRat 12571 1000 (primalComboZ 3 coeffsZ_dim8_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim8_tight) pShiftRem_dim8_tight)) := by
  decide

private theorem primal_nonneg_check_dim8_tight :
    pShiftRem_dim8_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim8_tight :
    (primalComboZ 3 coeffsZ_dim8_tight).headD 0 = 106307458143769952292691934592940311984997779841133209030373508170302490861918486253169110222427054626991217188266813651500900104166452046545600000000000 ∧
      (dualComboZ 3 coeffsZ_dim8_tight).headD 0 = 106307458143769952292691934592940311984997779841133209030373508170302490861918486253169110222427054626991217188266813651500900104166452046545600000000000 := by
  decide

private theorem len_coeffs_dim8_tight : coeffsZ_dim8_tight.length = 20 := by decide

noncomputable def cohnElkiesWitness_dim8_tight : CohnElkiesWitness 8 :=
  mkIntLaguerreWitness (n := 8) (α := 3) (M := 19)
    (by norm_num) coeffsZ_dim8_tight len_coeffs_dim8_tight
    12571 1000 (by norm_num) (by norm_num)
    190904444019524382385347788625165402405854447909548925593845545088721890638170831188623637222061373341751926687419122860327302980528875295703473543197824649123034818704792721738907337591312891983232453893158977540591354389364864380839811279947461029746462706722510987955334884347255693721359723462048356661596483544830716845954450891355130610685195070456680926828636678758030259865675632 (by norm_num) qRoots_dim8_tight qSosSq_dim8_tight qSosRem_dim8_tight
    dual_eq_dim8_tight dual_nonneg_check_dim8_tight.1 dual_nonneg_check_dim8_tight.2
    106307458143769952292691934592940311984997779841133209030373508170302490861918486253169110222427054626991217188266813651500900104166452046545600000000000 (by norm_num) zero_vals_dim8_tight.1 zero_vals_dim8_tight.2
    1 (by norm_num) pShiftRoots_dim8_tight pShiftRem_dim8_tight
    primal_eq_dim8_tight primal_nonneg_check_dim8_tight

theorem hermiteFactor_dim8_tight_le :
    cohnElkiesWitness_dim8_tight.hermiteFactor ≤ (1414475 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 8) (α := 3) (M := 19) (hα := by norm_num)
    (cs := coeffsZ_dim8_tight) (hlen := len_coeffs_dim8_tight)
    (u_num := 12571) (u_den := 1000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 190904444019524382385347788625165402405854447909548925593845545088721890638170831188623637222061373341751926687419122860327302980528875295703473543197824649123034818704792721738907337591312891983232453893158977540591354389364864380839811279947461029746462706722510987955334884347255693721359723462048356661596483544830716845954450891355130610685195070456680926828636678758030259865675632) (hSQ := by norm_num)
    (qRoots := qRoots_dim8_tight) (qSq := qSosSq_dim8_tight) (qRem := qSosRem_dim8_tight)
    (hdual_eq := dual_eq_dim8_tight)
    (hsq_nn := dual_nonneg_check_dim8_tight.1) (hrem_nn := dual_nonneg_check_dim8_tight.2)
    (D0 := 106307458143769952292691934592940311984997779841133209030373508170302490861918486253169110222427054626991217188266813651500900104166452046545600000000000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim8_tight.1) (hQ0 := zero_vals_dim8_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim8_tight) (pRem := pShiftRem_dim8_tight)
    (hprimal_eq := primal_eq_dim8_tight) (hp_nn := primal_nonneg_check_dim8_tight)
    (a := 1414475) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim8_tight {B : Basis 8} (hB : B.det ≠ 0) :
    ∃ v : Vector 8, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1414475 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 8) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim8_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim8_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim8_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim8_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim8_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (8 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 8) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim8_tight {B : Basis 8} (hB : B.det ≠ 0) {v : Vector 8}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 8, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 1414475 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim8_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim8_tight_le)

/-! ### Dimension 16 Certified Degree-23 Cohn-Elkies Witness (`1740116/1000000`) -/

private def coeffsZ_dim16_tight : List ℤ :=
  [6296579603461721966362091979836039915383448854799730965948557008194057879692165272369436389035261130464414182473884863480001235046570048011029123718317844793325441072139901454318286497329427052635614299827156579330175019121437487446474342046916302597096692783104, -251731703786582008558379572293937936074745594050782315064205332554350103693615183095566032190209957425738687835479629595555635371287429508647167148647511178195845832345299753646004320170238069163843855875574703797319712892062255481292713960135741580123656192000, -67024431912561407569052905247415547315549986623693587422817053229075960289119090425718533638432793514444472715088309783439969624624649043607002647948265118574281705414023327345006072332314874614080315759565002143995785285994420593317967633465060394421494047744, 4704223083772087496540664157499835872134732502583928210268193439213967338307677316489997329423650545072402348758968623041587796734512791942424772454280804883532310559567982836406151907880605767519810286475463073326745431373421850700622955081736863290010845184, 279439328823153117492086833240798365606877499991062980435066528909376291885909128210947942929446940767249492989551589116162871280237856875648976154785684261319522206154069277877217912200202983986456252659222974113700865236447646707613367489952135532042795776, -24333358008138216097936561860434497100692685316357198258721693370789877264109276575288059471190401329098223339549693464645879417100659593071981127748126011310883626554307037687431530408432906338338230175360348343535810709774430752445254283408396199313186816, -741203905019766753004961585781371867204438070792268145425928672165058111841750386596697886819990978978503550263285030891929019861654628980064222200733906862975751966247634739029711597802476248437414895983499324280079740670967383480076276316582512821956736, 84180514138305581198348532277942698673083559744696434855468569996302575586249692644582877644860105072691197890003189847301805041462245254019442722942955849676257345591474935854087505199551980846122590468394201400822221262915395827309809022213048982249472, 1396996350549218265150169840062309199371704312866484927478755557880352782744907997330749910048400618006861145491475344958412283660487177522717902975043275868263978280511561751194804275346866630884557261237656584619677480734336011091560464265747492545136, -199022659285248867172784961994485853709897038171406128218144333786670780450549826556200485614889375140567450026996242982717048243983322428721456112498564445687627872473375826078954906959701599415011903790396261386979344076609149609474446227284228578112, -2030716550111559278875413891397162565489403222312298105561160112553524064001990443419426140882047415933403088421611268286433580337679136506584855114431924775008804254020282378554020405171850057693561165376130756102471796635942865571500447701582177908, 371124615074522968820998673742932965959324966255411107071828454037490485891588844565020883515469465487964355898730584592794704182039386098413575218787930801702442521231436358217488804103345293883703791096666170097593943038114462271754411177731914592, 2336873576646974035521780580253155052181382880815989347532339111690660708934878421174442763577765185799125201314373623086825350061436101077241221336097123381883137195774960411434336218339129199905626870144037992437774674314266401360107757384341581, -537368258574553339574166127522488865031813697089893831864564216968865416532674119034721626071382879912194980576917941569743823680046148193106902718553407434647475464160041066591414712501870573206230657003808554970363551044692781265904661092872872, -2194203252864065236838543884501545661842560339411059450218089373812409179722205070169394054177306695029473139776925815731344069875835386502050427968445284300350108652351642046912725004183055921525562271294590463218929268308220941466764760067351, 655271990719979915800842151733777894167780838408825677212931185793069061288507786236535448197003777350521272212292106760885517275048120502494413617306399339837786157898321610745419984447572827251972602939573936409056272898480071182044013925156, 1655574691080695874505234892867584026744433211245995250194752107044936636524285766153676210785211156920538596231742275335054176624589053219042049263129841145860802817932592802841902751918719283797006028755606947561585929110297967804713096016, -635288161557978305483443517277411561039277588712727840577936935149030947326253660498945572549063945614705934709835686632295085864013339919990373845975835831080421367981695994474674917732086033347714499681285073628644742971309893869514998592, -996888368833993892459637979303928653138492828379191831282282204417062054066937934723106361164547188225871395973845832945326846667096091937033030024588218749595770420083510077251014565773893643478687827971097558549707254915269657730217376, 512851037862766198044276022093284860800532711625485467931905827567189831624840593394989644759057557308774653028863681760677372294314916829608220021184378515639269709211342005553601665452142487024836149047937791505609473198690278366348672, 434057882169915410087878443388529052835434675653782250050495990079295524920130824365964528850892040270741451512140689248886362561068568152312393381009759747952575164471798261978863069291400202195635849571891015028499529167482744259584, -295387054906884378620553251074183068299757994025009242568568284082054979502442648207504918429066008967456279987991905184257088761110546457796502195776984324040846989179214856635850518926408223256070654098201977148236177867575735708672, -120492290530822050911855187603338136425080190456729367970655445929149874365117679361175055092215757991377185100588498366863016969306676764237663260013205179330410516380483062988177133777456321783191567007543877003760289961823397632, 122169057707766136690084565453519766224264316059130223396036794476125693221941487406707911145104668487073476446295248594701074241104701511332104885099383957475852914988588592205214726359924403125693154796519362228257582476623848448]

private def qRoots_dim16_tight : List (ℤ × ℤ) :=
  [(1, 19), (2, 63), (2, 89), (1, 58), (1, 74), (1, 94)]

private def qSosSq_dim16_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(9, 12153644312007225694810326114109659925688339665013662655770550339389378504629924122824938237542658317664247041729654748214656337622921229888444430436536988944381571207611275878082043060497786995153388875580845672313871965187962411087497462079968006552745153426578252092957797264174753384151560545702459589255906795308095845015813160732076813573298143718791763174004588686058927053333027893652100933670730539005444020834468227052299419848550843629701417743631940231127825861482136177086648458438528564579035683725097787721886783962388613224453857812040707051407740540567840220076539520752611697276042247925578997497134577082310676336461268594554724558823737168591037572034315280713083633858395963308757167020480482761984552089799969491951958170992094256302597157893581863644455453165389531494215224384562041115106083241155555504604986409889759019958150054113711167846242141019737189817856815339864320155197208516486127691813130487085902122113921568636427850368890255888633279791457085335820081179426863581180122430400949231418571109473791295753630914530494055644719774354329951924057714307762241583670619394492759336975294280628208678492136452668793247440, 954445763341922942891285667605623173627064969211954870281537456844731978296417870364905555821130222555261534736681629646102142508630480557282069414838937167780100898348348376603240049686909399419477771847807517408262363098623816, 23377371330092174265765290349110495762460028755058515980392271799934309175852769823762323398661093145980093962979532933252010080243485739485073038065561074758481837639971623003275328121304014343033058582970598687344235347030344231), (7, 11119881156160148745736605869653696988103430991551623712085254626254786669309939233617869607832120001997837877447034988085326613480986293934783300133671887334237285342419985400801566183787286644132837664365393085134956606035157484694540944445752064425502072926028620389592277595494941103400551318778944160766860825185975551623014574857093387225740536301102652545726849784137607625283367672889334583235997035855656860291109495942863267069993957052284172243486255555474533808775997314677268443898380337302501754742087756634311845548267348127086570185030873657490112590505658481271332688669937049618052664242145900412194007323634176967153521512675889383490837700230193867194090406788172539356780080, 1092965306133186219809584346094634292311600870134753727014214209619427779535456411663368390436018455711625720564441450420947382742713346243496233216023255113579523899867337006864576913422102594161170809585444066981089998701373637272592752721381182297958832692517525265448998280400062204588832112356436839939496256360063347977113762938657002758953796675312673987799395286286750930510998576278297662426345083987792641354814228067742275932804643915397576575471343, 12905294327390054501220905031196243659727202798689330594511754316315790498086694914561121146232577135126033125359487837046612215460826871540397236801499222156239263185277674225014701371234048965071772699100600212391958500389519267077380967565692705392768342261389297382299947089940082661637980319806018668576523033926062654596642139789569079051601022012018339648563037586498345793575081829102386130831787893631084306799084052997283912532794569065708220799172676), (5, 119305720417740367861410708450702896703383121151494358785192182105591497287052233795613194477641277819407691842085203705762767813578810069660258676854867145972512612293543547075405006210863674927434721480975939676032795387327977, 5559940578080074372868302934826848494051715495775811856042627313127393334654969616808934803916060000998918938723517494042663306740493146967391650066835943667118642671209992700400783091893643322066418832182696542567478303017578742347270472222876032212751036463014310194796138797747470551700275659389472080383430412592987775811507287428546693612870268150551326272863424892068803812641683836444667291617998517927828430145554747971431633534996978526142086121743127777737266904387998657338634221949190168651250877371043878317155922774133674063543285092515436828745056295252829240635666344334968524809026332121072950206097003661817088483576760756337944691745418850115096933597045203394086269678390040, 16375983321578286036049762280253208229737622637123691845695454610905667972136882371327709988716068294221399371422499277766571248430688171123453940351194443525851617485141798764218326915217075417672706904080332080223547257221458711565967785627570581679419439368258932444085993493355361143068699967996495762875120870025086137323222367267293575173826319070311255948332570340087428447714716645767220517967595357336178322203012562150535205767688611939962897328026526522111051485629464247209413886522116815564387514280761362886928849801280342812156556625227878798061431013364922281549508633565045854065581623326799731727300220114245310289319510704126362020293840126217734991668200336931769351537206841)]

private def qSosRem_dim16_tight : List ℤ :=
  [2376471342229624011706534198949357074948340279635280887599166206670493897420038989685978215527962519609729719945220622951911741326930754188129982683170964711369924739290432053219676168726851260259412723354640892467857001563389049677273716084508112641621115851512879353723722704457142606524179441742395235388984527485846493742909879858203961551012548348258042172307772107723005275857674061411359955403871825583372658073783792245799851385818964581437371323874705432914551761768721837489646041981081388179420889402610518033123363232468850895206896374524118740545836778642716060028761558112126947836617662296772326123831132692729405918501502456360600805589178480372043554168401905884865249546561052382202931909522631728356025500404314202066008594779560040231568171733903136864500773332325179813721883505502018905042418501270534602438966923313612583913196667690195871244712051321390872556964946320999573683658863881380023499456522127510598233422124816931761639940221771236256599313786185279419250872705596794743728724924498507258689840024768044774855531591074020923173568295835583855539184068097142987652764664329075334936898636453167876323203494444598670942517715051231864810233351067313763814754377899771902497342335071949136024318885106667891584865133252653686372645372628554054292901023541783430864161344282155202972266066160291415488700331333218330620591261618241886824974833476151752014006963699379010304506573735902466543619048995501246908381391410412093579771020014449364146936425689555580047151041841821264154892625480673610998284392668881813951785237348258973408038568560794309402531531233899312327600903555777121280, 1385127022168289626528038512431007429537841800616443789447009869948819754464857624110076760642900342316951912062929741805815125686685740873968434767455038425301850138662556050808534320472518265491031513960423858353957341605221018389268843261812219165724326196722676329413266049867520930391022458377577033975312697651769526594991305257363389725930488807449924961107796897413385561301287110026195450212978807896241901876240689802749443897508563579213235136425274931868505636488790187997125844061294143508416826675336161771066466766571076850222631106291887845264234690203682484215621684139561161710295675810277704789544283033159354293139983824275664043808044775147258105427732166100469214257947663402629077615617937036082815915978044679372505209150608482308546572496039349208790479905985235542204047873496444227988780030247578865284147524956062120965037552842527783323987067478208985205799083358344360299379372821909418840992012781006032259926708503239902679405729254409075298565607416925762094487408766859074634147587535895572548310808093797538686481476333742260919612391746792697370090467917795816071101919154592934358508890357797537866021412935660091858129993791151364946167819758593232907114465232812515824560300235530022298872361060061746547340816734680404300004451436376966709769481409140065074820014146494735504929917531686929322688762358374806876164140719222159576657133498395493634019280091904826455290755280253102932357182831396075304683625683516848894700818124307715006376712565272522932766417847471711318126848248287819533778517986769409415067606923705423279122603322360110403084209672568810346437672793610270720, 291956864149559298837012743003154261241053410981641694636501291057867935510339694899486925544052705277151840683562900395237453079917273101211772842551212049922900784801028854630041488715337555019301248520711842599966482707624286269469074562449924473764907749311743669021772190596462550441061110897524893675360663498365185889015322374413710860928676327084711672750316128145297532158867081142809204174079874249884032660993919666857707784338335089823956060409550180508332887026238094032368474679773080046828492459408646782390807903235407814067945876853334585954906630619400150902245600706354065357144152164326836869030270004457040338472221232496219097812952777350267757203207070415274381444567124259231762822835093851643502704397531469387515914883128390951017052883090907048151580773935133116901111481297033730889028469651472101940502363179935909585305996653575335830043668311315577398295479666319192545064438612286597273512524443326472906588012173446850151437216713508365000072776933905542518069995576827014404948314537299990839619961219768233629576161491583635466559241523043942767397357269604810532614933503798144140400121495567155663828967890226639864028201656365880356274330070047697410106129199191590580044090586133669845452619586406548096264621151569833702608497360933666796865796006069001097499797846441309989172856117741351235508281110695596055227337417512998826533383815807251037592804214489817774125754474007558741577353780921294593161129342006469890043127577560653787936861454365110982165610550882193667976118320720885806654425926571794970321488133032820651284442078076733815427532619872580371393032737621067520, 45278104853372990740693765062549570655369711574824790840543442888226457096813893432589365820093050482673769633716139870197975191455890112468989999167984442426075345522723057147716221627738672299547107316532059259630075491517743816769563598516170273329939368649299985820368666181812637460904382330970685640979993128837872620509485046080476360255977410980053264163940698146056054302850087415393657519615283791688805526283697563507669990236917030731565553732939965883987303119748544273052586567990301216134977044181558117904654253591668143890158503838373599578162079358163658231924558760570403122023875175334219847309328441496958787831170166934165439458294353748911172979708989707106886809838554060552510172101011140429513767320484145937701594927679168034949293505625942585759762232451147007277891116786866820116311565303988640041980609323806308714745776005819904171846430502853727607311848809056463857039718886300800777045883942730059829801631964623196060372810969666801216594430499192385357857299024249772216388792692039355255683723878033910113741780627588014817221527226366470986155612387404038831130354737010413565179146548917973553615677562746145085783189096683506742758068542820212017297868287970506937127498742038611665323279751596479213866856703608824874362933886324033814061290964039928016074500070283705637065044841790862920389153165259413714737635960674071548330075733265612949890889387768040990421398733577607119170168165695169078061349881749185497234069275412197987920041597555255533387037834192825739823837429220111510906918602347510851602767749082390807092939867565583152311977582904579029945356884303982080, 2940191404654685330453478566757525048940816819788063054040478947857887551779615061602100053332590729144037538948654742370468212689082411704376221253712954904441174406197337815764396855956301870324532494033881703791623870800568441451863214174708620299061456350131043220886928789303664454642982735111251998816781867112315121312427657010704065177975651307694816612285551878574666817626970047517833572213542655502353339530622212325573737554446719012886743466741571571302340612790465811049203792298799656502153183424488462900860118451419255159136479894129802764720696959098919615031981210138493834136759152020387186706485832123637325645115247952251162390238334738087631646299128170552495009119377694730048397746614071397781472155561403167500880531269633480173852591195836800197296254676165287811634359744437720381778723419600555247611433305720298506881404255337143207206737501983947613842699350533720682240698651114342205394327534384673215486191442149657998702850948947612160801695425924649266883641411942001665018843278000755687455441849601784432237595725114479998770375291819000937691268083943793148886762589234513680049038258226402807857351402671934106017928262146803717918992875502400600905060366217050598584465295543830842306546067920394890312003173787534920824029382439274883095291885198697513796028230588604401455623238678731430941313678740448363243437727633491474376392020392409910887209569659366795731745948852092313923717419532926790275494904604365762611509201292430459131398805353027774866100028189162060172110788118544238212830501214985758412696236712073183404048373538108573117414462436859801173902634799371840, 533595885550663606243205965615181757233719959361814779773989031029678530455672224327040044522214567173850652992019947354661915814145435542750768495597299212606077462502139404836312967526273907934796384648232929016216308294020067689162356051730391859755871254418434941431464186213510236604586358980321590789777808265627931909073158659995933673586686394103707381136565349395173633677325849052833606763784919139424162586091954360707762695387834755987040193592967835863944571187598147432037357057774788583231167693749544299492951274265968248158081741954410290958304160960200370599544107093709953216997068207154827476435000962329094991139467718735788420772941420613573290285882167917464036354524832942933772728663694358485280094668541980111568749262693205072071876792625103228738044294234899183653235419305111952386912552203754521528796761644338192680510114913543891964726251305584070543747298088617403705687430991249601680796655603565926452388927369493053439746426428103518954479802852138023423036608327050337230197741317068534166023343695114881730707716759032202033305197203072110836769351299321639985809757089085486092903472039802984969878527309569202937306087071914966018760575549428816700183212213829295128380491808150272345420147643668765138059317891985000728999520160121944980913708507107435633376722479272084542715634965957859259428015447243477817092064997559477672008256485750421170984491263444726103344929468030469336936914545240145655529732002481405347696627744775457416686302711582195189427602692397108813164291670898301624376945011475535372556146544989594973500023158795945820693171499431297242304475052325863, 0, 0, 0, 0, 0, 0]

private def pShiftRoots_dim16_tight : List (ℤ × ℤ) :=
  [(4000, -49898), (4000, -101898), (2000, -77949), (2000, -109949), (2000, -149949)]

private def pShiftRem_dim16_tight : List ℤ :=
  [13507939538569768603750851294717150105438206690833252616549947686468247428532112872522345281266198687184867466671616410969826618156634743204726820563711831989552147214810369147977460276384229417967533210195967572521206710967460531236636525027778878581738283402705094028415680380513728, 399782942578427453620169030100525427497363516022889903478337376671609404452434831589028463744992474270898079062223008808793118422838107788859563015009234763600653921208858126071630464291737302681404132074371082598127845937030371165210084379625822060896531942261499693055518983412390528000, 152129494671718210923679814240567958466550173862855121631516538709109039183670634381934010914146811084492813160290692933595928293470447523931728809313429556964138514324426486363580666813529001573679902910458108509883008116361928302780472798547496406280068165628969391800672876929536000000, 28283813418200185387358471104848399359141040733411563753164398317055624465729348984001925106195943197376079882157306429077147980472377982086585823677703356938295788945356763093360087988571149210160515423083430869181287033870852676763771612971155259875472376639095613478828760064000000000, 3408008394451969068776214027366039781857892974234578447619431566950021739362804706281332984956162267479286897340077803083120895371597345730557825617065672623619005923231074150213684988052631335598343197932050119050992034429801223016297846673775256500783546239581148380984320000000000000, 297702653671813851315485042071727716836705272650410755274751652895924698033144950994671859847696342417838175306672144245445866523883014056720595388800483866941343344056455768790983588961376109738414616604094588752081698700070764147771284614867563212140460915484172285952000000000000000, 19968818944606497113704433211090534704825936593147907326013593938968883753454295314993140645426817963010852653111703612780699017286271325380844653429802769334675676630235734146012104110122760020551979981915109949222486436799093582027873426867930539197430759402422272000000000000000000, 1061005263598497135611928402752357583931547630515386707869545571541522096767052830445546428610094918152040234275931174082206717206159658820671925254979797845021273539354345158489019420044202420298036875695815929239171355548030439899809061111371171848208204857344000000000000000000000, 45251970501670595317220020470107641993604111295982392675654044135218480354353771255175206093981543509420565069490868049340288831588444287732564877450416135244341954054629196596286155723248861563956389905315204343385156380303824918862570704718750217726345216000000000000000000000000, 1543023770488457589758520641114908002306879109824480253984901703897863297614054560941179042439634440857165168894444297716186456550672757816254004956527254071893625662080311288186987222601503390984603236318330489227094199213364806668945585032860124938240000000000000000000000000000, 40984972703219259190472118146499984211066444858888877899458952610884500375058876964562105457053355068451262712566727249896502206326439208602036739996338355452054472100683299300322903515591201393371892880917159908257144205467550369528121261078740992000000000000000000000000000000, 799371166133122544508886551121710161801344254960232791484598729513823532502673051431282601645984814625611877285360501132896694049744517512376155854630453109644983524288095300618807676481907296247766307222055787288125888263228766384662486188032000000000000000000000000000000000, 10153067327544982800552055428642745498129909092736152065939643163624561741005194626517233880063318825990999936202788043275714240459821992263533128975577327674801139236281325325488013700870963284303849866271850170537932010132103067402502144000000000000000000000000000000000000, 62550557546376261985323297512202120306823329822274674378770838771776354929634041552234450506293590265381619940503167280486950011445607173802037701170884586227636692474157359209069939896281294400354895255817913460867882228031410405376000000000000000000000000000000000000000]

private theorem dual_eq_dim16_tight :
    polyTrim (polyScale 1449999290344994552476486545944550646493854481728719404545265940186472852530352576417038592788220175817513199638285787775857821975789239113998839013776496837439419267466498080903021558530211263829227458998726344992734697865083271046489276365989225611132838411258300267159086583883591732685290534640726113501967857531662800435015779022029526967740992870358524388610557023587936484861918359731481556548581731490837462822938701751317649316380131844165402247348523970468177069353008581201123334603430885321413140124149775331019780809686554095593062809159566908903182689304208216259264403852007622074491199625678958407593387085565064291589773136704718902465131549882632222835599678106147935136194871095889162307030056966502602164095659382386109187828190817781008575872707864071229848574182608998811402350683660609650187488608362341339455161484369824876172759648857071521877847593431214362340448962337560376164886146584834974368127988553015528253434787197825230745317388649585787210474115919944770745957323385846824711060845503496307059025773771349772485936290219874667019317404803556934795935736076145425180299468296705330470633348146209881041947179071678445063002253160071559007122959136679360462337231613400361931645518898270793319340604691528926829555077317419996152890447072333582041451787972628000055303464624807633573624966172257438261210201304392000617585477124149734362195628880 (dualComboZ 7 coeffsZ_dim16_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim16_tight) (sosPolyZ qSosSq_dim16_tight qSosRem_dim16_tight)) := by
  decide

private theorem dual_nonneg_check_dim16_tight :
    qSosSq_dim16_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim16_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim16_tight :
    polyTrim (polyScale 1 (polyShiftRat 38051 2000 (primalComboZ 7 coeffsZ_dim16_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim16_tight) pShiftRem_dim16_tight)) := by
  decide

private theorem primal_nonneg_check_dim16_tight :
    pShiftRem_dim16_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim16_tight :
    (primalComboZ 7 coeffsZ_dim16_tight).headD 0 = 3027667923345535982611446764051066000778954691281862545479195775543994758776559126698847796344268702166665151747222990820546577690211204382601699420588538802758139104867316769971756913953316128294419682456110934504113007532098353163096214482908644026372707905536 ∧
      (dualComboZ 7 coeffsZ_dim16_tight).headD 0 = 3027667923345535982611446764051066000778954691281862545479195775543994758776559126698847796344268702166665151747222990820546577690211204382601699420588538802758139104867316769971756913953316128294419682456110934504113007532098353163096214482908644026372707905536 := by
  decide

private theorem len_coeffs_dim16_tight : coeffsZ_dim16_tight.length = 24 := by decide

noncomputable def cohnElkiesWitness_dim16_tight : CohnElkiesWitness 16 :=
  mkIntLaguerreWitness (n := 16) (α := 7) (M := 23)
    (by norm_num) coeffsZ_dim16_tight len_coeffs_dim16_tight
    38051 2000 (by norm_num) (by norm_num)
    1449999290344994552476486545944550646493854481728719404545265940186472852530352576417038592788220175817513199638285787775857821975789239113998839013776496837439419267466498080903021558530211263829227458998726344992734697865083271046489276365989225611132838411258300267159086583883591732685290534640726113501967857531662800435015779022029526967740992870358524388610557023587936484861918359731481556548581731490837462822938701751317649316380131844165402247348523970468177069353008581201123334603430885321413140124149775331019780809686554095593062809159566908903182689304208216259264403852007622074491199625678958407593387085565064291589773136704718902465131549882632222835599678106147935136194871095889162307030056966502602164095659382386109187828190817781008575872707864071229848574182608998811402350683660609650187488608362341339455161484369824876172759648857071521877847593431214362340448962337560376164886146584834974368127988553015528253434787197825230745317388649585787210474115919944770745957323385846824711060845503496307059025773771349772485936290219874667019317404803556934795935736076145425180299468296705330470633348146209881041947179071678445063002253160071559007122959136679360462337231613400361931645518898270793319340604691528926829555077317419996152890447072333582041451787972628000055303464624807633573624966172257438261210201304392000617585477124149734362195628880 (by norm_num) qRoots_dim16_tight qSosSq_dim16_tight qSosRem_dim16_tight
    dual_eq_dim16_tight dual_nonneg_check_dim16_tight.1 dual_nonneg_check_dim16_tight.2
    3027667923345535982611446764051066000778954691281862545479195775543994758776559126698847796344268702166665151747222990820546577690211204382601699420588538802758139104867316769971756913953316128294419682456110934504113007532098353163096214482908644026372707905536 (by norm_num) zero_vals_dim16_tight.1 zero_vals_dim16_tight.2
    1 (by norm_num) pShiftRoots_dim16_tight pShiftRem_dim16_tight
    primal_eq_dim16_tight primal_nonneg_check_dim16_tight

theorem hermiteFactor_dim16_tight_le :
    cohnElkiesWitness_dim16_tight.hermiteFactor ≤ (1740116 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 16) (α := 7) (M := 23) (hα := by norm_num)
    (cs := coeffsZ_dim16_tight) (hlen := len_coeffs_dim16_tight)
    (u_num := 38051) (u_den := 2000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 1449999290344994552476486545944550646493854481728719404545265940186472852530352576417038592788220175817513199638285787775857821975789239113998839013776496837439419267466498080903021558530211263829227458998726344992734697865083271046489276365989225611132838411258300267159086583883591732685290534640726113501967857531662800435015779022029526967740992870358524388610557023587936484861918359731481556548581731490837462822938701751317649316380131844165402247348523970468177069353008581201123334603430885321413140124149775331019780809686554095593062809159566908903182689304208216259264403852007622074491199625678958407593387085565064291589773136704718902465131549882632222835599678106147935136194871095889162307030056966502602164095659382386109187828190817781008575872707864071229848574182608998811402350683660609650187488608362341339455161484369824876172759648857071521877847593431214362340448962337560376164886146584834974368127988553015528253434787197825230745317388649585787210474115919944770745957323385846824711060845503496307059025773771349772485936290219874667019317404803556934795935736076145425180299468296705330470633348146209881041947179071678445063002253160071559007122959136679360462337231613400361931645518898270793319340604691528926829555077317419996152890447072333582041451787972628000055303464624807633573624966172257438261210201304392000617585477124149734362195628880) (hSQ := by norm_num)
    (qRoots := qRoots_dim16_tight) (qSq := qSosSq_dim16_tight) (qRem := qSosRem_dim16_tight)
    (hdual_eq := dual_eq_dim16_tight)
    (hsq_nn := dual_nonneg_check_dim16_tight.1) (hrem_nn := dual_nonneg_check_dim16_tight.2)
    (D0 := 3027667923345535982611446764051066000778954691281862545479195775543994758776559126698847796344268702166665151747222990820546577690211204382601699420588538802758139104867316769971756913953316128294419682456110934504113007532098353163096214482908644026372707905536) (hD0 := by norm_num)
    (hP0 := zero_vals_dim16_tight.1) (hQ0 := zero_vals_dim16_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim16_tight) (pRem := pShiftRem_dim16_tight)
    (hprimal_eq := primal_eq_dim16_tight) (hp_nn := primal_nonneg_check_dim16_tight)
    (a := 1740116) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim16_tight {B : Basis 16} (hB : B.det ≠ 0) :
    ∃ v : Vector 16, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1740116 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 16) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim16_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim16_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim16_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim16_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim16_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim16_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (16 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 16) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim16_tight {B : Basis 16} (hB : B.det ≠ 0) {v : Vector 16}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 16, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 1740116 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim16_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim16_tight_le)

/-! ### Dimension 23 Certified Degree-15 Cohn-Elkies Witness (`1983406/1000000`) -/

private def coeffsZ_dim23_tight : List ℤ :=
  [7016356147054174610452919895806208296960518567133489769937407022206299605482559799057833217950418360406178400685103200, -136528450970760485663453812520515755484120216843961953425411459890596928254051368832563465692557665149195222522760000, -13352338210234268759719356930961548893929052640623149474682623663795056470795069569303093596944133819040318435894032, 384405428812349070103240278435439863585941644277764091099682852147824584757917469744018669297410720971318926584640, 10504847242156535866554275638434085599091335310055359409378126952865493729276433807411006982357011949134045844784, -372724636167114907531203813476740758873571608552176985360465958599485437725473114569114530466152883616249222240, -5175974385144411401201363018974807184006637944152644508574686501806947885683156733789223020644655087477725464, 233823961200620634960854781556179147886546223978621314199687075768663144164602428299895727893004883643213536, 1725743262168466155764509633034672376262983596348508796321027217598289010144133294514990975966347783242966, -97475754340658286437348395837898863903252386042969613082137597713224672134221502116526031552435447785684, -410471202115855623272525409608542787255940700170102748951177057706717728697231230844627585500441425305, 29979356783248780195124072923309274292267765438972611313330947557201977193770312533232832356531842708, 64780010381574612950211911314084923620489877174299832559253377835733756740055888992359909923048012, -6085294239263381706940206490070385104758035842565502020368081307526845301464287799155736881186812, -5983633759874137948024858553754684182732260575468275368537317160032203898022452481389130201565, 788240961029142079137130757803352578583561755757079077778293581018865810637183991394494153052]

private def qRoots_dim23_tight : List (ℤ × ℤ) :=
  [(2, 49), (1, 38), (2, 107), (2, 145)]

private def qSosSq_dim23_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(5, 376, 67084337108863155671245170876881070517749936660176942789642006895222622181887999267616523664, 311793283642440442947516955097692820152158295506300962214862692579568676915563327377203529471)]

private def qSosRem_dim23_tight : List ℤ :=
  [12139263857126178555984782108667255131703826883868898817077305831757787165288960175070034646215032724888471716129587799793018353882301305786562482145446729048033250744663297594936360791604750160, 6480810915471348512844375778071683473664408761046300717499566276798252399452493274513507167303327046731536295140182701043100202672641758565517033147739521759924620297170174540442711444109709408, 872975193337572370090580991240956154590568303136877916049104102655310194022520915580034145606761099458097765646636189923844544132215508522265853963092137475623449270136560955587893625765925680, 141423637789158216291289317305058429228157662335201462899582239679983306728480936894492536664153218533812754326494331010084246679998242229531169589822293225848761666375810038830580192146992640, 2378227643444029410165631896218483976345852058322642131478359806933807808909965303189060828779616985690689735265033660657760030754277771241502244308682023891975015141900334685608292332715136, 918523794347781836520340370939214533905571892982158664287739389223896672404353407588462962307970404972887489215127025477940961268529892621139576395586333366549445817603565463832762718354056, 0, 0]

private def pShiftRoots_dim23_tight : List (ℤ × ℤ) :=
  [(5000, -66413), (10000, -287826), (10000, -477826)]

private def pShiftRem_dim23_tight : List ℤ :=
  [13415559614896911440669767068622826543600406608037340112557079703883080569718428838959017577386755804781614383919236745824275618953019392, 603495204149996038655776826874368322105620168914545858935730245819040152048892503506530836138875365086198197111780113669631565715267870720000, 153322583504422224368136879246590297450051648494704060460817230584388717178561651827977369284199557452343074249820253655999313908531200000000, 18129044551273184343624573774603367059216743312757739009862504263374656527774596999119271112558776690238509949292976998566735872000000000000, 1301723829939927573398309440160959054090171405335721903676588813525919270862616555293376306878975665361429775302942982737920000000000000000, 61981788937385260184148450644367142143696791832880779097132748140384985906772522323659223803859500484916886018406860800000000000000000000, 1998915231544213445766921170609507598451374007821709675113110613665116763595099937465635807904526655137524579328000000000000000000000000, 42483769529583791326764749891120140871570088883656525184642497379852196802761668026670324739958013585466880000000000000000000000000000, 541528354700497094011263380451807639165975914698894262076185608999077357439505932038972247069104172800000000000000000000000000000000, 3152963844116568316548523031213410314334247023028316311113174324075463242548735965577976612208000000000000000000000000000000000000]

private theorem dual_eq_dim23_tight :
    polyTrim (polyScale 4192771069303947229452823179805066907359371041261058924352625430951413886367999954226032729 (dualHalfComboZ 21 coeffsZ_dim23_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim23_tight) (sosPolyZ qSosSq_dim23_tight qSosRem_dim23_tight)) := by
  decide

private theorem dual_nonneg_check_dim23_tight :
    qSosSq_dim23_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim23_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim23_tight :
    polyTrim (polyScale 1 (polyShiftRat 123587 5000 (primalHalfComboZ 21 coeffsZ_dim23_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim23_tight) pShiftRem_dim23_tight)) := by
  decide

private theorem primal_nonneg_check_dim23_tight :
    pShiftRem_dim23_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim23_tight :
    (primalHalfComboZ 21 coeffsZ_dim23_tight).headD 0 = 2416318140636089920443643248867596107165376200507757451480834086052634149623340913672823560745001734754253954693896000 ∧
      (dualHalfComboZ 21 coeffsZ_dim23_tight).headD 0 = 2416318140636089920443643248867596107165376200507757451480834086052634149623340913672823560745001734754253954693896000 := by
  decide

private theorem len_coeffs_dim23_tight : coeffsZ_dim23_tight.length = 16 := by decide

noncomputable def cohnElkiesWitness_dim23_tight : CohnElkiesWitness 23 :=
  mkHalfIntLaguerreWitness (n := 23) (twoAlpha := 21) (M := 15)
    (by norm_num) coeffsZ_dim23_tight len_coeffs_dim23_tight
    123587 5000 (by norm_num) (by norm_num)
    4192771069303947229452823179805066907359371041261058924352625430951413886367999954226032729 (by norm_num) qRoots_dim23_tight qSosSq_dim23_tight qSosRem_dim23_tight
    dual_eq_dim23_tight dual_nonneg_check_dim23_tight.1 dual_nonneg_check_dim23_tight.2
    2416318140636089920443643248867596107165376200507757451480834086052634149623340913672823560745001734754253954693896000 (by norm_num) zero_vals_dim23_tight.1 zero_vals_dim23_tight.2
    1 (by norm_num) pShiftRoots_dim23_tight pShiftRem_dim23_tight
    primal_eq_dim23_tight primal_nonneg_check_dim23_tight

theorem hermiteFactor_dim23_tight_le :
    cohnElkiesWitness_dim23_tight.hermiteFactor ≤ (1983406 : ℝ) / 1000000 :=
  hermiteFactor_mkHalfIntLaguerreWitness_le
    (n := 23) (twoAlpha := 21) (M := 15) (hα := by norm_num)
    (cs := coeffsZ_dim23_tight) (hlen := len_coeffs_dim23_tight)
    (u_num := 123587) (u_den := 5000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 4192771069303947229452823179805066907359371041261058924352625430951413886367999954226032729) (hSQ := by norm_num)
    (qRoots := qRoots_dim23_tight) (qSq := qSosSq_dim23_tight) (qRem := qSosRem_dim23_tight)
    (hdual_eq := dual_eq_dim23_tight)
    (hsq_nn := dual_nonneg_check_dim23_tight.1) (hrem_nn := dual_nonneg_check_dim23_tight.2)
    (D0 := 2416318140636089920443643248867596107165376200507757451480834086052634149623340913672823560745001734754253954693896000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim23_tight.1) (hQ0 := zero_vals_dim23_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim23_tight) (pRem := pShiftRem_dim23_tight)
    (hprimal_eq := primal_eq_dim23_tight) (hp_nn := primal_nonneg_check_dim23_tight)
    (a := 1983406) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim23_tight {B : Basis 23} (hB : B.det ≠ 0) :
    ∃ v : Vector 23, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1983406 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 23) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim23_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim23_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim23_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim23_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim23_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim23_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (23 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 23) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim23_tight {B : Basis 23} (hB : B.det ≠ 0) {v : Vector 23}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 23, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 1983406 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim23_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim23_tight_le)

/-! ### Dimension 24 Certified Degree-27 Cohn-Elkies Witness (`2001801/1000000`) -/

private def coeffsZ_dim24_tight : List ℤ :=
  [8454388174493343155116495413058565209327291313782391246792515727964189564801290860134187072212256271578726058705228249752890499128398514927821605704206005473680772005610544757822971937041695065475998251874442743215070705517120042670937613731940369770272696299821372406088519851619609376528340701413412293964662337755872829590902575770023120887369024490054103457631431483392, -311383731799978934472865186448809297937103707902608702053074433807596572095404410976922318972700594876236721815432148855245292255314154889730560869429384786483985016917621813743106391243525153719981475226276628086578917864684461042433666271924609180942875743412143774124889436194431318955651866351536020362076683877059488323652807875019924785251314914524452424635583954944, -64502723368100010467383731387967524287639201091652712145723892055189305734172728473172459421706483636993846222440878544762607664739214785180738665675623720019008028474485052043614582177841726484061070024912072641789731080671343572828981335626099323380437867655232724824274268426062942736597542997977329928298874617211810586201798330743151608910810094199365053716947822592, 3514030584016684627501577713249052624854224768550035806086209712665544283761516062626115527235340260610578348905120281875117975316160338315522593949337547887208312679055492493754241048106570113551857489293313104166585267610166138696924921160498015663488972563770862948694802060333981889095313467857095544574016799172712257043214136693961857908416502883000745176073961472, 211070332976173970985289435004915670760578775887806215074348401670181739803200506605129602860228355137839317463944986255493465253630364880644773381826086723444029521416244975220046463562196327280136324329851870662090316500983542093388700291661358803766662436429290152002332085586774405883044402827300578136832267174194349270049746277475511680105328378580791706704201216, -14000203320597945393049703137854175767498539765716310836173129424030048921267554606929351972566423390029563326031172221658332238004246014502341649101846526117759421343810371388982072435803165122342958532350155841577204870242903289431912373854194219305093195360708389612652540141192691607220152410054727627029731940192748137766489296357006347355900176546720095024009216, -442023996652771055234699318539587154318706030439203400215361934461086880217753395901446840907067188130389278199646630090320021496685638365413929234214786362013780741622622557607378920241075900733478031215338145507558950687029302043406346189430496743637304355596178740029013661382229837257439551249700688405536298373019028331488802413972718982050565387158584792739264, 35953544787691051704140202574538466215909126548087942716998000712134170331291335030934100951102566288161808058072809573758651295925450198967973430425185489980667578555536917645083318599847905073367760911953573928685093530387241362814244460084913619439257101113763991046430181135445511409260230328002692158287078333675234448953379356776054707541967943002084627421184, 672649171804889407767004742933587290478923230726159862727645165851908798498148496796092661122397634562731896098351074747062899474879398618638802126901813936247365015553647245257190835047169691756059875418803607252161958611088094243832295693045100279137882409817566095065511642617663868703238452451294812535366831901920350659158723409598129581248044453384160680392, -66015456877610680220895923796334006872860150244945627498315880904251972165389308010837969554850099887963876330006815919189077276085920175027243108418681904568159167873368378142393821048651552956772444195331222399515799564875586522707688615230969740831598366802292274311345273925050530818860155461321219415040335954905339611863294602815132580486110733574778196480, -802909573910422552247328697435774192475055811856705758486075297489120309312832439523861268762791600632329823598128146648199421389428489014486547213912052868089499742478981486776098853273159600208077123006512978219024920232063340432344901480032787735058399934772240555267873717349848295844124096294355785604984738883380709822490052089245480862301221992861995876, 96900430101793085967498874129357701244097895907904467826444882869166400780113908929719361689763135216577553054681563786122768518063536517778680985100745536345275719150583842454028339556359771031731111268453568590603831863670151896305109715125672911544874028012586275135923783253782176182078257413202971974846942228227447890934312085066271290119755174307691776, 776164522163511956170391948005977803736481715280410175199164878541596725509929353674133785879419808476186916788091680360955601496977300287674460324987472472842827847220251872253965446311721599106734762373218470077986965213116381669582214066158219811278015257747269075085745992291385251724487595473754847653866375092307104357865156928812464788927914205899927, -115017805706238334646273577462804705443315034206946476096046741743119509404838739836946832719945291438966571296732373061913430959932667249352065680407120542917586586986475550347361707288722549389956690068629481443033678299397152773719086033171721066864630336497623763475291953381724742811903419187032950933669462530302404616117953821240756799705257947846176, -621551389359214098386875708956285430578640449757007182492549232805412743040603538368517627264942561029972006495281806934593308216782417455398588736825765856806495380552294967561168814721752540773212129159880266740237455688400497539825782018822190599411360580554162358882261786507591741895331394359938460366432428675305532454914543600219318465674002486095, 114153143787937553324592998381537292767798828252028270415181624202241503602308008289014348933079602028370667202077555110092055545809254650981542682394336183603872710510307144032734203521694166617722763788838064242279317821030318803212518463607757680187873495991070543007607235685170128794186430105540374818901060509954205585615146691196451771408197903408, 414750030289554954491922469531751084670102169344950797650413978758070482430234678458408499945793118853713751796289053057971466102147390387791976241775994858954619126453231422786507587001385249416748247522526768812702530877623994557028510787035978296426631403671888981741040023352809619728173871352224484596592767195945700645378930478484717760279234813, -93993227551740970727612651909652854357037194682452660673735268394404596654770347425593802949108563449128423946788816677275300366092680763906580731774469831418933472764443684372939881351679751689700427949848535969426538039916849320235570311775910174736753707583527356300359146761751862714660267524988114949162955801514481146913249624504551035058060816, -231739790264268379836707417992465034606768376787605469705419425499075128555355552428386098645012127546914360659994762999000264078758103742495677692708095960236874831801735513230004325397161276696011406420835173444566783824366385213411614752941453020123486503720277109698117081748834686781917894871687883958766336290339628134812762747972839690893273, 65687265970178838763432061319685773077099195737389216430485996783568065477342594712929877078762195913503793151447643444831467494043328654701134851993216464532147830440867517463006273050463723764310436877083705027979502715163030315800576236012466325127771430452208441091464986648122000168387880200541181421827899484591506471851473869852011155524800, 106548390778978883788640678730207943523623315570276146696971923628617811416666412622168004659521079745244629166967044924089080159499871707651038970822754461882195724899178982108987296950825623440676315916134274690252997285034092291512426911592922189307354897446721809210316310781271081439851583855204934962272289641375015286790437688868017334192, -37785419862899566171529921339106610879103175386789876856275393135582824390318580449154536009721566949953038052250804830268226760254250664778638994552473710477819043082697015791026970771559933889077097315743160809373236364465906420396266849612019487173984290434757200041733808337744623095026072762284768024021372822914119869072870204129526346240, -39383993017480075791694922610729628794044620156917942060681586544981244380736704783022781510903953794883302714995566043647407317098731655144740193704695050003394059721485936677263223203307335229620800614681228335636692072103576665580313650271280610781749556291668232430259549993142610837534831087904344540818088416588423613339054052746478176, 17990777903461036802475667574350136475515872195589452004926645520228858604690300378874998969704601609172711012782314089163233057753895567864860472033400960776263247881652111628670028716775851564524704393477485875554499040977796214258948229632988748884588287611431442539723383387643262023889525187660779916336123464600987120887322728493443072, 10625728622999357116416687339012071180428984126659253944640134279283297325755702193390866135051427121435941916222894178002307113484213788107617950194883328999709117535686728961327477408983503183501385280135629970984134258865873013540323071750843321951727918394539540610375688701328177244710604801538458462005749681687816699345774301192704, -6272713177727674443570149370982278132129440572795679058527603160437793897435100060334186675286200253906505695804124549777685498191993412596545733245538527736124149375779251221208614647346267578410280869390672445455838453698042767772263062692372985785226306318443313208326001546773253979066366123184634669788177325709703973752159573037056, -1755304302291627920304798115211133810762600758883741733700492383465361063965915481077409185329027163872648864031289785011599182153756555965338610923248345297444200222586422916631736522378519025372436347591163421439375991739117993838270808498546497227116895580442891148401200250012621209610926535240688945582433411697906336743857273088, 1449591993472972738388401131836420559494474066294538534638570361251443516471378792981524820938388863215636343996645183080459935569529043560579447836316527278052933185251211074957129721155256669352183037885531300291272894914399879153198317652039654523261073215299804908346659707583850460658724891329967480483065778907448711663585443840]

private def qRoots_dim24_tight : List (ℤ × ℤ) :=
  [(1, 25), (1, 38), (2, 101), (2, 129), (1, 79), (1, 96), (1, 118)]

private def qSosSq_dim24_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(11, 540977146034384517391921946368332619868645219552225422526769687834562167594046195275798884656946822692151187580980869535206001842533552354682621698767348488163602512154719102745083489053064993978564112982293920860033008901874214299954453516334367466806018700690408253568929442704068394337681669371204399932912161606370263081056102833607017797582144148729511045717218263532674223556872814167883046558173719851130669196260670371220490417802311676151784226781868613775361614154277619847729775789477944545579852370671993001006989167990592403367770438915566932463284103715609755214718848608983275376715167976945092770940642347266557521846612237387659994995091743851523917930527936972404307923067015364547533439712683211848293248261137659742672198360915222937511685351986681319675556647000079041462689131297475181661116623325922577658635445619597148408606063288968506312674942595157515233393180064864969368914269350054480184190967762291187336710157463766734173150500534479646386763603018122865922214035040152834845529885297729431220990204425101872290322450088274773970550872153857939503123306437711542926017363541625226854021631547982702997982483150105084951117716286126632204267640116727912057468971010093444896285602208957773020787221014624721047415630071408802366730078438660749144021714428227182013938362007016702477991523706549308992455007993476818778379109266221721608595839092794679488070839883920014288638964103259410633847290684770191074664026496167204814329023239201536529037302565723488307913401306357429759383060754473629766738702235583153228757602549685175419754431528963627089049123654073371003270436007478773857249049320098516592840302660277973078684265865076584477625912585742921815176281814382388999885225816807797088613559468102033278613506091983289779217670493326904386233327629479446766774690045003825810112765341181651818980679168874228540272031358259887516287810897370806803000327983143964675919202812038703236359207310562023334128484250355222606062145027078226906313965287931439087849858243239770053611098461440383802137338191471548928392919114097953307399860715532552958669432367087526652577522990882677281919159198888572129527303419889199166654271523717453101928663264398113519339324868889240772870952491408901541644757054769314707121794479862916338177710509704623383959288607757276360983320930666097413828429680594788003678921260931254808754427167399452321690658840019033386884122737324224745873634512941307514150725001923748584409644272510937009082471572117533098798638219339625064686775316976268390106119976201851599686726937946881255086430969115631424513601785616372802148399813831405930843987635867678141386181966178131793934446848225029243890084535927927440842105395280886247783668623959998612890404715880861639326913651598664823221091783651259497500201165779114932988966460225155522762759467756076266727412747137431191989790569231837815572924640306741627427982811315786970879581603858390960134631253724700598816179240186154183302056288755237873248758372344857278290605012361964706874502, 11324937449007599518659383842472035621050578642926082301863830947276902472432646820168162663581162993872158937473790492816093246636945652817026936221222869359788540509775086523102575946525442729313929983480713283525569491518749055884361856656559800962977134494529725846458278965498831723896288213515370941273951397714443059871761280, 482504030289145851347384739021368987532415712217285072825548448158541470498288023795021461500600358101508209999021426420977475664039828965054735270210299361929260108530031848488400910544609684574046138788967940023071481111518390010573943325272958895238465022131353529099689905027562734003686786745929520727187339218451555142519666233), (9, 1540392858468450722705295088007241905547875114130392709870058477944612621669455205567834671216097104267811954081971367165926607849004438103790040647284686783734990713277039834452511751112212737107720837680077597644467715492904323439354264969090199818699937616684697776767403995305505996601939646594855822717619510631332123623100264536409186640954185088592996156260553101983461385165439755763123862383696403474099226676626102482630740006043134190651292488876284177115863194217421452356736067712134667816931077749082724375961350232437440036936125678611982556195889191793415092212290280912561364369449193302656309034070594199833428091352436854953489966837152096795702962145809500157565173667028248992313620131707518181354578309024235830185225893319664998258223340571522106869242168549100034120711958900282264272792197992936677425728914568494269307709039514761584773400042581619087149273315949061042199367950187362519274719098049029833244044164570620346200506714965033518433974320019862373152827876688544289643379617990749159745662432063813242398445410159572665985293103288467514271363345348735963148218221202660917711948663026157343075896425461709584577087493121599078031079591684443393075967828461672372709212674421925825338194129923534760892964911586631322685362128111118185903096393655739982078534961357607570042808691599570294767454711164980657284243425883234908067241574911470280274832978983343141486223377817949078653878289946253119026343212338988513315341569308822934553773990235507906178782107595169981449416962668451448571928346560231638118052805133280550138306394666155080422955074819928860621407738542773259008739218622309383271553582422540452900344398393129324051426095044733576651947611562372393376146938842157790474761274427857640128515233127655419385551559486695649175636614526862880516833854218015683658816450847983901509430346649183190588528588879534111178774410978572709665806546071343191868895528517761816568238539680572825572254147454368695612610643263968296230001131338316545899068800975127617725210488635583878265876757195654708369178680277208203259529997597688750573290312251754906264206319318967223994842264600006059342764446333457606581436742261949405692280241738217485874304454036173889912952643353275911452584093710814619268248434153969479553021350601538157135024881161027875767523591823037524382620481408309701573379131802, 351194270383891449865855704760090417255946978001744602959584248433512475023757717218257978636142576264606856326909543694522444705300682078613352083987616419857257600438170445225155172588248543576069518553598558137716694898860888808579833707472145601229803109780305222545276604711196405072148909067634880349120327910040250788162870731258103015737783628118791179765741479325177710161423328724372299398029882846737921851302385177687198990900785004430235297003825712332655733075708211340772282190368686023409486014786522068864466243276796191048796636080952670632560260310150301936577126536034199552207280807833252791725246707655914968592588756091837042036784586560406351, 8679481739577698590892047070083138026247431296837735244389131456212564748598642851600917623289277792277597222971652670524278548290655407316057635377819397225968227459817389200647286266454118506827314978607024061054560719541467586977172241130173817855161683612829931523262754168512333642303703091899447226444911753982594090776107464105941832328513909274708632951522794206494624032716025214105205046514937529347493513096343165314243954777537888267282478994431182769735762356565339820812706767286430617628221740540719751268954527407488743704621631554336851933656658985011306702656582846555950815143296939445610840725272685749021442508571839499809134826321634918628921280), (7, 11190992525222737955978466723266577590768769138986877165027514329280366885379222408912996224664478972588502445914717235950311385235650251581961223004067642048016209143207345650709603155591699654417964552046428641949215822533149224985320405261022006855449699757645667878351001880182242290479862165132773860260894217842573626638296583153924962265926439068141970431325813133624761642187583470372938575255056887287481405070893585334110825316388993478774898148966956764895553910774366242743665896895629144030275945628788233395771188313148937049787645952563466373430838653836738691906429975702301762647527829717327096100547192772771238144983348457636358059805526491160411016402750186476192258321524538314287755217383893053668517847308295819783699455919940865505393446314656233348721809217111953431496148965135614111386461965028287385164953774747730225320337977569957871949859510599906624084372100905591512339893888439982125611886541988639714532583390197615357107184211766542704211209748326695578624015489183820944910451426038015103043139148349131917401946883238659849066312632589215750927010239214329313687896146696726240602645527314216447870709966790909467812043955142163804832690440636555247736178331124500890453125424371003995069486514269501904670556780813273955172985664306110077321257668090055883843558548906364110602437269211491676124936972024136878073401232129394329600714649481359523754986724621523312041026015578353327063988692736658212944518499598586049690934210294011385164365471712441714651638191321293016920975046444378912497030075492578467234133951493015523312226763166949599728525647378922481385933780338392551175447978770000896378419314713639710780315076825198243, 97426863221332160465063467615716897728568944472827397223797497924412208737802520699027033922614357638603224661663880989426543562507642545762643834764811783927733039112230711413223157311875946600601358486511393043852458641059481686802754411538158822013341999948309561756680124952227927766407407946793944038203142876998871596642697692077237991150801926481405814899173211316370471021199523549626560708969636762280775392908419800504763392131048403576811483392573632186165157800657962181269596775285706900470437552323671213166697138707530190548386835327871368877305200309082831711231157640691989733396072024760121602536263503766485641821086336874204597938056641842428042302711730854102347844863228971797491516204986667789088698658591054981666081188573803852337909404749968963211123565691626869410306722387200565601326088267563304015770901398705263909092279325014319555378063733884692993663894530252420078855127367297892313371994848818495773760855091924700182888492447081986437278783913827218418543200368575120, 1407691381319294877834783476404219147421761889048441010086795295515624439946532275961622547324354887117944250205191204730375536144830466790433248024391370087526012013429663628617375724242663987335832736109988727871275384794235151765346202238833232884720089815637917181280185224360372737360151242371144594282195721546625057923034071828947847007408800950549882947974982567165611139574663447541517300490324826024917850477048018611578556968862142555094944525567635320492425448047591947723710496188553737018477284923160385136061589960220271689075463511069906602128495951269097757308975036461703189219729120254809626843026251656081743162778879040868961263351210914390329326674946753541026677373380923863959566139393941993492906108880903936331838059792114617151676477070504709501470262939082004833342168880278256441794362157300751552274778922892288026222918255509670524372366044312790824521050949619071381936224665401255454837710833886762342562929007962384334718100578096743542897641240154327376097483480272834807), (5, 690495337595040415685344856720665027721388906196819312408951734848974441568858419241594829141629520802472227684868773996319026409907663403016183365076154025842267128589087991292335874797092762928828048837208059089971182247398302839130863841076366794420503817188791078796380468463973841065821502849934058030861426519818610252339942821139911548905706251946937302704663674198905542743511609693292734186751735173450670737010260976253532034886866240886583774507164680085575277714138804386996225131526483680752274270660461443594217270924363548687567329210260713001266510409189987632109504372446698408903042509793423216045799841422331847591577599886154121082988081604953796128715217167082961683495317489935860388816844410758988307046552993685171745285944904570278866904184012688281371782320520667764546910363740351741531866422962463158158787967742721489222495490712902850622086115761353864228739656532821145159694895753487447244919428497237663437124330161929351838561475700809654130292874242768553453, 5691873993611469272832595257144538367532258112688904416105580388666371466313525250527034987952976849881829151533517608147660590195893034248581031874234533350388564279843645270809734222438400549820553913132879012950910581076898880212931852138174701038107447119858289703872160391471395517487638801465017039708353793163534022830608591446689025045810021873441489344333927750153005697761667127583764902929295466443804222894046671302259529929233230508497795743157956531176436967326069594164391145077022120344135504345115229354282158143880919263798960070552586986855085789493625968623535837473586462922990499414182216069547796539405240114134210621277744856823428748152971564899561221177664751161974485930026728474410694350557536875483648215096660857483314092903949053272297248841150332479289215994781231727367040433215645954473839386553409463500651327514361337927645183275319190597790849427555142249341836415444728350788698577659069680123312741161907546210111104749482529340830355356372902214795475704247478449906877826877932684698558065741550960136572757778278551738854940660769914815932003956768593570703276201025646213858082225642276188265123963309745657791377579076805476599766325673135576659331287789138772769095721069044814858192920500879771672864081012047914259354334969086410266736533722259164414101402225106139871748312680415501551813805357281, 26306698499212664188486582325499047125168911421210913099922185619417136698470753505354661381220587535193904289818049670667876928121350062617945463970676477038463673282595507431846532914973108650637255890451727820167109175176562312322564552208459174706243699607995506149759757313726073631717018722055307772300806961133000755400219280516775599857509164827871792231452046241943996200132434063415141972574318508661062547156317352513236602117190496100736442430362020357766032779863632273991544561452346382579832361324479423821618587045369269232072938271043104194445611953380032838111913806344912684171670899424380888505126073743084168567303349587339061478571326989800579645682984656427058731612975938831841228809572649559312301112234136768915854943846237904512565963756454306718471602724249836014574235915088508257205370958986366774231105920044763731955673315197352421451102505781151593931085397274003248357924184061907927949099811549471012722523369930383535581857200334797811542304429963855176314874549974024539153282325330111811460044655324669001595294276502911382304791137853039336978839937762629379792747161484160812910890555113768145933041983308746885141060780766525922121303398045637165209389993506045834783949825585039210384744894505976113168207004795050033009420121524011052947546573110006720075579464958721090123367283601226555639133428850320)]

private def qSosRem_dim24_tight : List ℤ :=
  [17030571247073686356595955816079331349867288913581721360705380146121692368960025868977151090824285263883491962548026068161974463812737923624686373800347623062997133429822021108947802437883710549246032701870245424163097669248005807524443010325214450943575673937024695404938623100624057654069072424721518081506871615634208316623838330005253909685356942569885089664028466677344630236033896669965242174045636772122592614808920029065024924507407349012217425054819942513969348541167100031513770219118480048342348417334461288777504207081670620558857885451540585067722118112345675032135942033534700273931883646526383438798063747226249156006300686484041672749973195538969529763849724119659851333902419346766633522172273024215798314588651879374963901212634097394163960676112367948079301912306126135245795220817633743699028428176942760354659346385412988710136378532547999826743587035148485752063446420796551448181319779308247655861547948521358877641994216049159341977775709113683222869065282623487129963714574603169600428676453407678414104510869729906812270147452303993558050402705117509437996156509244999516154787387189098885398616127436191101230248227095990632111411342440601900863880923554188389209963460724726235572708888698638702577546470518586796287402532764833424524007627330389075964341586037601834120473595713770380354534137656349401327975152528581614327430400881337815976920996163740171580439363778722732129242110795020636793807875007439818890214267081939924357319298449300866592245485987532949579307036297347832838936347088583582743031734487066312574401514280197303197443136349979965125229287028023497640823276744555758908833015806177210741406851959715877078339169848871093217509811386248388572377417658877635531577711920866094878255919811017440003443428614563747227958684105553163480717173887151550355069574368089155762401959779249135935401091932587530436368498889917628914483695457009954018931829284764876091112818378340628035837122258928079606766215986777731055927974956124019498621863057901850551270109830892105144368861671483402165230972430153693147764839213643641056749763729782983181092148303105210193556228448333837116596433512455616255577072568062886108482741617880245329845784197598879864603993076835763993512971690085523638856415499924433868716368129765057561150149728497068102643730327554236820586218821521334723586908171441716571287972527934228838547245131432919192100847118997319860478957822621603019912945585634933895897955370037888557366566306300353987580869100760782956968796037788437220065370975309020758913461234146224817552433326405513021337237500023161843127929709421518771738402904250656097832330648552185175233648251031791983312715356334768892125930213459541936610176989422341590524462006145735847123925536494190445919083064471647558204858432668071859943968122062701060390013203017828025205190235158099309959840902484734000397502140024461122311084824720396850158392155950221872029099957506729466650733355185801397766032336003059578607849755967493232341593131641486027519800467575478361520100748450067164249344541974291649641615362055220466058355558376550144018451109157906780642710041615221046592936520061952258597669336313541728486686373099108122963036691905561447014311369350185724058985606826221797886558686323259885910628964380345319152772601052842090245969803196907784627178749203716575945554359131053067674297233639391256958626878915067737487509842123180949183136313130115558511141192866148919660667237191462216580735037628040682165985098158803392376086173107550660801076824271256910169162215397141947862542394754735710319811437161081981396700620119685790600235427401871588946364113304957623064987591078427378375642703976087508078090874563051925357094802862080, 9701714811892616576338118594780328434134932530064656818444280656153716823632622151650853433506181758527800564540778452332187104668291938722188198293434816865371989466933917386262964883507733365776966257170216639030223458216203534125779943914600415936607963117072097671811892980217887922639840044318302024084905695045999189747071627976931532719152145218726390977121524334218166060742977980686681325031784620984127219813301986354577626203078710433405034963837811295657124467724112050214317253052628242169764066761658066666066158824890711770358821473850924565431417896702021272601090750726939045030489853957919671623820258183286748491161345414778419966747358302894748061090285834200411550578248725881291941195534533044346834292903747646728699144076907690576390842517764155596492416309580252023621631148303941746237674807318585337735415602384623518777897779193130024484333742283315663446059135164166025618187098880666113908126862659011317976390027256544882036030389754005159941249240473682039262029595289804985406795408790311869339024064413923952847587973612371718591406048537191545216419157447762631635313982504386535947974233276236161460277051700982308643236181289993890908914090640063037318776726941846704143958169812869964389030970756833005157400467348608309511915020311757147273891095758292284156651603293466115136351405951613411053648886978248635201346848667179219388979865313726545646728121666062425648454736886137440276268621461015054153375447495588780243695187079192116243802948466984518545802170883235218691852333107783512888860971267098220562714317650977281660276020694261621191515144636728770798126935947169303913910164014198561790455865872019237246686977133530942029382219976483544503534964541189657032934702998306487869899547987289196286905744172916368165353928980778617804306396559793662449493877371777603314640268172671134649586236904409793456277342183902974336176105574632198797668065981602757014665288079104104000977518897743932093033382142377563194049801799498240148782081712548600612456548469056490757456375291332399549576184700228708606023849649758711098386489457647982247485127502157580396345422399069074977545723010055580070177302092211624621399371098488076697290307349228950736537392432933849864108253630084857109119300125710460639085378010199162975590553785019625810270782549249576475707229832302284995902639354820083295728065372217348135547530456291893438729850430078824152043841703949740813434328069814724988532016407788442536216347341936681118765681681431896549147908191151632097033242694428528328136179811490242549251771108048598542138946225199015367028286446282693726059692025017516859999373067272397424880956655953569931955206519400349572711724094679496540662309253873735949400427016095399294646693531145579694803986895598255875169869370671041466682965300575016559534038957540228256274709394629247155697202489983155604216302933318789015750390789285425013282180701949616845266985832320535727172537412038561987405889789737401246753299566057206636919451536998923345046863868533554339784188548470677499523208102229343944684558889005471739479046125674938067763361471595766155703200896596026850095725901495054519661313365385612017027029809302405735060932882043880917950831700033767717715962143076142936543358406233499307529003567940662735440837552429829397774751157218976549808908776219967087341520820780901540888585261437511776730770125234261774637335972666534586824272968364218425694962906418327530975241235566208758547811783277129868543208304764694636871517657480161552685761633403146111217084268763922995542320141543793615145763450103926828198133674627031829208845110156182007333619442365991672064978675880969580298734250364812527835744276199624116454389308897280, 1958060198864506337462943364331253777078901511238700566603438469714466349290172519411358377367475108612254518335139607470501581773476280428647593787715902883514520179223370181996589358331983940996474689669521786097409354746541916633816348964495618604478267631837847110725217564832538852742496477907804251577969720038182817386549938102123407800798097054806693143348151177025785922918194552533998081554037094180522382451643463381970650240737292325967075467385436835823482580967635737666617751179788372062911356476791899507491462582295438309890042617181650975277901251769300139450823811885435938261605924255135258848837745350544717558198523503421491657210834985279737974392571591198057579726099076586742705856507198982579357814379476260099010547883150953381949252241358455300075682119571176234864654320748464531164731992068086600658935454446876410813155925910053716240725480080325794737089062367923821535393598882597032696572707074028997754409876482336716590141548403807036520353681666723040666163176795949497852514363529560004036108745122828451705382532488126627931364385518401532267094959873019862900548559383514495511934476396332288400856333828018678129870122018378860229089073023223755021641383068056272840074390203302942341794359029311324421111855368286925846989926638732085533764038207445408691317249338435418704707474441843109186626476419319384983793392860534326450650053507013563714275217110293417227858712672638834729794832122739437104789383247925828938367223619846536761777135450063864422642502391318566006832016076041073044098857486208146382868351243551187236804775085795128308694923342203356545577210328568906395106972920662729439411577387451401710377948910669691120952944664801745021436692167159650141675505479508156267074661554235028993729790503374697947065459261270488246331040952272885537734466868474077428512876286899004073869445942430675943233886243983710192659391744890498371360850608121417756394911897715520339291773867100400433205910826481787069526248628183848211793653797288782504216156341624686467058971072270748253074652430943858237140451117761885473818005436340023762319894826234013331297563342119586210900980304819139417532612897602624652952594816034246151930182159745645712603267688862187507849163744045473656548366904283373490579736845358132126282929712189844970742590141125233184274382241616480960167089284341688095795475251858243542347016216446709851303494227320783528094875821981288771227017228249751343568462393941586396734818229120983526236522087814988126106125474218420308912909917822475950836953185450448712702093242467554730332083542175612969983829751871435697566075289904987338541449283848018094151992437607060696341552362773953326172292860569272916233580665994178885102355506678273180633000910759993422729475783089567177907626285300185971024227109561386193043578306243494730340050128814856345114512370542793107406776320542403400286638512285898529538691398047061455519387804631045685195295077217034159767805009514947016461553625143374291036759228893862446133365327066005365619332327740559212529601904420114650316760738980616111219430864250742023554030084678534288547829525174840469812062777542477390377098323330535246600118343374429340106475294309386558595559576848072185233573484331181479556311043764936082531786796311961829535460391194411853106177156035552000083248335412309553512584087919507572611890841919052708133956481476660104358645239226326329941071807280420197363804938567429643704502276026803848956956105160957334494452185728793160464359427237913082888737852354688760966253842737500589791800277415047775919453803416892648118638174120068481802169648583985515950607345942426450157343577441786171350322208505869314976841816824694125623961587043840, 311177908376006463581017592042628211859838048573055224680009871162081997068430778391419817615365869615005431794311590236154406104156988452342929861722348950973586348365729192418428367086777411607802278253606708293610657623335109503859691732975456611596532324386410108458193191281678408404502700002823577189915119106877073571586780490891448902684473043845866575724669662871220991338920508313029417710432734426342802876500394295871132075521873232447940891073323390687642608270115557289153415560919571942602756574174057783261680686778380601869573652389981901416183264452284546017906173817872259281656912757416691059040184546617877910921065816846143230190813115142662168295481142898361461444855343635427437417204333689475634733536688811718385584995138578891132794830858533510515783202441587372813775589499587549450571501858313756616648680264230148860987423936972123039888033982863056604883694089123913293102015640605716364616861872946747108606018201287259251760892078472621673247942991459796569780491878935567841408247577265847352886156819960231498665178565317538758846489229736978337117507734478857359927828489877122194766617561081918465011877852387714241279787282516125255948767098503810949180422959339041918568043965478100598151740356004581122172650075639791721452312698614649769978669014798711179491645617725695616280975284222466137670628091806193278014302883321568766209798633719271966321821936639978061636098036873690475545654649737277239056824445028149939463079419803314338948190355082570740117962288125591746495810228085144480829681240566118171525911174846097594352339229131063673630579727593132775207265507507389855308151798605159070473974000462003663070930227772094774561588806638712456413636557960472536582047289935370570324895798505858915716248951552077839405063417259520539370752337581386687816704945954922766535947977809478714775377391494768522562313085462883546619144956930704152915652418599492841999665169366523353881767194479936714267146588018507124191719416175256238643515152141112511466657509903847878026104757020361524613796003170707632226587217551486018193801856634140649790718571248887231886021220353930569173557145773056156987371751506302861138115573371629332345229078344973501485754537527845067297517482708842759931565829843831454169359287047684303124847761343608562229162741506420131401496231066730947087633328542335660200592177886926100736115934962794936714302037950672301303274753729730111177157017622697903917568407227221922308782142836198462975635143944817427618422865928689861837988905493388254331705330358598084239339044140411346958662965813485525328389159761043222572211057213067362581590858894015855232961791664388052579375588663497832070123755912052799267941446067742364787052490029797366856874897452674893646396615539546000960757705350918801557218970633076244620119161270413963966433986812248690099600664967098875976115636206378402236308322861845807664794634727080031026019559205674116642706107698448722378156990425674194848759088227988204917303500385139409140236925199063304064089409209138484635271247330874559560194468585590253933209946604101840209031671650587622047692004214553368224589144505658109995009455885071076653088460600354654801750864973400602118419803188296091815202910047275190093824002078285218668308886487629905305562243292149884683627638661157594318039448079507410673256241314377496570563185409833301595275631270770619643764596385401677976791455855688945243502194873694079849333334949857282727639846734980141301207822770986367908379714463096457567199256900319003375623896318796781711449882808626625691989360351307551236654675911830496712675380916421353210700039492811575251909304747445714722755318708829175317341260846951542054987490897920, 16993460523149753991800740434344238106760673966271654840445931356203076857004048554299463275877731778318012252733737114106534790169326999399216734513573182126510201414011450711551519858785030566212523365091734263569335577360350291767069402501565181902609997656072723355551240579173606514725328961573868504798294012069227931911136735121896722571618519920811166513047402997363388228478365110888854867010695375749452900700394710618991188196312700976945262707727352358821008439035452025425564235047372410289021043488775732199101642545406039644278675541790464981744353128370107881678329655172233920791656624028272587585592306066710862956385670469627870879276677793496938910336780762692865248353473385824467714771757883558834894493106581324594010465866147912221631451239891907614513178499361065803399993639032195382246656061348880443832058616440187182327325983300096583219389870578791006093226575306711741852542900119130614028543882990020268297690491960616665605068167982530805185073220674805520870025684367922096423354344050035520358867090039645603475061035555628413984655778766964988273499107232420577190895703613563307565368187913786927265065165533822071353733235214440307805084491329128564276230555136898695428295415456754544579773133278380975938639852170200785845075723515491807683803235686956728077335714799935585050658688080574542777521131257198315392311295440251231912547519549351412631219834511671528050062805238417592622702618822004477173360930172213243253278148156665989881697784066354193232528536050597042830786030529469302528282302963408884754502209130074462691162611073395809666123166413551872308165827780564705369704532851237765167551362413753796754036497122869270729144475161090114328471344449706787424232536168281705201272708727845179250014718679702480206327439767855234057302060603365528474488462391849976702892540636314846931694886415412116498194332956029504066550929690302817222807990518965983835665760972218159060109958338155679682284222820382929813650801883352458227217336519272994600913085071293661208084306622371682203274257446841556800093609580172141124490242975867901405041509482589347021984104883717629133991388751468753847115270663542444683596600184620113533186806388500492832668909601033007011756257955957913427206111630507011074868282941076607283883799669491702774532217978666341885333295993109315333504927402438927881783213276372482062686341738833882185441772871409350505954847392866748965443088753508899890069885239647167939021597294815235455221144635111120746656005235912640607740840745713414095701902239438924788823284905526786948146190562777752094819448651630222869590309557709985653251331518136370174094489368232878276324981639511929923870254231502535779595580463438824178514431117417493002319674219051695023974603201498026390371208178998695976524277665171760133042690273142033541094517888188050165627061288389913105684092392138048371667185858338498124835825834378057406457194944573773592999391438327202526839830442391630527055068515876764269265588832098977970255124571479169737812559291917216850209763043849630001261595660861665315416703791909004626260143012832039932955981398032033627936213410490743542904778592801574206221346371780106652408687467318515771325727044749695318842991368770263248812457108725476583883998875685740195195410153415543499631537712086288776996790783165176351755105755256188261801215228113001978265750904978156655354409405448702805327391990555871778137840665066437237730877964193352575355148998793317635848307507920893520558738246208631176037815855671929332698292553449311346097471530961056909323710078286896540918412590320306806262705597150227249928128650120789750882689770018300836382685456932319825874900359747961531822013317120, 3603385799343767621564220140279090221527621835547705166459310431552608925998249057267207423851550351054269944009447706078108388279104304902395021456203872262018372400763256307827501856080087801219442258838769441278849423388229895613664541057419808807049014437849368470613869517328918932927094045016360495066581053326975130725636263945150478056535843032128248368114545467817784039919155801254180017285380331015754458568352971104778172077140381514726166683298826626741237462735624309505463471448696835007319981478154421917761654826624754468290473236799355424094628595463034324702730264776362605616297991580335700304472519508197276211397866107565475466701667197719535996813365330727462864728458511946526058258227763540968595898596157046286151048166023317534021662406232479809894146572774619569037275006851344150279636555518670975413376510494873726620786506260941209858367862432632369919373235259174908675726035273235753737169401303759628963215876195798325517357861203655199423178794035867999855664702140517971828449324370958222699204207107494246078944182831540919192149321032210440168932698176763788226464032908857105713059690259521056876530395099776293617473777457358371857583599110640138162565630689974042294326632825734148041019116644097729467371600570840457788137918411304739613233321868570088616818845884381557989211500162163414734709468181807254196960092134535282541997224339882485978386665956456237310979182381548077777414727965945487378685257458891514031864462138926451404629998317066350150601857325943267161305620619461536873050832461606330380839478073991467707657260937095496043073910371685671943307266292676779272397025261592344167095458286964080683110025498344601475043254911077323214401077871301440246677093632941213811969894820653778042017523503664575745564689406151151607235020475731524330702715038125886560969094780846542497217273457668502249347997177331384047766135255050614027579211536294393019427703410688920339313799785503080766255668887848396401195463232860046297756096930017277419644822805351561519866754514774116833061033273236770327520582396787161512181600662026109958096834018355216970914681855892485482138644753411002702649826654482571117843258896848669103348311177567398595382942802444987775081401370172514482887570984953210300996335062483099540223385870398551314278399830260216099627156620976373395867251308055130354219927582704002071303854496830829509790775288704127202683389961432307643053154428905889324711918512399262416814361749467330183555664888421278060777736754341733155775858529430756453664079342433522507523365315746991605124889191246323314751934753682399650607031516829704526033698877983671096155716352476172510622119990560502962912899892023825711625671102549452136193537211455799331988975662355661769500318579734181131665501080870954863005024438730603437109128547829254887585726058496933478788695951258543605079526751866100964081830642244246498568248639194868709030175268017615217659599759776155889200301340511522910574275258773186024046259039151690529146977279895342694513946660225238061781190303549317634099517039646691289016615348233901124445162617109426833837092767216752296746648475397114025019285117682504247641217715636030184922417634639427452575562990641908428078425848294313574146645373778071276004317997905217037670894040717159934146195333222512105221308702546879544849584379926535052135179285297094340510207911488304677866066213497087863551270985570091156628368601967059876463944186614811719678795146515961127164303081557088171821917622388468064502478610908217296804365847077351778940036142616996671065575225412429889544262886726191467410925740024867766789120611345146961251977680128967154680777111572715616773472171743200490711749074560, 0, 0, 0, 0, 0, 0, 0, 0]

private def pShiftRoots_dim24_tight : List (ℤ × ℤ) :=
  [(500, -6411), (1000, -25322), (1000, -39322), (500, -26911), (500, -35411), (500, -46411)]

private def pShiftRem_dim24_tight : List ℤ :=
  [2567797046568634115256615863971181592205362691768756668325800912928970935726096728948213811390176466630396422554820044305250442052460301546288852788757970861533594201195827508747774360010713832600690312344970184460366808887514606598149710023899337267400809159571563090696949174911306322318886034454226340093349266242809992374555284348572507689831954449092161099295054610382907081252477760, 181380459550891347387982381325569308862597441307594148657422733322512636717202183792340759208426997910893562288947341680081936661635686796493573171779723057203343072867921345624049645997017020610951419133472005293633309372774274091502715259164369952457057072793739187401600358435619133212830761823130539388833196068217825654936218023855332882970535034473466553575281108538215749503354820800000, 65164193130656959716170164266535065140020177963981322890376962862615281265772303410711295962165072146221846039470522074300215809536355700257454300431813079921534353150474771603916175602431483982501541156884749403992116231861587594799509424017950610495808446185249949038554617479559500587094187364938105003435755797065950990225411573080659251893383147804176989586871393441944406762073200000000, 11465585403400400592189399283707771963430746232402491132140338872288784540323619660834233180270511440285863262518266555423747454033088053320052049060750890145586643323197094785410400007335217187044849290380819621932135533361713682704522936763221512579625639400956658919095905795469337625371487906383215043185807683190524681753157791476514225945111959792597135688485664599250156578400000000000, 1312531973748586359156461453738257213641156740502067260423978003846713026150203129966416865563404508803591223530278824061896622316189239002587943174654256764648130596301767255006588559122920939582693000733910914452030617048025279093655381970574099671958362367065234804995520859943552200734126173625458907700157104246612706223034432017153302106260885937535749541030283158333746900000000000000, 109515626367869047032451398524501222488939455204552086279078001750324990347962061839138154464215685016653662932997752590357475572914318034247111041230908847218108488271725837971026594876444188624332357191846667005284532737084099902803612361268984227941436036015259014023831953691056641530604681570467089127976524241745802968031458454665124769947364887210165649927430962545460000000000000000, 7067727697634918935999941504559206564010173004101278419948820452329035631769612418948315260712339049220284911222187606359682897759472718044089487398977158857989467808355932859816211664807018065802876883578976093806517343682784148306088218159484781467864175062300056761527222806888362583603239401297386344375369939292554994166239746139783211519285194110429552115303549575000000000000000000, 365052745543785262560374579659777247401953767319469579430579264305194037819105004230192529003622514417131019442196417984165211921541327700054471239206952853571595490662851590108441182867084407053206244438035917896074049596191934284158707986899233366609832727238342147409147906282223887986386935140921973587798977846914402769272341588663452243366259946782654734740300000000000000000000000, 15382120649470102459504606606119865037096344139808428944149233588796173159091149754767040453626637410851858781032901544046048044918624725323150151168626230001757562587522769693430194789241014969031736058282686356638270621897561467368132286324686050337111130276133670451795050656037465508537674967966557596709962373647804541302074168809032337407002275791170913943750000000000000000000000, 532881960232424033095635873717426288893098185135179731452412465538368486257718677647003604000051103744461576002485786177640948212799266387099472996145407786201329868124340390788436301513260840616278232137171800504088667039025170923081575626141560117345536378085573375499719639859007749074130406147337855793443213057687085049691230925546955384327869763994131250000000000000000000000000, 15127124779119100424090189031397184438459904681308701338977434672135036755665543027516393929351788908998023934093532554510744097642803927872239140940847829647252796740159919829555296228867184040963104007179432234529799497232198555146273278485288090378393308560198290548242905307353176369939259493149096204235519558259721081249342836436600432659649984352812500000000000000000000000000, 346103617170160102670125790645872813801805745316621894985821088596147808971988182014008985731887813650634825799748785364062469200700616705078395612122797662275866709740174955480447360659300512762503654616702729193822163911860576582745420389008728579941269510413840668536726218014199904447831779499984244688352004004599429110749821563785337903353059375000000000000000000000000000000, 6164904019251878542364715708292288054041766605574357928921586942080184633476988292288901922519338751533830844079218245989318928664651391416179470963332137859226340824789144072383453299746164107077028194189892898634643833914224969420717881170268278646370609946955992685822407802762187803313795642444075379155981660214823851838112391466277797633984375000000000000000000000000000000, 80251228477586668197786787189940618802071827993989455275700585391032653159466194929803245603944912549333171849269433593154353714284216216886701784140751627024798994349393943850884026268279836297770810198886124080660847045022228096675830991342303073076861178524271861821527355339852893274811310407775811729819990294754956863093237548937285546875000000000000000000000000000000000, 677065630630208769003689769572814429364740555749652760446702828044137196965306827482005238158009035994771493541133540241674941410791203690284219103238099188119130000062463809111472197868881057064855341318432951666667637435018418401905259839574907522030148708252995210962737600702227521816868630992152910070211547390128963294619984385644531250000000000000000000000000000000000, 2764877306886620976235201133416024321545551426495625561978474352362525017683751665080117837788369871550820053094187132035179015292223059769781966850884489589792124147894308233179339830694688166336408687373221016485734739140319593721768031410292920156976839476203546349232978263061238213841867239627776108709460790457627700164004218750000000000000000000000000000000000000000]

private theorem dual_eq_dim24_tight :
    polyTrim (polyScale 765816542522756778574144647939031108576304308982162265882004771033523209441811789135598513041580099262658853809649317652786318920018482909339388857688796385179011290171883761318353542207865345296799017031160279573917865186861185294273857938687116383913122293006144812086663968282830286660583350184697797819932044652102570211982434607471947716847899958361553847517104018895710848832105309690002981562382191285463568677577951770574831405414307466932756574347004126828166444879410599229398432145217540990587051786845634554272476533429103067980953008915387577691886809000711174914326422943862442891752680984074535039712418191118786104425215555843299488709013949788493607034542493736667507354502935644301983916676778162092277787963679624139995938764878842264699041769549418540654218128662576409471817057397432972895686412124734341154692150099193896950865934597645928481422729761660256780425979443970306988738045813625507301641883582710346070503389691481753416512388078236483442997846933453472040620288401544190298295467479589294116390286180582257859553383649742988399871346824350240771648623326156936178703282635374994233388882602266774080377646822740913148558890780954012737025629224565350593093497178481880749373676471072017166252253683375696571159272821300329081258024083148481630272271284808427814557132769951910476482515932967387322399278065608793583679834607827738117836180010354330693616703457298891515882202824301170960611878747675394850070870359011884571491170480287064932146351125417982772344695452096402309666219303781240147052294919226738785036075445394224172676069166605798949464259253301521683034849105736909669859780136279139190931859783129376212185180062583936787557091623001497604910933972784475472037278973172564931537858705004884913103929726285373152619041661434753786218446542852729458157570164425009728749728328720324809955603778475420440606651714670593255528694717030360781410583771978235079225826576413863913855069642123257659292473468800282074326117150312575175108243866158815498978923921775837607037584210295207859611471784250945680484128227537869742224263287496179234714552472057007367881666641992564325130680070145635748219216288546938740952720661177608191197124049039728568001434529677250217787778735051633479449644801937222572665883489370711193174679851622737842389739633040043063972797262674518190911299511181562400107717737503726173756253608449923336855125581877371285483810993786616590928659952751629810453240052884445033612682097428974401740880316749301346510078998167073026401750141697860157265703721875185578814572320972199900832410916110532251749416164230367861953122678889649444633958495400739292722839425614275079878929262143466935647337406635872541551825688248553963135635025081734388461896672873336279785745798183070189468630352073846752023752791581266514371326453325668466993166631927637455250386769769350974046030445821587924178573459574760301298494446464110102688649861885928928878767673049213920240890234960259724462196143927668545211336637843707564745388082564578215847265214992045211219832807254309742039858320955389991612120033737019075689102526673800116552088783200287700254917968310409583569103356268817915605419074257156237020231666450272678842854969862769081127357466820644241182121198296430182737532175195699811065626307386735332723849882629600266491225681726660511487030569979214270169832860320 (dualComboZ 11 coeffsZ_dim24_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim24_tight) (sosPolyZ qSosSq_dim24_tight qSosRem_dim24_tight)) := by
  decide

private theorem dual_nonneg_check_dim24_tight :
    qSosSq_dim24_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim24_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim24_tight :
    polyTrim (polyScale 1 (polyShiftRat 12589 500 (primalComboZ 11 coeffsZ_dim24_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim24_tight) pShiftRem_dim24_tight)) := by
  decide

private theorem primal_nonneg_check_dim24_tight :
    pShiftRem_dim24_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim24_tight :
    (primalComboZ 11 coeffsZ_dim24_tight).headD 0 = 2728566320132587373613037566121827772383668351789959276789151603918952308135606527003326370396035861744479285789838942376135072657381720271439281461539210343932912429887613942144570312152066455376351899895907618478509654632589177407262836882836896887955326637127364887657985348260541197470265416988272715616397640267121632362531736227371479220495905342012009221779619840000 ∧
      (dualComboZ 11 coeffsZ_dim24_tight).headD 0 = 2728566320132587373613037566121827772383668351789959276789151603918952308135606527003326370396035861744479285789838942376135072657381720271439281461539210343932912429887613942144570312152066455376351899895907618478509654632589177407262836882836896887955326637127364887657985348260541197470265416988272715616397640267121632362531736227371479220495905342012009221779619840000 := by
  decide

private theorem len_coeffs_dim24_tight : coeffsZ_dim24_tight.length = 28 := by decide

noncomputable def cohnElkiesWitness_dim24_tight : CohnElkiesWitness 24 :=
  mkIntLaguerreWitness (n := 24) (α := 11) (M := 27)
    (by norm_num) coeffsZ_dim24_tight len_coeffs_dim24_tight
    12589 500 (by norm_num) (by norm_num)
    765816542522756778574144647939031108576304308982162265882004771033523209441811789135598513041580099262658853809649317652786318920018482909339388857688796385179011290171883761318353542207865345296799017031160279573917865186861185294273857938687116383913122293006144812086663968282830286660583350184697797819932044652102570211982434607471947716847899958361553847517104018895710848832105309690002981562382191285463568677577951770574831405414307466932756574347004126828166444879410599229398432145217540990587051786845634554272476533429103067980953008915387577691886809000711174914326422943862442891752680984074535039712418191118786104425215555843299488709013949788493607034542493736667507354502935644301983916676778162092277787963679624139995938764878842264699041769549418540654218128662576409471817057397432972895686412124734341154692150099193896950865934597645928481422729761660256780425979443970306988738045813625507301641883582710346070503389691481753416512388078236483442997846933453472040620288401544190298295467479589294116390286180582257859553383649742988399871346824350240771648623326156936178703282635374994233388882602266774080377646822740913148558890780954012737025629224565350593093497178481880749373676471072017166252253683375696571159272821300329081258024083148481630272271284808427814557132769951910476482515932967387322399278065608793583679834607827738117836180010354330693616703457298891515882202824301170960611878747675394850070870359011884571491170480287064932146351125417982772344695452096402309666219303781240147052294919226738785036075445394224172676069166605798949464259253301521683034849105736909669859780136279139190931859783129376212185180062583936787557091623001497604910933972784475472037278973172564931537858705004884913103929726285373152619041661434753786218446542852729458157570164425009728749728328720324809955603778475420440606651714670593255528694717030360781410583771978235079225826576413863913855069642123257659292473468800282074326117150312575175108243866158815498978923921775837607037584210295207859611471784250945680484128227537869742224263287496179234714552472057007367881666641992564325130680070145635748219216288546938740952720661177608191197124049039728568001434529677250217787778735051633479449644801937222572665883489370711193174679851622737842389739633040043063972797262674518190911299511181562400107717737503726173756253608449923336855125581877371285483810993786616590928659952751629810453240052884445033612682097428974401740880316749301346510078998167073026401750141697860157265703721875185578814572320972199900832410916110532251749416164230367861953122678889649444633958495400739292722839425614275079878929262143466935647337406635872541551825688248553963135635025081734388461896672873336279785745798183070189468630352073846752023752791581266514371326453325668466993166631927637455250386769769350974046030445821587924178573459574760301298494446464110102688649861885928928878767673049213920240890234960259724462196143927668545211336637843707564745388082564578215847265214992045211219832807254309742039858320955389991612120033737019075689102526673800116552088783200287700254917968310409583569103356268817915605419074257156237020231666450272678842854969862769081127357466820644241182121198296430182737532175195699811065626307386735332723849882629600266491225681726660511487030569979214270169832860320 (by norm_num) qRoots_dim24_tight qSosSq_dim24_tight qSosRem_dim24_tight
    dual_eq_dim24_tight dual_nonneg_check_dim24_tight.1 dual_nonneg_check_dim24_tight.2
    2728566320132587373613037566121827772383668351789959276789151603918952308135606527003326370396035861744479285789838942376135072657381720271439281461539210343932912429887613942144570312152066455376351899895907618478509654632589177407262836882836896887955326637127364887657985348260541197470265416988272715616397640267121632362531736227371479220495905342012009221779619840000 (by norm_num) zero_vals_dim24_tight.1 zero_vals_dim24_tight.2
    1 (by norm_num) pShiftRoots_dim24_tight pShiftRem_dim24_tight
    primal_eq_dim24_tight primal_nonneg_check_dim24_tight

theorem hermiteFactor_dim24_tight_le :
    cohnElkiesWitness_dim24_tight.hermiteFactor ≤ (2001801 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 24) (α := 11) (M := 27) (hα := by norm_num)
    (cs := coeffsZ_dim24_tight) (hlen := len_coeffs_dim24_tight)
    (u_num := 12589) (u_den := 500) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 765816542522756778574144647939031108576304308982162265882004771033523209441811789135598513041580099262658853809649317652786318920018482909339388857688796385179011290171883761318353542207865345296799017031160279573917865186861185294273857938687116383913122293006144812086663968282830286660583350184697797819932044652102570211982434607471947716847899958361553847517104018895710848832105309690002981562382191285463568677577951770574831405414307466932756574347004126828166444879410599229398432145217540990587051786845634554272476533429103067980953008915387577691886809000711174914326422943862442891752680984074535039712418191118786104425215555843299488709013949788493607034542493736667507354502935644301983916676778162092277787963679624139995938764878842264699041769549418540654218128662576409471817057397432972895686412124734341154692150099193896950865934597645928481422729761660256780425979443970306988738045813625507301641883582710346070503389691481753416512388078236483442997846933453472040620288401544190298295467479589294116390286180582257859553383649742988399871346824350240771648623326156936178703282635374994233388882602266774080377646822740913148558890780954012737025629224565350593093497178481880749373676471072017166252253683375696571159272821300329081258024083148481630272271284808427814557132769951910476482515932967387322399278065608793583679834607827738117836180010354330693616703457298891515882202824301170960611878747675394850070870359011884571491170480287064932146351125417982772344695452096402309666219303781240147052294919226738785036075445394224172676069166605798949464259253301521683034849105736909669859780136279139190931859783129376212185180062583936787557091623001497604910933972784475472037278973172564931537858705004884913103929726285373152619041661434753786218446542852729458157570164425009728749728328720324809955603778475420440606651714670593255528694717030360781410583771978235079225826576413863913855069642123257659292473468800282074326117150312575175108243866158815498978923921775837607037584210295207859611471784250945680484128227537869742224263287496179234714552472057007367881666641992564325130680070145635748219216288546938740952720661177608191197124049039728568001434529677250217787778735051633479449644801937222572665883489370711193174679851622737842389739633040043063972797262674518190911299511181562400107717737503726173756253608449923336855125581877371285483810993786616590928659952751629810453240052884445033612682097428974401740880316749301346510078998167073026401750141697860157265703721875185578814572320972199900832410916110532251749416164230367861953122678889649444633958495400739292722839425614275079878929262143466935647337406635872541551825688248553963135635025081734388461896672873336279785745798183070189468630352073846752023752791581266514371326453325668466993166631927637455250386769769350974046030445821587924178573459574760301298494446464110102688649861885928928878767673049213920240890234960259724462196143927668545211336637843707564745388082564578215847265214992045211219832807254309742039858320955389991612120033737019075689102526673800116552088783200287700254917968310409583569103356268817915605419074257156237020231666450272678842854969862769081127357466820644241182121198296430182737532175195699811065626307386735332723849882629600266491225681726660511487030569979214270169832860320) (hSQ := by norm_num)
    (qRoots := qRoots_dim24_tight) (qSq := qSosSq_dim24_tight) (qRem := qSosRem_dim24_tight)
    (hdual_eq := dual_eq_dim24_tight)
    (hsq_nn := dual_nonneg_check_dim24_tight.1) (hrem_nn := dual_nonneg_check_dim24_tight.2)
    (D0 := 2728566320132587373613037566121827772383668351789959276789151603918952308135606527003326370396035861744479285789838942376135072657381720271439281461539210343932912429887613942144570312152066455376351899895907618478509654632589177407262836882836896887955326637127364887657985348260541197470265416988272715616397640267121632362531736227371479220495905342012009221779619840000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim24_tight.1) (hQ0 := zero_vals_dim24_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim24_tight) (pRem := pShiftRem_dim24_tight)
    (hprimal_eq := primal_eq_dim24_tight) (hp_nn := primal_nonneg_check_dim24_tight)
    (a := 2001801) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim24_tight {B : Basis 24} (hB : B.det ≠ 0) :
    ∃ v : Vector 24, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((2001801 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 24) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim24_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim24_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim24_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim24_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim24_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim24_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (24 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 24) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim24_tight {B : Basis 24} (hB : B.det ≠ 0) {v : Vector 24}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 24, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 2001801 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim24_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim24_tight_le)

/-! ### Dimension 31 Certified Degree-15 Cohn-Elkies Witness (`2225283/1000000`) -/

private def coeffsZ_dim31_tight : List ℤ :=
  [42987199781101964270982269851389823427997880179425546509402173066484460518449997183577368287866406415148517431774256, -746787963477135074634957579827246021635165307851118767979575188369370305849636328507281466915708363997671409070480, -61037404732142444769041913329304376084558158373166535064947375077159894425537787290410563826090265059091854345104, 1422376576042037662756538895458945660583721070628027302178705713858297267111967898282614137682044577079626410352, 36993118960263985959163869397419824340049357165501238069155446128963847822423792775786210977413677236810805512, -1039360351386459000810875018198372985925856334307922407753736653805711450653527003231814944125632072761409944, -13840589274566777274914079885447161244429919330871610020547574942973487163310366539759084480045897844624224, 473600015551215121546692505904183356824109125045749789835612276095011336319963133714770576574735136818784, 3503643664811698309004268852568310796571037326339732670002266944136051112944977939993322643509100518171, -145473842528989096883458247412928991377281112047578816487852956535999873433700112504083539164787416481, -623809316823660961695536474782432265707062584771117195426429024505793624103886103127026729347643263, 32202374601384138838733181604435892822904484364738237059154546848460954869336422411451946293365249, 72765979658929379641921985656390418441912295993760782158928960768059234052740743179608438599465, -4689095853960438438593892484884755784809022616694348336074534933334581181537325593531706344803, -4703862675580550357812221248563278247950060424599898451029524733864173220103377875459241141, 399624826935631483100475793870774254092740031904212216798010667730764719897853920617336611]

private def qRoots_dim31_tight : List (ℤ × ℤ) :=
  [(1, 31), (2, 91), (2, 123), (1, 82)]

private def qSosSq_dim31_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(5, 2048, 399624826935631483100475793870774254092740031904212216798010667730764719897853920617336611, 1675496702564676943328650054479287379603440146030239883754894518129499204898161869636481049)]

private def qSosRem_dim31_tight : List ℤ :=
  [5029160896174860811706066689808783411038492914650029429948903045239291291329864117664924373387440275164714130968681912819120055045959946683906813689395425419986410133282919628104960429255424, 2612193191780384421958983472776991065066931626025490347738522598863002973314292753117288928395042809879545009975658723473213221943953931330030534110972346455635621458993647813474492831253888, 309339659799172787094178880086231198378783169112928304112608753756327331383929101445144868816705803021283095270610787548796343257313410846722256059853383156282852921846385908844845641677824, 47666206722847620714583173151928516406775045721280133188002146481525313045336430624877675905158395329104782736128367185267675633218274128190266331073090123533024880161258782552886483527808, 792588035419911347565001483624984264156093802141685706768844548331449885100189492810367367778009194528712958960414031808338433065806251099618633243075924616871825334596332881511925847040, 236774540763661394317890415952687173292943360147518719101488199909341125579708647971007594102847525691238233363271064819558905350814324818525937264686281263799881963252785182169718193152, 0, 0]

private def pShiftRoots_dim31_tight : List (ℤ × ℤ) :=
  [(1250, -17983), (1250, -37983), (625, -31804)]

private def pShiftRem_dim31_tight : List ℤ :=
  [576447933505690676154827100577027626835745062644038668397788387675281711586244716260913717057413602446814264245413589299431168, 13273197132373225865548080011556181303494570036218059624353336872493321807880370339103215089086570952715478953298263659570285920000, 2813739809146316842595136229237396482813777945598270761590503912076431516711288754212124519986201378042155280153391254017550000000, 274370719045527019895750769635756900715012034838594423038297182675833117673241814706437486245088364962603387095224596531250000000, 16054938078321841727080523788373956147194431263635703828368594331165937293704691920619551298973398549943830365947285156250000000, 615665159493975301214671786643869441474273615648696902476800558724075337089728821599196572732665554490790445935058593750000000, 15810340057994721372243795785602482108928951829131244756967118307276138973847333523966758948552967488942138671875000000000000, 264819659695849690891330830366122422791206262378620079662115903330686167330071452786166189958936502342224121093750000000000, 2636910472468799887069466556942945606239205135833392629001806280072601225309518598276003854903173446655273437500000000000, 11909747926462634894266003187619872513197065350538856291711648336969754692848143595973748296499252319335937500000000000]

private theorem dual_eq_dim31_tight :
    polyTrim (polyScale 399624826935631483100475793870774254092740031904212216798010667730764719897853920617336611 (dualHalfComboZ 29 coeffsZ_dim31_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim31_tight) (sosPolyZ qSosSq_dim31_tight qSosRem_dim31_tight)) := by
  decide

private theorem dual_nonneg_check_dim31_tight :
    qSosSq_dim31_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim31_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim31_tight :
    polyTrim (polyScale 1 (polyShiftRat 19446 625 (primalHalfComboZ 29 coeffsZ_dim31_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim31_tight) pShiftRem_dim31_tight)) := by
  decide

private theorem primal_nonneg_check_dim31_tight :
    pShiftRem_dim31_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim31_tight :
    (primalHalfComboZ 29 coeffsZ_dim31_tight).headD 0 = 10187958537657834632858638289901143386229269533283118216292568615922049060696543115750137319849241219234046550631424 ∧
      (dualHalfComboZ 29 coeffsZ_dim31_tight).headD 0 = 10187958537657834632858638289901143386229269533283118216292568615922049060696543115750137319849241219234046550631424 := by
  decide

private theorem len_coeffs_dim31_tight : coeffsZ_dim31_tight.length = 16 := by decide

noncomputable def cohnElkiesWitness_dim31_tight : CohnElkiesWitness 31 :=
  mkHalfIntLaguerreWitness (n := 31) (twoAlpha := 29) (M := 15)
    (by norm_num) coeffsZ_dim31_tight len_coeffs_dim31_tight
    19446 625 (by norm_num) (by norm_num)
    399624826935631483100475793870774254092740031904212216798010667730764719897853920617336611 (by norm_num) qRoots_dim31_tight qSosSq_dim31_tight qSosRem_dim31_tight
    dual_eq_dim31_tight dual_nonneg_check_dim31_tight.1 dual_nonneg_check_dim31_tight.2
    10187958537657834632858638289901143386229269533283118216292568615922049060696543115750137319849241219234046550631424 (by norm_num) zero_vals_dim31_tight.1 zero_vals_dim31_tight.2
    1 (by norm_num) pShiftRoots_dim31_tight pShiftRem_dim31_tight
    primal_eq_dim31_tight primal_nonneg_check_dim31_tight

theorem hermiteFactor_dim31_tight_le :
    cohnElkiesWitness_dim31_tight.hermiteFactor ≤ (2225283 : ℝ) / 1000000 :=
  hermiteFactor_mkHalfIntLaguerreWitness_le
    (n := 31) (twoAlpha := 29) (M := 15) (hα := by norm_num)
    (cs := coeffsZ_dim31_tight) (hlen := len_coeffs_dim31_tight)
    (u_num := 19446) (u_den := 625) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 399624826935631483100475793870774254092740031904212216798010667730764719897853920617336611) (hSQ := by norm_num)
    (qRoots := qRoots_dim31_tight) (qSq := qSosSq_dim31_tight) (qRem := qSosRem_dim31_tight)
    (hdual_eq := dual_eq_dim31_tight)
    (hsq_nn := dual_nonneg_check_dim31_tight.1) (hrem_nn := dual_nonneg_check_dim31_tight.2)
    (D0 := 10187958537657834632858638289901143386229269533283118216292568615922049060696543115750137319849241219234046550631424) (hD0 := by norm_num)
    (hP0 := zero_vals_dim31_tight.1) (hQ0 := zero_vals_dim31_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim31_tight) (pRem := pShiftRem_dim31_tight)
    (hprimal_eq := primal_eq_dim31_tight) (hp_nn := primal_nonneg_check_dim31_tight)
    (a := 2225283) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim31_tight {B : Basis 31} (hB : B.det ≠ 0) :
    ∃ v : Vector 31, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((2225283 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 31) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim31_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim31_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim31_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim31_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim31_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim31_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (31 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 31) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim31_tight {B : Basis 31} (hB : B.det ≠ 0) {v : Vector 31}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 31, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 2225283 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim31_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim31_tight_le)

/-! ### Dimension 32 Certified Degree-27 Cohn-Elkies Witness (`2229117/1000000`) -/

private def coeffsZ_dim32_tight : List ℤ :=
  [17877282176144918182444803823336160514587923245788966860132601334143210679938215320036963633936221462232178206507845853515198533186918558844975708086622065975855727969239620224688081837423720608818859062994107123540562007596937452835855323737242380212279938266338666614784872625787811728219905875944252700077468258887960462921243480004674115607144691696411475818523593607737984512824976000, -539230761255469131143209444305799438513776165458796456698828218169522125819396565645863747039459520437315767069481127081725026288869071065658323319985063869509571773032153452017310334137567883123520001706950799178282063737947935093922290258196021524149320153129726979374760398501207387097749713324652264441807415461490965387860106074690817854127280457697522069912242002257783148735520000, -106077245613002994594136325357251493886268067235679292352026916868817869808626375347650459574536938840218379697757254814513539956164173464052644195875504657714943005376011067016644228734792773953606575501647474485965006483590241684062500358624662104544546176433176120556631339772645684167977668785723100086524320920975190177141313465580056730494163473322129313980200595956641430654419000, 4292850545205658339701790077403473599753416761243446032138875926815075816280773102089987358088944854326990173615047752593065271159182964880946318884426140625351614962542961960323335892550270370915806908797758638492196556287026853070935686341876239134688693959201758587397230875730244499137827655248416822820085656416415072368774837546778046304295035435419738210220152465571381692080000, 282371764384600188745323646235348732263774922839587453554560837759904871797775078606502893041813852593216489528348425429066418038024056585184138683581815919853391869802871358057461457939735959405426749295867995231027299942067647574289831877677825819634388569150805940729395047771475895938687376891951262038926643879145993840213252931692540356477386354179450030672655748085150888965500, -13639731660585555891812156543631820096328093090271982742165000486540264329207013202769973002352763946089168892334629423419847413040208359758481995279445979051873438444903421720070936512263804195776825285863672105687003043678142800772407270232267030571517966165943413127395868263902394842110976350860164263428840060566591937523836592032553237286268237249410250422899912414642292756000, -482845024965530816741920587002219301311017697081133953177397702170733011943587679362372177464557946311403346121927093646477509109495703122347903698400811618294851814896950310151078886210022673992552107243712652870256710397522920731687459055202682089846978040596071813633034025780892124667643222592617670971509115900205130184480272301930204482884437371817652690154173625387829007875, 27733060816145288775046742178898223862343322522999386825788766382157106910978950895977757063052308691897442424957281081556034305029107479201971401484933900979533624288252768459402091751541960138873234016932715050009188641745389106771071670081871296250664141470096044343378977568045179853140478099431133636075256882627362507124563828979506909260175989138103530120359901941302370000, 601952161290582854241505910051865693328676393272255813995663002976396398363846154849657778983234719449104057922441844210300876004902852038641779559543665781073022653903859768991034929561782018092860398842305160825134399826494236883528959631741668256316522523081044150630167874788418002626617615896143492342655216672868774302493555123057862221270186898549253941330627319750255125, -40810613254642032249200369187068221896892649330787064191585999195646354697287663344308133530735608087771634024864453725173283298810539250910127065723611158053635315799618717425564249085275292938848217901301412071150721760994734637952883591049907702297015870101632443198987910967676725316512053988784211283270039036299429572285777137595578309754849308468655635380878795676144000, -587083047266994878705071597759637134387378174846006402394013525559405180122875327123522185867198919538750338018972967628454400562166652336189036710712390928867727459627996592370361838882951616300850807161878136543638898454467491833165546570850746776995210919294615170998366263108581591615128795943993735301024912366234399926652547536347709061737341586057551554320676170897452, 47370969760654044235427587951461695841743218742399913076990110475872518040730066601632451011827839782963409374323797044356079180920741556170904755585394791098829548886115769181728304230233510530259888931033880071167602139735604318522399099846027908594533181599243689772059764346594483710716854966607955182348700051328112506893858961657276392366127444801139726504006507569040, 463885265047510437268483285731522667457479316236829693583214131472886751535146071981743913507553421997527236336374959287103884289605334441196039837366804360015484291432542801943243304403261644911850886555306955259310378576588407132992421051395216791903616111765536844426135136020684593516124791525228183120127867712533645041966513557001965342340489284953324521691727007808, -44630911781997683281147162269896298842843421893433599024895666205788504991852179826827066377640140010076302579829139108364549714301365964641796116168640968215863667206951901857131702752800538423265390739532855306697187556072996120928887662416200754156990850957784788758252402775509375388720996307734420287305322225464565191270614241089540894002643781981113321641036572160, -303652529307199413028792657645091987368576171681286261390125229439282386053335011411920055814661118815785064341770122045639913525481147284024201417434990898401100000332849865356980283653824450588179693045317528087978728629811234868963328051449292068637512298376242750576872746114391343386689365139453789687362311727344464033210364080293529368374434086335729999574584576, 35199601741423110504764128750396702720986724637864703613848168725022798253635035918960260435652186462290953937046697130982804835040547057948214437418822007901873529684203003456378118927936713610499317788084559451904072053917626695022145636148578997169318371234781300315660409176587470237424869577162238833872799567165882860436015355833265658474831007101897652608150528, 165473189786583781929213183837788665650145443625054466529911495064513982029577351251093488723781457304597262139324952302905548895264783752125005278458853537342885202520799550990077824151717706211023130765118847146420762654048880924592086870708394412898094578907805989370824630597508760586380171870073019373208636763154064423513498016887921620130065898305141770110464, -23206163626586601216563361565151721857342816982522829272502653682610337575063957173425722862348231655665460558792772587990005864751328348808609466860400473177730815935911680228094488071358580248447048203952742971213072932208092516634584222801403167145146833714976741145734971722583880992021200716738974313100319913036069952472391071410457469184446296471476059381760, -74870993338124741116405400564961570797195372909000649949354547783188370324487066688586666070534130620028153830339241368351091000912261099976129229668394543973990973357925022433457521876970449488168426745662513805245614791482427337729878382906898977758764805155362313509254311155322314124021247049660518604307188199312973223337178868028392910904682578140880136192, 12814860594199759240485690611241367254930047726195288584736365115128739644142641810547458221511363652012018596971080568874676309582019789403887474591839699209160581201196021544825153421816969668716919686753077811214509060485048752699691499552443698204187815320820302227329983211164383762930123090273443214705692141135996113456997967364526309380663635604833984512, 27574890809671413048977615049602336631989963867715863924296709198479972656337054677997393246219645724299995337395359486622834624721281009165987276789432013912390231629798672912357023360285348972809652352838109890658232381416201397716612625577392457059739165316769646489519387266250355190136934194450556540551138850923947152625994055227982702536477791812665344, -5777320356569069262163444182902286269225620573141272771462958316121416110795841577211109356525740830203736874218551103761445657002143560393926575079619951368231381002022891001621133104235901525433779359306567932617722366271665462991418226292596491624903684702620210699722505464364175734340847440662331536370427555168022885877941471260971712381380571357118464, -7999033387821690234858353272708785468033783654121302100822808083202318003553018013509428058720367041828381697911169566081126889896344474281604529105845973860340395190632505150107461140616709542077084115719762568568459508996340345732769698519700297866653591427441675661665738248052201441059032789980509341718663221664231292685243401974048021779498414505984, 2086205518017512228682167295027401218843332091515981049011845656902991406729935606728706676849842352844551045062975735776220803539423097790234047273019185150661661351643659598649981477031573929350115792622355673169843751197099176396137864232434924015261270909452028848590452022815775620852364795176315681843426678030718936128110326744312017418989749403648, 1661820862598169594218812786895200377988348294296526807616543521967131931123353866057002117522677535157926453154138929281119548281559830349340306723016779576144313404786422596783632137231401835758743196002976701851300606640771717667239365413805171117228224038610372917624789072353708683125159060826562818747010841317085641976449682785633323065168166912, -543572941741830180041809108788972852088286353514037449009314375807629981392222745821738600384052279414573359557219664749816377423593927853934679575539031653171860835054189365910505964401698681741337114042647825587206141253854622176393722332089154416027936733769052844090942286744523158252409877335934975444493201636614524988672156341941737002480173056, -200767930476569742550792250566721840628716042419175583960935467779647106691400899671327182104536774350196359065785179356515349493402431040542324126725192177118681845451312404221397333258206027229236537101823988741983256111904050005170583512224718430046302580099758423836270155112413404011583155326582143841520357006226876973306742720698268517138432, 86506335269489604977755949366593841647676231736932239491681739469103231725353051092214583985498211285214687555161959224825225204757007493198297089328959583302263025423459786013979273061830426252419920887024118027690506534161451794255021225205527128959012379602225538554113711156219041913276582481161564054905009223729309541590515579452021311275008]

private def qRoots_dim32_tight : List (ℤ × ℤ) :=
  [(2, 63), (2, 89), (2, 115), (2, 143), (2, 175), (1, 105), (1, 128)]

private def qSosSq_dim32_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(11, 5021549696635195978835100574167661949326610391084120391973289760584486430755512632481139261218355979385957049314941163702989260282084547699392520139671891076052719593523722494645048995439523659363084697992811629534219923576424456728269272413288567607403767880336102652812933788705164038866963969386252656889476825538999600912853322712332503433313654667046612693172547483469698104130390972838286164821077720758078079630240788478511631008287360635288203677749964866354043097635267440522661039447486060680131539693668506025731324680521748932705013509804692534556518566623161919973545680069019500315247911094840171574627523208854254465117196534867780084589537437857543173474958920094006369930448763710515770204586530755883892413294161037512195666647865442232552135181819178134954342086261188832913459615241804619706648897253427204684406321463558989713775468139486304011396070301661976989073917154537701529388471933801667418139868934705683492140892127956876781615571807601758665412890909225833114450263163345702802606787058914395737272589433739778932531509280428614581843132735837496628565393848936298132727259586273945992091163613509817795343324723667692990374372066786713880789948778835483880794326818526386151020392287835965378231696466993013264331380554714195531909111381095629639432741830372723701920077244585903767601190250228784819300781147460330019844041387586527400869935954142315968198258574385240422999332954501841349528758255193280894790801900477909240898162981732367844006337082818582830771080321932633075458836983791655119185573421150044786928180965199675296980374678309585279591099358781713799507502462447972905921012727713891038827639081324805878751225015494458970229574703522555690871668178398744337407476178647067442557110746489411944457627416724988151016912166214831795274194223727615945657021950875623716413157930812796995515336674065900084498461508089374047752424274694153001160952264955065779849561092632006024134539955583946779673451447639707988587551585323809967023662970218539270432931982371798118264386200106714372424819305349816537699720772966533970463499522772888958197394241863702977250989335461232443558875290766465156286569758072087148410151598183968558931314397472437028947902666069978086433871711172353148230715504262623900369287433686266270775448313476617819605964547964663250473589599801043648677424800262234646130930268056258445510338090706427861145628739189369077850147063401577413046573077207438886630966878217421438466223377291439980878570989284596996453385129074425484038592986656030316858641280505997661892552315994440083920356412866857936207880250324385202273448074537623743044261600134683032472742629326832231216211994136809319745760390158935241414476624310951741478089552598682110182024055197854859488043773240989626055672774616223472155635145022460242036781100335034223037360289529917477407276201353589911666293871149842607893164722894178534753162490974622918360921855108073235010462243940376800133944983060549345662659735761930692032676719812866530513642209074579207018912867403104473936440513150221964848056287507645873989504570109835561498854819669938433803850640, 94284423031931855313716288284948993843815647383479788089950277567294782066730009996920540930064840355153424459361440631131008916317539207674622769305593853871223477416403400981335528849825642452152710927717065023902355231324824517664251300490817619279057507762609796310548740012271381828609556450066227564026978872821600278135589141248453752, 4022213395170052095524671308241713767670682240395982721476156967007890614044028222397470557567535569884717356079225700932643912990152660356794620263796581590492528073773234036789854320738727790930660776805782745928244072204210852992650356404050265793742768471355153832477955508138707778284094402456551666477005071681300337069549307586242696137), (9, 3518955655420871225629931945013452043212906056562639315452385264567673821341950907284027352462501165515498200034773315167882072223054441917385107982998872752164601204374399509231754011015308549707548622103350222963321565528903123828719753718713629701736808809511828516209958689504092683739860579761415275764367391131413445507556351832767789750659077078005963260873150718469300548393728472641589209505747646465877224826961943354437772162142640084041812171763768302993350051788437458993310641936714327831679046957970304835945851062017253916727649322773599710648164079017835269443917595097694467423262042691319560983202244526752798623293461385272332608561023929074817049552833564095306998115452977011801642157313655692857859251877089897776157932580072916100418876648861662148395750055866629621164604490580350144440001315997147140725031227806783262329538425848812731314006685462172120152116822129890068287820500421783764611382474200302267347825213955222649181304215066525898135479439023443913338631490131502275870960398333680350117851548763658920814701587862728363390229023723217161816606151312961130247261978380613829213318087222317769199791540496757486990072121878515309259880375161012074185730505810119545506366233715331842012902295828580327221855221715760573765255264333488207977429591822714601279785132693144043646019112025027608926999635198678860749983378574185485282787089366879468075164667758716440059056124856295496346884528611667765779524032264873335831710054663448361296802689912327857991911644750842337819411972699665481792811766880389153851911648750628833467587362645545767831126804408186201342379334811995016216206447688263460351552028450144879011514491260680300231877669202155177358972116264358412453050003984977851583734883229278670813052404629535003818070602887177177696021020600112112632062298593571185038992084693389298851630920864925672152418549797958254438859956551969942293001793607250391213493638364300826862360576230376975957167478519734257775538149167741411897497001137499157514080407645981000794761968772123781617752703118966402744868925071963892676684471259409221306553962759511713250554550870331435581338537728521591180919401310491244508018710553005824843757030286307304802903520898670564916935753572069505531088198866474777901623268984926133127963382654229493592255731337707502861188545880683136059902097522712360401125061768555683747459368846204691969170465518236467017471681018534293406112880, 203857141897020854399314745271087411225188345467540809823513856037325321305147925342837804297455772829801445706612111001323414971969314686633147417251091125209444941763476511935896556368563975046405768535304439290331202173939300759109798453090545282348136815024847963277585898013197461134876258596677886595050289489998075445938111648919072527710780387645758951614951383436544945867475201564463816052197492705264813916743198030087152310170114955157127684030833774851910224691261086120181129403421524701344244501751814884225761883635207367278592823948717986095762371332594529966711145018969176982415029435879430029375918768516644339553733864694878425717691596847965578841705794016517837129, 5073198097303208007586849199262391948888255981349576009186762537461792892199416344886591135310477324500547558203621905629815926276315961673410399725330611547002353970022442038035781849641110303318273421524743182442141566465787397799495078229869938862502912243261676278324038384080849556606924809882638822304392828989708881872964371583843411543928721088737987184229082826858339330868663943874979022407150516396119563132820884868751942024775798396919565134691709728133109539397247862466320755284627087485704366948086731054396114835251712801256097859765940912822991821304040182358234669671132605832822192260843860970221167216968092687769767182635769860339533386352969614769796042789566523912), (7, 388592110858009648911676979129175825552377371406620688290877666198076991454643282221289180918980000814983143032066464497677463905231220670745845258037044301783535920461420709936702558475463604377098079315748931319065954034886363907641797383834696866929463581105794199729295710478481537188992904960005333867762270734247636948362015533882400691724280009008487541599713052375706189122306670590252433836478943647875289291804000044535362528837384743354945150367151680525537576603951079958245940363089773458305725358100361046590991578591054666315323356165644526169673070298245504066764409640969611208385816463394781937590297994216089437884943269556454027238924897899582611328845270901426637159953271111824647078711848252932007837725923440101820017413054273017430588294544104811413612003073967228431983936592176893656119027516452278883946730845580503723519947837572066631441542399809653517356742901718356843708252697534787332098530641256616575683930693806161949449002424192757226676044664871359623433944580432960589107107038098337031711072350015451342128231368269820563228700357737457282043782834440443690423589872294353492257858857625913729004181346386039642881045222686045038747200006391118529347868095740189438424655118621467699087840207660060668330090379452918083457650719970494128708906099742315064582841230043733681028847025967907886065854629384018623262573357358647883017364772789720050893754651232018270216338448295970536088600511982390330671759947982319053981368538620562711457768560490241659614610445693228672751875260126752901756669271812443249731024418147682432092350653680619630547880839266894179534920351112455360435667985458251788098650235724894916051728556947005564876205047036400065505312992545703280693450436825037, 533629438130086643961669290285979378910469097500646443950097607712559284688335219026178631127834453018547894112178361612194780709847248860777008187877330979521954086053290945126344775197508928366099416334813261060721985876273645290557486235876758830324380786402015234698411440679864458253458642300644997309909327334195379532304640798725779323783672091609943853246647010361433250041242591021060338827073236949042011357843802905782506605029505679734684083056234530904914988912464828215185640964599190622619209517148550203339697498563726750259056589714161193008536748796000543276211854237471346589732597546805369927366131073179491678297848615038924879559296700656977531637437085882479809273492654976681165703514080116617660848308105958780338946056740994842983801271639549571867138164047761808008822763585748409511372658962375371984763925353142760590606703280512909559008349468554050031476898671607696715938516091164151184306815927947082876362614337908083872010934170543876001774421248338212090480243061196620337669218521535241204253302800, 7324086987233735107984254318662189625158773436947205699587216833693523105750543410379382909820008861944559413537735563499735453704285947363326742085655550494554402712277903401298948076413098293904489622452008220289446341894780491385434441882576671683517953664270376032681821991727531968364802552815465717792578220040460868560526725424660786786032053227577588174953595433274818213961348842453447464656997678706697404211483145475677179779199106995399443586046352077437269955202029967566670621040915330630053225746048931053037578834392183795283888155367102700974301692422438901546875540022710016369706760885678177553759959899088188938067582211933680805960606582037895301314305911079937283138417237465060627539014148996068764761705614115584892282748606608546350915880477216168564895601641673335372816293853628462400860191107323614709431753294046805696218908401266940400761063277536701753926061687596059776113864370147644720432659789975570602027812794847833797729111073356656913761845499027881962983982473779438328266239377475884232161737713), (5, 184813009660569936882017337540798402571754279625729261627006687416225686714025926155499230698675539768027419578300661640048751519414122851783307157104296130474688706518586140558023170555187416417631918989263391922993760433968101007988459695839197165114997733561203024358750183405846570245946566253451658355971120711095575701214314650801452034619947884222833873401862237113014598070140785367489879207851877437209973627204421905646095079870321836331208521903505865449686497624231798886983705479710013914258389154009029560904759522771708679326656850245327551360891779639536855052747629747471940429177934162802728481083181624282208679865021387708896082590445446221284216795194190967499057153402457589494909462027203980403248028617466025834518049324459967511637639182690001069129678805646291721938292464000394521695363677454354794849660199783571447425197152267517547201398677579142775343382171064164860788242358915182615562895180824909957825709706034390415242676347893378085305311124120459197626694855916160012825125404065371393827, 428634743997382270229920947599727549217020352720227790446309686972499546690856557642207876463103508545903072723500606398439307231697635248294999069119155911829226677658434153906777959868509704043889757007251494536165117817368199612608803969419162370248403076977294078134524169041152060558445269375505286637284472203275453913936959879185903241784627479271091279320799347341080957605056688342844693741563385369882260569917745866656447225381452974603091186057185607988631320701234129869253576193905608283503973864686091974332100338894948108746149129050332606389031462162997615540175596136357314995956206490248576626097112997236597278081317341769154602194295663892675017863888904612398199974570430858070094133727106892026310750163531044702103759366232819908797447577060961980469059978070930922766732939513121551687895151920147145049708512557283938510356547602370996931175141789999320185024849876221397522873068179730570304663322389229817250724233749253534309765967875648064532652362033924895351761163511115436684306668864049839697462167536024154871438198154773652267075947278828024628593220973393382359410407448029290603311118841807931152316572377906571577624600203298406331987867496448023399804584822014828386624984032904454971584509075479033515299957945412571457390299693947478364378800281449775986744789084299217558004175525033211010221353062475759157454985877653765477872391163620753799, 1667618768251078704682984814204465228792122336684756033754916119316829605751795738416914070093098500534997965538714291706572848067740293013576577804666445046341276664632546724565842991453975722082859236450448672726600882236559577791665205412177290603168864946629413914585854359762390729868424232523647376134824757218485158190146165448257469151707020028162604335414600711015778052007800866887158357250093190788217393952198146374168364200559086573408257864953248100041137678061451236922108341659219180995915128688790657825340511063676195995160249263559824010457872960603581557176958335470778295617240098234461506609532996229472064809266836241055660766428191602051355515550119994463917449282355009862966467560109438777376641071475870774957028900133321488869420528613690506616340226094505883834776424882975444096733977253297386239486431206806615041998743641235900552005482688100468721135345080970270723945823059741544037583645167185933924849107198197342348196468889849213089726767785696326171466399841665939504479009108036453367510226231616789830713066344658968960918037283187976713245997088916013203165473825209670152464034403324589555798309607343558740256364509869042994803247139012265357621644044416214664294689846752145280808979414685170653842807869807540783291897761079670943910403682006044754282700723874698594353025594316003724011578826450136974375629726393678383683988517592919717400)]

private def qSosRem_dim32_tight : List ℤ :=
  [43487164299789634084665676107352435929812976068698624464242925317379396921612107879706457697305956766027034067463676464941959902386805344223924103977525316904737283574689323912198862642965923254363684420665268548539893637301716242598936335539069522978355864187206937581507678264270045297647604450482804638721307833924754144154761046498680295865262223237220868917919058791459332218959725064245382565591027872371568312531590632321788900037561618475955231733778311621009626926133938321357775631772270697918283581800559375141184781351278565752531003658370242119742474536629387596362439158955728801104613076099838045135836566325365925354692139811190119423155176827153348036677320910349687535258592750070172925704465054874988120155654230932424843816810678867169896076718861609965006978237807523824737368625326903003672005416815600437225566096548436716438866765162388607551678434760886981920036521614014840375322543394708632130885184580438702480573131908743138245243573087999832259225070189110658559448491970586868095692015227060967995132905378316972615335617713755754958511457867582540372832989201614183752903949205876902208922985657372949136697738416627817957627563315597090802618168783038968949316005840216050003580592946800075502883043769337067193738811343303910855309621006280296543907297378222637132621633797234881995649014008136766150370605300922985642674550465397490593759473454146402895310721288953714372123345340353081137681606517421918724310311693417664564662884584556122853221554166946644148687755172128877873164887445603884270723482732196398018356996465018416718989139394385254334871361109354512629537247482103385637677408194641426888455285805029094688054901687501517467103539611173241672787146232598184448181378930257218896763395902950199564093229495783010811831737570746861396695125538239024374494778367457145529906234863637704589920195326980801783775741664815757676574311941394397243920821022262986713977449050808188968070442068650355314261004731736596378897704449791199620482727359733870656379439541359976409623341093291457889442399334093086338865740597502771409958948714574530764039910564361645638086927168114737845107328308889542692095647027650800603806981156962643224860350019776253367311782286801481668472625565793494801996942471698020710877472049675253061127755506200828921431212028673822146018406975973445362165782526008062306375536584196616800153019599345058778909093284003254738743362744670030183039922959879920770883014503958924279573055394160064850722345750332736791155095700285701082913582417026656350229851517596001371986590036257529160403489507599607592916123926920417800341624961164622200512392513819870892261378824158047689582608249595331707752564530649618908313844199159403886714054186384304154399747440291157984734115227555658588363998342153755134400879069554673626436569471790684683649380228096986720464452998752910203985370036279935772796711664594722541932910692696734692884398979982092253092417081076440813870056490898717947172879451679243884538326327150860155485815340112575008140408446785035680516854426105357374686132661685495837623547556061532429901776118791417014861651694289821794419533083761707232953435076488327534985353789401439192297806789098079035636357899857697220354605723498226891049131868588792073166726643250538429236756809468573204607820038088538117967697087977117290740342557877431561758630862566308090949554331239759415184629249259322082569118726411891849144969611487400161487090171964190756779848709077085193812808017769651816194788413022501564348666938619881649584526745010164763612351129568289414297074350889518991848723765639353384803691208698718517242292881810966340230134109383030322528259766140307382403028017805883118615155035980413842027964926782381820758596123641143353247974395705125612722137346926526926250632619373379853361761609786377624000, 23232447317320613752099041877940684066697670719634311937202533143064631869741906302071091300422993323270757375277432734473970947416498725162249081700086147692439390685158227759414834475896366427911287626264767862728220948882536942595845305945271040016750890624230290517587128881799700058044099968808752836743438764399825449426302091665780641752969243674142873404341521584842582463210837263725085311409412341575006737466591730460523227338613184506367718315279637626047062373978538432739174693117398270341497541770745932211111363957320529789294244528820572608489203560467816631551102136087370417163762206341582444765726322846729982649632318346920970874491124771778866222892894593870060632265367113351656284435878909483676587784771533829492788930679676287334010440867718241880298114307913102002883776501484131489364773564402421090033273802693473263511659844793984093025357180226457517677307603201278864207207705348197883955755995317780462419859588940450286863142346965643319730986786798668699484925347260969554028711985144047040933766293350949691947474390202160397757667940520612209160448883760398512798530061063057564831993576994531790606259937527691316547290311633620001044039018155241145708520089201607109821799815902563964251757849058466763074479852912700914409486989617538276872608088452648593692591341917984248616246623395900309507702298785599778774629565304334919015007362572825817282800915173167248461041060619377382279401105038873095933861257777524988338167019205229910329104716505701350810838078230208997380349867314996204889915505695030059269260412750991123265509243182562605024218963151979922068912909670042246637537218807038517793925916862276448108288554323155056382831018894944342960641472031038098964356482628314982366913261976738601378990034750616802907224977254846450250199121533059901385459550067530138601929031517090014745105178095527553685858352670247545804903476923328778403780681031073857444600299741123840994142862178800902924598110360110181947105166513596755254007793030826603258685191661312092892228009175616470550880993963405652391006290797362508260378825145537262990106971496134788544323101525970898225720773702573560298577396545742389276182722872543504280305335337878177574178144073707293910848948198991400559371412116069023380471165435195595015824962137398059309018377252395583856589693011608806275396344217419288652615761426485477365348218185851063266462373487155629347905232834247201671721932934532709947710116790731056803445522566891390596682558845348189307171905578143164211217882613616200738234597815197884282313455553252824599954107819351858638207314333797773550719952294996920628337365030159383463535577272166069917471806239508743495486006596326987370934643155956241838557706440027469766803581920259670251553490064136895569638431187811838335719890243049414915347506902086995001289577996520325408204049210755858452393466275590378818507386948305200170252273811302817016845436431560506092329169143508194040614276585684975641771674682537443806564665181768298821087067878091692562543249384629714443458491375186256148513620134757589147680912605590408292622061764822362331952925645424007432147486475346505631806593599366730924547915098868041290711742403880596685634855630187956626138326174570067247763812201838252372618825262829590520565921239648451674640778927115088090137439408206863485594382427945948287939527276374232518491071933686482639747832926596840373324337970733147034644982394605533611935278870038387084837541970812790598848829177079244136783546423709705325506647121492830640524253688031746425383985202627184524895782605157654866737201120672748180167827821548890629094532628202050779294320891788260226240854928423296938424445860485150771430476359740071349711344851716756892851724894672074713338222674067378635248926165438695116628546515058355268374236633006409400000, 4237190640807380940634462296067474516124776400327567135750277976153186774962617055170672854536098101487209571226766523228695693641331910556356156528694559919453008597048682144076911874160741764338376091881507788987037060646413359165979068366381903795367231633310522006317377021975859339070151529534068994305804769639771848471493563563860244501813914989300889923352370430388971137560762672454004572273558857332379222901031871263928224480225212878412135879602779819441653069463266606087009205300214747622483673866018608305576468432910829722339661670556892255401042903546454718264441561866876986560494701378869522581948118029976174041684824537326590511582544420791688273567538451163608061322919083192954249860583180430226438251980271781746620312714506485094895319794957307650967602090160270128815505235324958826654307178870273660400069620687033377332915469758785184735353328468257868428363068295472577487656679102016783241009687653900134603567952648717022109565312156414330001711831409466553036785539473559569507820633370252179714321339400418801104213703406478533083927350830777497321537659001913763146813557635475510091463687660859130025020721018099802878107704340251448109271605829215197139744842527961125572981302734839531975471065879759764350973993163681839784732871179652731789695713397062512751031982878233723375232930526302936715724222127166668198035134927522976994200305970294218147654419475596102912068216870435291655589217357131374223115653304270608828348441917476688639312290293336815213252160516283593249158845523473470804969431944402187494415744981607923735001124695688877820964381316262409495631242078098947594275691160988941047829357933627475700715251776617886502656457306572464835118608516230105558431196883367593909415308376717428815299350273471690150090715058535975733821586785149266397192943598880611512397557275801954058000309649782268664779108584768503585132439500910285696775340941909618225901557900559756345497538107634827849151922599402118095909116256080474824182610021903981367105388348438482386589687757793469424709983190507359899456480791895068202187491240206042275666023816576410974578179863585828912116362216112419960049675581196552282802977461027778010899378807233462135848253121235231062327952486352075479049152445896856172636702529623688603229961641819301761019874229105933774038720051161433619285075863846620776229338759636042261919023312145435639051132457503301795040180183212611690099217226626748972203391154383299880401926661824116711374375560082283245546298551556618972704816402542701397844274132470775727190221834699164569374266461365276801230031693602037126030518908862733355342334409794232658059489693282707273634636176873039964878558827023043053012921908075473686301305816368871146750933383827073977379937112238031454786446712470360911623346598197949178070615123724245727456706024326575664402984796259069386526584568169039480178396006029752390832924555090500840790762773164115965521596119671851131941957610627411511753701913914049395635668437504250185174606686326092522241464294249612480944887189497266460872241467415356041168804206274795850352903091579174107205608209401852281960436090422896139827261333637572768753979799865145710004770182989067879659297585272532427099198856360687974641143085524568783455385103615181446183515621135404178097918922416402518227000709014794061570550802758126318912579090151286804524637751434338361052234687971492781073947790168040302461427493101614156317897073252825380942741557882886675429331007801698563550402425245238065296445070077626499709826741988873730846082194640621169352019580929423417736647955946702544842041713763239618799005968620824729887663601750113901349097635117248208854262010476826961144234487780468396082991867339898119427766909731313618448510104516879484690854009719580790521746540804647839433198668051369239000, 650739317923362011393206854470031850032803337785441959701504779094889279631655456186019981574686794786456933124621377164212393263274302664615819195722916132724463903682106514387594977326374918965258485373903052354297213224884564778444623464688433554590657786377735701840989146037477793369863737971732063204281749221471374063531977986392100564424986901069419187935071438361301731401902345314706615883581937138225476213147041566956046861420746508458412673360745716391047734628172410110633416530798892753182826146019513234855676640493192302605207866877479329367424577508100373155540459186018509701095653842479280239541115097237308693613602424251627192742137346764576529488204033345600648388637685393389603001598745950967316470939312071113126728906739849956799470501860882971520461962338411283181931818972110958760014620337819043155666040408137031692766577977282414971716968085411887261397418503890031214657392526499546403553701269627239531166674878540278777584390576981270796472691551325017328582795001602944778638636299271336877731832173333511162107320718561373774086280638140643932327248682861824452362910075687432340235644690947902627440017622135758122305375831389826550362456005314808928614790799627241454313269280027286927285858898986586305341074622334338691663166973544191186269012114537210861252809013859163542713498666731343923963192185795922768558997027499299071040647074036571779636130916772818193120739220450534906679233114346762466523692877101241655651624974133067468952098009494551533295677507662307275389955936998752470107740641151587800298679502878308664514919638195501944202430521175810886957253220052852776861136888537900587486283939605965770050330346609405850413368746133446934066536637870140772464388984254315739996988907980417339233718876995480319529657435000198936324327698376759076117144418814545569919710547798890635119318066467725505651014012097336060682508217364984435199807349344265375235897978963191916038945683620744395598255202170526661663405793916790288359210343119453267945875373424548535196264665658270294711445178130967244630452047423798884936190177442745503955725572214951166861113717509066981532129056798332474957210141322013815857757532478483716343807083351531927155040394523235007296432842298526610537044983486762505948331727986462065077428290982068828942962832595256907974420538147013190097676120817465485494789580382337879278557299854855462427058625780109208811395080680588017950278633375815772973398159238181017538458806954505591316519060027760855579733415650279473687231307601148390527614087918265164800388739094844272498266644461313141466244045901038690134523816297555741809367266566947382350901510542115691912896923421234187954231642117691191977115155322068871288255221600796253413085846596437399772938741972221285169576235186142013541727280668917634089101060205193478317621870193492995183498515911756142348235501453837323031633030767626142605464681717333627645186751320212193934164347883086081548057271044233742426029140611369261171881877639096809078718246763740837890474161652145421306659313208947672047350496191212068470341773488547598656869425246878384529200173349619271949361111790881943305450150019821508881006294146524362840569817249475837720426263641135850643241502722391224802316778744404257187201282545940209071034175927404387568709277109841349526916914839084711185800441819745605051321923968850489154895894055463008085471623631998676448184392746666064185149484377964088918304327471796700659381759424693933774626214930616109721333673917494184356996551826101468175361069387737529361373420383527752166406734873876169619132483061319478668475306810190630028528018364291292312855058421853543705257080962131007560899346169411146095917659759790688940710471005412317575639735254772524127970132093159749340907561875136655601585990184987459738226773242653390250, 30780945457720187855280435119273018731284693381899814157545487188880651892771420615288380873129871830690759789751255918819745867414290781952475903999432104395965769319125177519769426242189699671420977785738673846092840807873173101235734154775636836314529207022022911963353003908080059886638419873849866196211596877390322873942861737409838437531687220758567996646477452797240950862856500190854038218654818986401085258112609336379244049956166725500101402579251448679176073185892301242121798145772449622825845482191109249454426675432772867046103432286882973041985140077287605070971485881722394494392115335312593218435443706242874334159809302549652093672728254191563895620566599979341484117870844222018711346437137318485761425631131689955321247399673453331774533526838911700080509010131421399977651507631853650944774116769642474800276070900632895190421446142430567552497233715270698840021119029905175047703872456779817378912879953176964411011773403551415049989462848437874208254308642762486885323907013716413400624914372008086647103128733737831140620868174548008369453398739508044021279403283933134594651162232486455431662850268358330038380563852551199639165728141899876153190058026850913069168478477133084875628217156668811042934783126398811336402018192452383570668576055758055609391444921713348876512850483906104522818691422125272916586604227086571129960770837677005934698011979484292678675765249181720888255805066462831745413558842236122874633633689515590778875497609445390155081522274803450134588134776157517187862516989862348285043482281377844651007660133029679523099209692348277575701830465393980060327471363416662160756818817025616304203325972465936743980688282782605571799877340092249548827664844581892176426869082797907596733586983557744593762376091799418940496822935956447906876971644531585345893665343408445327942249907464956785010329893331006555208426180688165208812296002222887384591142163521054297628107547004354482259974354158769534967598874968459238674224628293808497656123462947932925837764138876084417647556506006554878718921847165454118319108020342203420975168654498992292694457501812414114506885481768565384025824938980028269636323756960055068474705326418348613256592949199943793695844321812449123470683179172393825875614639604512060815696773119186791025759045158270231275125647636833816879955640053569483109892261429532001440155943669132814050097149723475116417156086810781088896319548568392577911540826667396943756186291884855370306064328365665516856680955399216899385825165062914426066486830358298313191463281223901440136013351620495221623659471157937746703527517249318152579050600396895462186428483694109359138422089542638755122183304704918441071058538022489002873750857086199277110664265675758044407621961184985709183610068977833051034648201464380281457011678511733005551613059175130338046630710667528305101886495410796819155903591901999057254675501811446328255472586787026323061073419226225369339343071250014270444205109416594912626177813558202861137803621380753738678834794000465470951325198541831737639978324028874753242726562431612069231919073127862409535190553628915785696133409529063353705221733334967285811463471093319018404644510618903437068597779462786457828869044552485081195569382087207161104849080697124646034911331652274432351284260768959170061303899896314257426365949345385990755097039571766152836319935385312246598289460667715378241827462267534509603177548128966386734366384605391087603056767892869196363880252939970922632934187619132209567955812387553238580502205260211788120410694626255366247560226579170309795631929175309047970150998714939942345466735746773821096320420235885501748028363682307124736101736792762009310117784871460659586045479821027431715009071132241399403343615126618842966496679208359519135386298366205345200597593788334682705172040584462553825, 6486451626651381244447966198854711196681448392699338638485748030752698544637543407585876836163267211932563592851761399407293357865364724224910080036394081487433724665649518842880239466234473729516787221418137902591422067127196749268226421289547971483617583390516207787041553866518233849809377449953618353333435107625735278277862802363048707770734704975567457096075854089415218164729152741903886510164842333760342623212225659788811610133169624965976449611613564896559291060367598455614565036523376579904242402268294671773010943304097354508600572351370321505573855080686853225941630053589629789467982706026753367917295175827116832250138810917777084646061713370918572589649178839102718937207574207917402804759290480904237285294795995786519334682793350834031289660444420499357119611929476887126356086886247969765530841779674581044906657350565690782684148036705120409155760221179444550593061010448157739462451218318050681554460706892573295647972508387680220676877978606212247386275778933396343430771140428564588027122209013659298301279548747764216527820907363611642025897264788351084803769123766776197774004708788976146152329660631160574198804959528037320576434318909382623957400807430894092324453239112942941609835020639878499435055403006114809876940345874533712986763690474052398206435264498110500210298541371144214263616917251569410053195202903940493059111307765786500294906988701730227174383309165310251590783642418863892172786334243145126465683970935318562582046557824986365867696598917802582710716217625472355963644173434546905731900479206155104195525693257024569698915475178937651947991426984336468082461668947732017123820268879563022052905858448515126530639712487546806005964414174932389652557282972920033857773869883157692032077450576761187471157428133913154655988314859835480447090303377682697249043325154143203726679141073777344344513922103550207402648746384960445510039437247672519335954747112889871125972987289879524632370303114533020410525166402282491806980548574325578094069460265302528478107907742814571383038738429446988666475043278677294928932774971338322331725745864385768326337091352991682075365364140583498418349078939686779895237664221280735315497610435048642692384467247098475254395465360340726856086171711974716290113482628108860216927714260929474645834244011539083947612284531042002682207104885183560329927854902194468761287065998235313982377752371419064854795984289102628689974834368968314356387802137976447803129069326385972468035652898226904790869476600716349703377134068694325203300094526270890790502710587081246057293523222231181905543420054260298841406526414296159180485305987053013112795393106211409299916570541439610051963399763802333812011632752890092715213299872321279455950590838999288375129205536666072198794708508896482981705252683785911852529521737193981454230902826616416529786841595876179687766615888396684105689257183592568392149760928787218189502179051405989606579312231177373044242560488327585995551767101869006118390535156524639193775776203709923800088489745666145363892747968646548790001231019133520287544119544214716168109141192084590875575355366825709686691925019711987703172350009142364413936410698534940427765003848548489182922410319019444737987799055884413708070669566856179945785988447549138630644704674477492537594937026461532980687080493471448356047118823312742655889653126735928809448278716338471292979793119869951665832068022353649037520916359253574800545682043726566531421070940055062152622570179848487914815871586693238932551111158539381119421644942035998034679573537128102881547853111490169020255837037205153592431373248319093972594068167652867257766574013393542331656155668638835325882410746543399731014513589236688053377531633780979153329426232816666958767221740885797157464382524261242127474530106226655000370788405514133573471400861035998380, 0, 0, 0, 0, 0, 0, 0, 0]

private def pShiftRoots_dim32_tight : List (ℤ × ℤ) :=
  [(20000, -265582), (20000, -525582), (20000, -805582), (20000, -1125582), (10000, -737791), (10000, -967791)]

private def pShiftRem_dim32_tight : List ℤ :=
  [28234881504651757742947264594148327192360021410137286794976994410683829767814493067871715406090721812442308609891288480625691682847224144727631298446567378533564410186871849733296963792137945671623756936267554598107983469326702270791196123722965439274207114959070032777252921054754255000261737966211400663973361422099039980084046026439343600449477600357475278017971502712483218923091107169330019486715581404661753376428032, 348883053260031029449566374880902468939772828201605045579875789052135369589989173353087122298080294647359920591051791423741263549245590430310619685222681299534080198927545419874632565915915122759982655918312483648609250626455913825819015528135324803681797308731456912905621084704868702744458204801856163103551504813974603512562300976032214976644815481441468984024488332981510768938485899458063874948763097110421457293107200000, 109968312093497958193000492101771500088409556353353132762568920393456244398303773254689707128629504955881850001648653902075382476549740711150138396396388075981383356412039487518041844201527574645037818403446358117948944332499481013833021813898920225358263429899383030845435361020960103098955318989870635810291050794398053571875367289239681713968345308322636971735397012546600166093682873531553892885373098456185440256000000000, 16896982206619503256004752147060976573495583781144669666689027862437549899732569213164770822843859432948667070627021433453899668943648997371573469297617749927280966245922717298058850008687284711372321912002368725631505670410453176962695254311073122956012666779539471006383361351278964210964953664460300655070875882767116780481005243197326213037927136641885587694227935412576407405064163307247431479814551761776640000000000000, 1680074884543214652273502780151046440386634297160491072675633930187953079234694678834039563662731872900140513800330031626380592576636556360242281421511521673240983250949542674644740301792616438469873563866330190510713330107674662189154690290272724106432112625574656696999357777314732470606597388596234389108967427673541463128271159526420036647127784337386279297472217699130120083757813600822539262881747148800000000000000000, 120963754973161990421478428484675892131512612542495367818389865497017976033051456327700156314574263838664764906184935005329364359170504785464831010437920064837245014436950653819638913031324994118657758504506960789332345873435025441383392911264769497936839027638717839962344698174498268856770919154372151767002975384624172643890264697650529573421283164718180639545686540590295818252910991757173793873510400000000000000000000, 6681885420354314081707756996041216925000806888880782888277097610298286653754769522621072932991120253396857275452519612004173467593778327632673564490559560299225969969700492568039503783052940213305704948557234636210134402680381565641636247956017445344090738969118168998107787153069743336583579511196052228960911054970090277478252093325584909875933149970267479339607295350674848067595041531372277760000000000000000000000000, 292428051908480677100166686640778246476546956714357092814649748811571484966369533510774322125645211440937186782214869539918253593924374159814727074740061011328099409281635321743881219453826553028640704537088083286985659474634845300278823672322621667374065614640431317081283797600846489475796121381478588070122594807342153213043820577729669904036965337601446673473329579503020055398992484556800000000000000000000000000000, 10310117640275823597347847075581984658076049075437952466713865278115758611827632737696691762546495193503947207441089489353142846738903813631895019713789366828505067836109743574579801245843625364920203395481606400362909556277946862335895350092725674376981364245413493635895911974512679813040149477040231628285286716510665621301176542179167106089834368698490144253589519869980324051556352000000000000000000000000000000000, 294342313980285867180576901686157520537918004769232706323343123403194821134547271647115986475162356779510711102206783087547715206524589615539282184093455336529714721459462050127447448053045225753454176228979495401489980516839701041837557543363598224665150430597249711508377838802383891589185174135276409953073845538114988153842624950566745712244048013649642730857121144794131517440000000000000000000000000000000000000, 6766216775503267521264819570754169340296972084597336556754860133794388538178967562947419585849584067322847649770764408926747614754238195002298401761273138387208646704898893447411906848942167341214967905555932351693698112003846444955737236881599569118562785032956758240984514745846591410360669870467963725008535999284284124845019119414479622290045150553930882339044948473896960000000000000000000000000000000000000000, 123040840627292247742785273429930890847887160275962484008382805114911757768458602894170043018051177381199251460857099253684469815843489046570312954571208320158845953130502422465248155688135307892043304708423755055840064101737215163428742341925559499492569864281863941804148504367824186925890543332736262871998371671760385362257487537096184034748120870470977214881482752000000000000000000000000000000000000000000000, 1710716936882487287349966989700854877700894628858118609388737779133361847137321445728554342568886778238810570130060763304602042411001495000811948919146412691934373128073346192371396886221743181582913009979502298294718879465888562249723043145993956164729215146691035827769602189143594242534742817826222331239665366999086786336172184485918054650077632623151236853760000000000000000000000000000000000000000000000000, 17114887076894410659463428969107494741816984302036639972102826657869132759643454663522348699706089972387368146253073409309679830474808178803061589944784658423250971217988410985078133548128952929941435680187443512035455575782514124743567214577241618569273532089932646477194646743493617033034323636279372564725475322418487068959043342451392909016507701029478400000000000000000000000000000000000000000000000000000, 109698936028746904439643493893501429767722692032659706864699600789665826505472584112819658193415681630575158423345622359246955365339258459763717394641229714178955607383889133373586350629970652809135096515319031463515653648087309151924946746806665573085066168722740935721084374202587576444243964542454882499422445497807436280885708538821903669643655168000000000000000000000000000000000000000000000000000000000, 337915372146443769444359177213257193936235280222391560514381794801184498927160355828963218693352387832869873262351403221973535956082060520305848005191248372274464943060389789117106535397775102548515315964937961045666041149068171071308676660959090347496142107821193509977006684203980632473736650317037359589472692280192615396837951482234458247168000000000000000000000000000000000000000000000000000000000000]

private theorem dual_eq_dim32_tight :
    polyTrim (polyScale 528408388251586933839261906185175802256299479040054191646283518325355690809188186853634353574547403320630891744094161832895187379280916743928416858739713242487516000132085471427909529195993407177500736326971537309454538084688907793321551067469049569405065362609204566101682017537284262384171987714392384363023849733333015474714212571132012277559589267288478574267593016743587687690458473273805845832338726457781941580423761728696981031855203960840925936654158254663047877958260566303942464008673713952077351142265637666655917311839448885213738895023962307575447409068533584771384139782043473341324814144221915924423837297456610373724064530294172353245328339951196251070332714718255773294159031960390974647889459732025183055748794499478182787281107249840993652497571897230076928682731177937859724919167999193117969212569955946192824563645826706791778086105841454052815148769228521426130756571625038864848047063833964204887631528321101861657327923377626951171300358155312407620886685585817938719511685367599022377944605049820618528727477040651328432441164287700928009173991272086735018786927193285849851864494602954960582509371623225731469101353566797016817513089253857853524362610435597142861497488625670234639024366084175748013837256705599789012493612227785939261873285830952128779605640992021962190471602785819020394222748355408599108187675238908063530694066823999454271176328225690563258136349752198234491233913067672913511934088955844454479626303217709907036260835488981400159310260906293159374420440921658488859414904535633577835300844981857380759375844538390629036164406220129155622782282057712581436387055550865510491373337063408489331689008020337249568364191632174405934610532687379993653305371579964369521427607507937467414489084311605847115119634123775139972327217694142301180054606817636836873909988050742467784403075213443899597292762863865253393126269422605494593855803009670690728742476752307372456534387463348796560181109957175080119550776518008272586177166502360993225568262419995259072173661620819366687170908741729064745188215591990654753505443947708775005620138865989974510641080967973333643707465247851172075376032995534539972922267537361632778492422031066054967122854212259051574009118048904368122131479904258527844272742539762137916426621523573987378703700464966547785614744661521400643070420232545348529463981460077748643693996110461490715053189055636612213654817301144137744755687251944706413725757996389470189173771818654120510686107102892366761831078240830485560656570699832214685826193100609206012275739341023076157699428546072542361952615796966572170692238110164004974003210840970358977922029151986822750744941978628358383674209922512456979550643569824057652919603717610934411776147649856961053211822080040240178935496593263330782898138396253522380772525056213237200172806872628792981930555219379774383179431585819415229435083927681515249624095833812244647450478635576866955691969607805230174338127981625252923713728496979727662174002575852221987918415405668138778930073399241244852275297091777468991233787405867567531433333653102202750543250935838386923704966306895126027688481076662426347042875034438534508345445537111470689533939290203402750973754874867119402438264961292249685560986032773326186948344291248695609043064476948822512181915653142986930142458325322836161343673230041634362687618550848865404169896060914450371360884874676101734912928518809687511984434033944584802226450691942458378467629751641253968305 (dualComboZ 15 coeffsZ_dim32_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim32_tight) (sosPolyZ qSosSq_dim32_tight qSosRem_dim32_tight)) := by
  decide

private theorem dual_nonneg_check_dim32_tight :
    qSosSq_dim32_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim32_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim32_tight :
    polyTrim (polyScale 1 (polyShiftRat 312209 10000 (primalComboZ 15 coeffsZ_dim32_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim32_tight) pShiftRem_dim32_tight)) := by
  decide

private theorem primal_nonneg_check_dim32_tight :
    pShiftRem_dim32_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim32_tight :
    (primalComboZ 15 coeffsZ_dim32_tight).headD 0 = 3870747915945485370588343922108377606256661708129613277716155246151501075485053448340388844656380558359054867630443335419500268448151508315383383257753758659118843080285625773112212059852818386031916124047650797180859492393690928713728641998437484783903120560885971883295586107640341804300467333527857185791226108947933604981610676380371935757388258303146946320394354052203550720000000000 ∧
      (dualComboZ 15 coeffsZ_dim32_tight).headD 0 = 3870747915945485370588343922108377606256661708129613277716155246151501075485053448340388844656380558359054867630443335419500268448151508315383383257753758659118843080285625773112212059852818386031916124047650797180859492393690928713728641998437484783903120560885971883295586107640341804300467333527857185791226108947933604981610676380371935757388258303146946320394354052203550720000000000 := by
  decide

private theorem len_coeffs_dim32_tight : coeffsZ_dim32_tight.length = 28 := by decide

noncomputable def cohnElkiesWitness_dim32_tight : CohnElkiesWitness 32 :=
  mkIntLaguerreWitness (n := 32) (α := 15) (M := 27)
    (by norm_num) coeffsZ_dim32_tight len_coeffs_dim32_tight
    312209 10000 (by norm_num) (by norm_num)
    528408388251586933839261906185175802256299479040054191646283518325355690809188186853634353574547403320630891744094161832895187379280916743928416858739713242487516000132085471427909529195993407177500736326971537309454538084688907793321551067469049569405065362609204566101682017537284262384171987714392384363023849733333015474714212571132012277559589267288478574267593016743587687690458473273805845832338726457781941580423761728696981031855203960840925936654158254663047877958260566303942464008673713952077351142265637666655917311839448885213738895023962307575447409068533584771384139782043473341324814144221915924423837297456610373724064530294172353245328339951196251070332714718255773294159031960390974647889459732025183055748794499478182787281107249840993652497571897230076928682731177937859724919167999193117969212569955946192824563645826706791778086105841454052815148769228521426130756571625038864848047063833964204887631528321101861657327923377626951171300358155312407620886685585817938719511685367599022377944605049820618528727477040651328432441164287700928009173991272086735018786927193285849851864494602954960582509371623225731469101353566797016817513089253857853524362610435597142861497488625670234639024366084175748013837256705599789012493612227785939261873285830952128779605640992021962190471602785819020394222748355408599108187675238908063530694066823999454271176328225690563258136349752198234491233913067672913511934088955844454479626303217709907036260835488981400159310260906293159374420440921658488859414904535633577835300844981857380759375844538390629036164406220129155622782282057712581436387055550865510491373337063408489331689008020337249568364191632174405934610532687379993653305371579964369521427607507937467414489084311605847115119634123775139972327217694142301180054606817636836873909988050742467784403075213443899597292762863865253393126269422605494593855803009670690728742476752307372456534387463348796560181109957175080119550776518008272586177166502360993225568262419995259072173661620819366687170908741729064745188215591990654753505443947708775005620138865989974510641080967973333643707465247851172075376032995534539972922267537361632778492422031066054967122854212259051574009118048904368122131479904258527844272742539762137916426621523573987378703700464966547785614744661521400643070420232545348529463981460077748643693996110461490715053189055636612213654817301144137744755687251944706413725757996389470189173771818654120510686107102892366761831078240830485560656570699832214685826193100609206012275739341023076157699428546072542361952615796966572170692238110164004974003210840970358977922029151986822750744941978628358383674209922512456979550643569824057652919603717610934411776147649856961053211822080040240178935496593263330782898138396253522380772525056213237200172806872628792981930555219379774383179431585819415229435083927681515249624095833812244647450478635576866955691969607805230174338127981625252923713728496979727662174002575852221987918415405668138778930073399241244852275297091777468991233787405867567531433333653102202750543250935838386923704966306895126027688481076662426347042875034438534508345445537111470689533939290203402750973754874867119402438264961292249685560986032773326186948344291248695609043064476948822512181915653142986930142458325322836161343673230041634362687618550848865404169896060914450371360884874676101734912928518809687511984434033944584802226450691942458378467629751641253968305 (by norm_num) qRoots_dim32_tight qSosSq_dim32_tight qSosRem_dim32_tight
    dual_eq_dim32_tight dual_nonneg_check_dim32_tight.1 dual_nonneg_check_dim32_tight.2
    3870747915945485370588343922108377606256661708129613277716155246151501075485053448340388844656380558359054867630443335419500268448151508315383383257753758659118843080285625773112212059852818386031916124047650797180859492393690928713728641998437484783903120560885971883295586107640341804300467333527857185791226108947933604981610676380371935757388258303146946320394354052203550720000000000 (by norm_num) zero_vals_dim32_tight.1 zero_vals_dim32_tight.2
    1 (by norm_num) pShiftRoots_dim32_tight pShiftRem_dim32_tight
    primal_eq_dim32_tight primal_nonneg_check_dim32_tight

theorem hermiteFactor_dim32_tight_le :
    cohnElkiesWitness_dim32_tight.hermiteFactor ≤ (2229117 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 32) (α := 15) (M := 27) (hα := by norm_num)
    (cs := coeffsZ_dim32_tight) (hlen := len_coeffs_dim32_tight)
    (u_num := 312209) (u_den := 10000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 528408388251586933839261906185175802256299479040054191646283518325355690809188186853634353574547403320630891744094161832895187379280916743928416858739713242487516000132085471427909529195993407177500736326971537309454538084688907793321551067469049569405065362609204566101682017537284262384171987714392384363023849733333015474714212571132012277559589267288478574267593016743587687690458473273805845832338726457781941580423761728696981031855203960840925936654158254663047877958260566303942464008673713952077351142265637666655917311839448885213738895023962307575447409068533584771384139782043473341324814144221915924423837297456610373724064530294172353245328339951196251070332714718255773294159031960390974647889459732025183055748794499478182787281107249840993652497571897230076928682731177937859724919167999193117969212569955946192824563645826706791778086105841454052815148769228521426130756571625038864848047063833964204887631528321101861657327923377626951171300358155312407620886685585817938719511685367599022377944605049820618528727477040651328432441164287700928009173991272086735018786927193285849851864494602954960582509371623225731469101353566797016817513089253857853524362610435597142861497488625670234639024366084175748013837256705599789012493612227785939261873285830952128779605640992021962190471602785819020394222748355408599108187675238908063530694066823999454271176328225690563258136349752198234491233913067672913511934088955844454479626303217709907036260835488981400159310260906293159374420440921658488859414904535633577835300844981857380759375844538390629036164406220129155622782282057712581436387055550865510491373337063408489331689008020337249568364191632174405934610532687379993653305371579964369521427607507937467414489084311605847115119634123775139972327217694142301180054606817636836873909988050742467784403075213443899597292762863865253393126269422605494593855803009670690728742476752307372456534387463348796560181109957175080119550776518008272586177166502360993225568262419995259072173661620819366687170908741729064745188215591990654753505443947708775005620138865989974510641080967973333643707465247851172075376032995534539972922267537361632778492422031066054967122854212259051574009118048904368122131479904258527844272742539762137916426621523573987378703700464966547785614744661521400643070420232545348529463981460077748643693996110461490715053189055636612213654817301144137744755687251944706413725757996389470189173771818654120510686107102892366761831078240830485560656570699832214685826193100609206012275739341023076157699428546072542361952615796966572170692238110164004974003210840970358977922029151986822750744941978628358383674209922512456979550643569824057652919603717610934411776147649856961053211822080040240178935496593263330782898138396253522380772525056213237200172806872628792981930555219379774383179431585819415229435083927681515249624095833812244647450478635576866955691969607805230174338127981625252923713728496979727662174002575852221987918415405668138778930073399241244852275297091777468991233787405867567531433333653102202750543250935838386923704966306895126027688481076662426347042875034438534508345445537111470689533939290203402750973754874867119402438264961292249685560986032773326186948344291248695609043064476948822512181915653142986930142458325322836161343673230041634362687618550848865404169896060914450371360884874676101734912928518809687511984434033944584802226450691942458378467629751641253968305) (hSQ := by norm_num)
    (qRoots := qRoots_dim32_tight) (qSq := qSosSq_dim32_tight) (qRem := qSosRem_dim32_tight)
    (hdual_eq := dual_eq_dim32_tight)
    (hsq_nn := dual_nonneg_check_dim32_tight.1) (hrem_nn := dual_nonneg_check_dim32_tight.2)
    (D0 := 3870747915945485370588343922108377606256661708129613277716155246151501075485053448340388844656380558359054867630443335419500268448151508315383383257753758659118843080285625773112212059852818386031916124047650797180859492393690928713728641998437484783903120560885971883295586107640341804300467333527857185791226108947933604981610676380371935757388258303146946320394354052203550720000000000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim32_tight.1) (hQ0 := zero_vals_dim32_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim32_tight) (pRem := pShiftRem_dim32_tight)
    (hprimal_eq := primal_eq_dim32_tight) (hp_nn := primal_nonneg_check_dim32_tight)
    (a := 2229117) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim32_tight {B : Basis 32} (hB : B.det ≠ 0) :
    ∃ v : Vector 32, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((2229117 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 32) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim32_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim32_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim32_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim32_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim32_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim32_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (32 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 32) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

theorem hermiteShortVector_dim32_tight {B : Basis 32} (hB : B.det ≠ 0) {v : Vector 32}
    (hv_ne : v ≠ 0) (hv_in : InLattice B v)
    (hv_min : ∀ u : Vector 32, u ≠ 0 → InLattice B u → squaredNorm v ≤ squaredNorm u) :
    HermiteShortVector 2229117 1000000 B v :=
  hermiteShortVector_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim32_tight hv_ne hv_in hv_min
    (by simpa using hermiteFactor_dim32_tight_le)


/-! ### Dimension 29 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

set_option maxRecDepth 65536

/-- Pure-integer SOS witness in the format `M * F(y) = (A(y)^2 + B(y)^2) * N(y) + R(y)`,
with `N, R` nonnegative-coefficient polynomials. -/
structure CeSosZ where
  M : ℕ
  A : List ℤ
  B : List ℤ
  N : List ℕ
  R : List ℕ

def ceCheckSosZ (F : List ℤ) (w : CeSosZ) : Bool :=
  0 < w.M &&
  (polyTrim (polyScale (w.M : ℤ) F) ==
    polyTrim (polyAdd (polyMul (polyAdd (polyMul w.A w.A) (polyMul w.B w.B))
      (w.N.map Int.ofNat)) (w.R.map Int.ofNat)))

private theorem evalZ_map_nat_nonneg (l : List ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ evalZ (l.map Int.ofNat) t := by
  induction l with
  | nil => simp [evalZ]
  | cons a as ih =>
    rw [List.map_cons, evalZ_cons]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg ht ih)

private theorem ceCheckSosZ_sound (F : List ℤ) (w : CeSosZ) (hchk : ceCheckSosZ F w = true) :
    ∀ y : ℝ, 0 ≤ y → 0 ≤ evalZ F y := by
  simp only [ceCheckSosZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hM, heq⟩
  intro y hy
  have hval := congrArg (fun p => evalZ p y) heq
  rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, evalZ_polyAdd, evalZ_polyMul,
    evalZ_polyAdd, evalZ_polyMul, evalZ_polyMul] at hval
  have hsq : 0 ≤ evalZ w.A y * evalZ w.A y + evalZ w.B y * evalZ w.B y :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hN : 0 ≤ evalZ (w.N.map Int.ofNat) y := evalZ_map_nat_nonneg w.N y hy
  have hR : 0 ≤ evalZ (w.R.map Int.ofNat) y := evalZ_map_nat_nonneg w.R y hy
  have hMpos : (0 : ℝ) < ((w.M : ℤ) : ℝ) := by exact_mod_cast hM
  have hprod : 0 ≤ ((w.M : ℤ) : ℝ) * evalZ F y := by
    rw [hval]
    exact add_nonneg (mul_nonneg hsq hN) hR
  exact nonneg_of_mul_nonneg_right hprod hMpos

private theorem evalZ_polyPow (p : List ℤ) (n : ℕ) (t : ℝ) :
    evalZ (polyPow p n) t = (evalZ p t) ^ n := by
  induction n with
  | zero => simp [polyPow, evalZ]
  | succ n ih =>
    rw [polyPow, evalZ_polyMul, ih, pow_succ']

private theorem evalZ_eq_sum (p : List ℤ) (x : ℝ) :
    evalZ p x = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * x ^ j := by
  induction p with
  | nil => simp [evalZ]
  | cons a as ih =>
    simp only [evalZ, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, pow_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

def polyScaleVarAux (c : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, a :: as => (a * c ^ i) :: polyScaleVarAux c (i + 1) as

def polyScaleVar (c : ℤ) (p : List ℤ) : List ℤ := polyScaleVarAux c 0 p

private theorem evalZ_polyScaleVarAux (c : ℤ) (i : ℕ) (p : List ℤ) (t : ℝ) :
    evalZ (polyScaleVarAux c i p) t = ((c : ℤ) : ℝ) ^ i * evalZ p (((c : ℤ) : ℝ) * t) := by
  induction p generalizing i with
  | nil => simp [polyScaleVarAux, evalZ]
  | cons a as ih =>
    rw [polyScaleVarAux, evalZ_cons, evalZ_cons, ih (i + 1), pow_succ']
    push_cast
    ring

private theorem evalZ_polyScaleVar (c : ℤ) (p : List ℤ) (t : ℝ) :
    evalZ (polyScaleVar c p) t = evalZ p (c * t) := by
  simpa [polyScaleVar] using evalZ_polyScaleVarAux c 0 p t

private theorem polyScaleVarAux_length (c : ℤ) (i : ℕ) (p : List ℤ) :
    (polyScaleVarAux c i p).length = p.length := by
  induction p generalizing i with
  | nil => simp [polyScaleVarAux]
  | cons a as ih => simp [polyScaleVarAux, ih (i + 1)]

private theorem polyScaleVar_length (c : ℤ) (p : List ℤ) :
    (polyScaleVar c p).length = p.length :=
  polyScaleVarAux_length c 0 p

def polyShiftScaleZ (p : List ℤ) (u_num u_den sc : ℕ) : List ℤ :=
  polyScaleVar (sc : ℤ) (polyShiftRat (u_num : ℤ) (u_den : ℤ) p)

private theorem evalZ_polyShiftScaleZ (p : List ℤ) (u_num u_den sc : ℕ) (hden : 0 < u_den)
    (y : ℝ) :
    evalZ (polyShiftScaleZ p u_num u_den sc) y =
      (u_den : ℝ) ^ (p.length - 1) *
        evalZ p ((u_num : ℝ) / (u_den : ℝ) + (sc : ℝ) * y) := by
  unfold polyShiftScaleZ polyShiftRat
  cases p with
  | nil => simp [polyScaleVar, polyScaleVarAux, polyShiftRatAux, evalZ]
  | cons a as =>
    have hp : a :: as ≠ [] := List.cons_ne_nil _ _
    have hdenR : (((u_den : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
    rw [evalZ_polyScaleVar, evalZ_polyShiftRatAux _ _ hdenR (a :: as) hp]
    push_cast
    ring

private theorem evalZ_replicate_zero_append (j : ℕ) (q : List ℤ) (t : ℝ) :
    evalZ (List.replicate j 0 ++ q) t = t ^ j * evalZ q t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, evalZ_cons, ih, pow_succ']
    ring

def polyMobiusLeftGo (N u_num u_den : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | _, acc, [] => acc
  | j, acc, c :: cs =>
    let scale : ℤ := c * ((u_num ^ j * u_den ^ (N - j) : ℕ) : ℤ)
    let mon : List ℤ := List.replicate j 0 ++ polyPow [1, 1] (N - j)
    polyMobiusLeftGo N u_num u_den (j + 1) (polyAdd acc (polyScale scale mon)) cs

def polyMobiusLeftZ (P : List ℤ) (u_num u_den : ℕ) : List ℤ :=
  polyMobiusLeftGo (P.length - 1) u_num u_den 0 [] P

private theorem evalZ_polyMobiusLeftGo (N u_num u_den : ℕ) (j : ℕ)
    (acc : List ℤ) (cs : List ℤ) (t : ℝ) (hlen : j + cs.length ≤ N + 1) :
    evalZ (polyMobiusLeftGo N u_num u_den j acc cs) t =
      evalZ acc t +
        ∑ i ∈ Finset.range cs.length,
          ((cs.getD i 0 : ℤ) : ℝ) * ((u_num : ℝ) * t) ^ (j + i) *
            ((u_den : ℝ) * (1 + t)) ^ (N - (j + i)) := by
  induction cs generalizing j acc with
  | nil => simp [polyMobiusLeftGo]
  | cons c rest ih =>
    simp only [polyMobiusLeftGo, List.length_cons] at hlen ⊢
    rw [ih (j + 1) _ (by omega), evalZ_polyAdd, evalZ_polyScale,
      evalZ_replicate_zero_append, evalZ_polyPow, Finset.sum_range_succ']
    have h1t : evalZ [1, 1] t = 1 + t := by simp [evalZ]
    rw [h1t]
    simp only [evalZ, Int.cast_one, mul_zero, add_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, Int.cast_mul,
      Nat.cast_mul, Nat.cast_pow, mul_pow]
    have hsum :
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : ℤ) : ℝ) * ((u_num : ℝ) ^ (j + 1 + k) * t ^ (j + 1 + k)) *
            ((u_den : ℝ) ^ (N - (j + 1 + k)) * (1 + t) ^ (N - (j + 1 + k))) =
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : ℤ) : ℝ) * ((u_num : ℝ) ^ (j + (k + 1)) * t ^ (j + (k + 1))) *
            ((u_den : ℝ) ^ (N - (j + (k + 1))) * (1 + t) ^ (N - (j + (k + 1)))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : j + 1 + k = j + (k + 1) := by omega
      rw [hk]
    rw [hsum]; push_cast; ring

private theorem evalZ_polyMobiusLeftZ (P : List ℤ) (u_num u_den : ℕ) (hden : 0 < u_den)
    {t : ℝ} (ht : 0 ≤ t) :
    evalZ (polyMobiusLeftZ P u_num u_den) t =
      ((u_den : ℝ) * (1 + t)) ^ (P.length - 1) *
        evalZ P (((u_num : ℝ) * t) / ((u_den : ℝ) * (1 + t))) := by
  unfold polyMobiusLeftZ
  rw [evalZ_polyMobiusLeftGo (P.length - 1) u_num u_den 0 [] P t (by omega)]
  simp only [evalZ, zero_add, Nat.zero_add]
  rw [evalZ_eq_sum, Finset.mul_sum]
  have hden_pos : (0 : ℝ) < (u_den : ℝ) * (1 + t) :=
    mul_pos (by exact_mod_cast hden) (by linarith)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ P.length - 1 := by
    have := Finset.mem_range.mp hj; omega
  rw [div_pow]
  have hpow : ((u_den : ℝ) * (1 + t)) ^ (P.length - 1) =
      ((u_den : ℝ) * (1 + t)) ^ (P.length - 1 - j) * ((u_den : ℝ) * (1 + t)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [hpow]
  field_simp [pow_ne_zero j hden_pos.ne']

private def ce29_a : List ℤ := [684211827746620577686898320714046247663462043309174017519533163281250, -12389792511675787305611988260835794315534755532499423092200601953125, -1093393869831243944730637364194831554301211593071681931399602890625, 27227228718044620550828352755454941119675064565985775124018046875, 759645178119073357326826827423887360067489110245715063304468750, -23453710801826838830188689551707970817141173518487955762984375, -333969617163300161735856993656362999514896413847192820156250, 13058242603834348180993860208015875833410253566553097375000, 103992178411756341293417501561266642488437634423817312500, -5266003585645855105284682991043592794237470438853478125, -24200042471116417309547462403388916492770891736109375, 1681886630027784147436890327027763120089731986490625, 4231622804935819575665671180775551995108341934375, -438210125805481161615397904557742640163932609375, -529763760005281522246438681227796671383424375, 96457545582088100331005879013428428418574375, 32852957735299249628301986704849766731875, -18051659969440191901628478072397626645000, 4557453822305327253209445506949738750, 2918509277217001582135883207126145750, -1888851328954757613630952441183125, -404234750739299622093816830744625, 365702406079080102367689844875, 48141952554689738008048409625, -48028355729575916448620790, -4779196662666371753216025, 4485324907416696861060, 389697726655449673305, -302719111113217200, -23248648770095745, 13279178687079, 891739658695]
private def ce29_len : ce29_a.length = 32 := by decide
private def ce29_P : List ℤ := primalHalfComboZ 27 ce29_a
private def ce29_Q : List ℤ := dualHalfComboZ 27 ce29_a
private def ce29_P0 : ℤ := ce29_P.headD 0
private def ce29_Q0 : ℤ := ce29_Q.headD 0
private def ce29_wP : CeSosZ := ⟨18446744073709551616, [-991394609047, 3085767218203, 8542959402243, -21991283327238, -19735942930585, 44119253727735, 14927711359062, -37732254414120, -1037012499391, 14836889344837, -2696949598945, -2281811013416, 803916925477, 32685262311, -41747801032, 4294967296], [-684673597916, -3640134171926, 10522249597248, 15566725090582, -34603283291463, -19748631892456, 44770910355144, 7172459073830, -26329741328833, 2214460173991, 6745740764148, -1743103517301, -493202720167, 232937597456, -23220266190, 0], [7351226036975332447620050963616466079717627619988901984501176524377534242743071481578692987060224, 883136180453053866532116763328515998011179940576823371957022277744968509099395671853984625832509833216], [24656238076552171691442412825820699779956997077368240832527186233691763208153131904133241433306038747181759856640, 2962049817824689905589705443828025478276158478021079290212910537777778572884987463472560097422369263077163871355535360, 2315528298003464177644064015712068922037685596634547631016645133605419714832623746507854021070969554652196107643256832, 17503158078407924666653432858592644647857677840375668639189148385274430840814427345846624609374681189962648659844661248, 3243928619563011901780414187156571653431203793266914056315792650485406282367117294202002827469490268218820950367404032, 43183096589878504521033362049399098898513341514912139183097722361497949945827623200770862055399427797690604740568678400, 43958267106070722720476306212798245871107382471469698092410288672585199271138952757338850652992739060214310724219961344, 29221820502739117724095809670364403768960149340129919696249406182500735836488841472186282094010069058561511805503406080, 81406515310222940696063853261328817115167194769791883585962271712364572999916094565211438866781543598697364490949754880, 37133502137547333940643447121568722143365714524197289825084035781691365098101667036222878198293441954899087964581658624, 44179689461222582975673630285067345494976772454438384179284166815925139909707411264430342632010981527797119034046021632, 64090618854404917099110553465199928484539973250127909281220863674867612195787254902794500516154252162483140705556365312, 18400601876600740932032786613878576879873527151435990352213115628745557969265457986368901783659414783765751105192984576, 25344322017181185914892312819012638763303546664769813339523668515183788119673062010497052843730552868339228372589608960, 27692814043006723574300682505609957070650100039676181718047218459146393413277669636543236651213884265187385098293477376, 8170498320679418663028937490952275596084977372492884732917792978475558598334214350616062820763620362727210104270094336, 5594386426384853772941450800532331062325569291364101842635778616427752002159530782664342503311145729066591068323053568, 9187545839617518617177419541595094031586128448289999967083737439487422151236315701809097725769270390333330849680850944, 5929261427864451337091260287615407181724316793580867791777557281289239427934108619369032828119337414441625609947840512, 1616533292472280324542554482362962238201854373886701479545552621968319759068742486237445427599220893042357413473157120, 5052515347338365761907631841050696844149639990139937960524977538428082852569899095948923431642872315404613053224845312, 897271761387856776573353883289867455512070672051936324800559563491239117517933652373379294354043823162970758726025216, 2168054649378581189763127258916066243286335371948658976245975764127965005043744545444693263763746685768943825852563456, 479277886938994235234613464471715713820905536205677274653174400183460608157318742446173388310741661730443204950491136, 693317141815315879253048779665947011590701159020354332945687783430562546178889269732274293297763744100011702979919872, 66014315378651067028291805760699116014563281135360497552684499189992931600713329422262102445904990066246562229518336, 142689207047057865742484119304574675896592630432630871230415647978375373277899492056054986817029898158784420069244928, 17915892219335677329341530266966798192589535590770617385848230705251392484091016610518694893454727388266751986761728, 13611212994622350638741579994405068964701948624452069637405976158619437846731414470471152155238376730762276488871936, 5193997275039403814985035569207237490063472590569089783878285731990034749142528866032379893995686925553851936276480, 735214499185332377566925126623115455184103913001731495723026545811669848780998093268415140392192486885019269201920, 37644677416999577739014921867943714355724326493984855891560368109477133080845069278403626036109920773737696722944]⟩
private def ce29_wQR : CeSosZ := ⟨75557863725914323419136, [-138041356605, -8453293267839, 101541152903477, -74832955347819, -526692336916118, 495397796267620, 733954689560790, -810949045079726, -299907718739558, 509303674478359, -37645333249094, -114335937990173, 35557932162074, 3128668207945, -2559519373978, 274877906944], [-251062367386, -24376753688070, 1487918336392, 291904209256248, -233352503796933, -707892595417152, 719235716134918, 554938316774745, -728141145249027, -78870527213108, 281197006193581, -55479906957456, -29915622088745, 12637297646296, -1308557002331, 0], [11269371464996618726538282931882054120506009286344273808926883051079437217981274052124634132319444140032, 9597632073889062559793732530353425849356838993100526570564437753865231828295798299381735298798985412608], [2712793453281054535825996499995958705968846696139338492798562722089150622961084674988125606253276061006951930897891328, 483875810739840902878691988388406066533882859463875215906068183036000577201888242149539063700806408622157403256229199872, 21449662162409242350504633542362842184231894386507837050119685655688309429359478315342409782558606812764972414182459703296, 45343466275206429432089354638497157817880282695417202190032721032785987865832583480050896664994285494569912627766543515648, 132848455240297336429629851159452030139753380657166709175874807470921436736933674686388399027984194732958957841961938059264, 136611678733057137877202943181198412129637580722339900123866924906178045062152903545014321446273653073127718211264073170944, 461835471801367277905665169401173230495468121695117260477420184900378577598918982933320544159263318186818055450782144135168, 32899532253897034678337688565250075739526608779326486550311332838359990715308145707179805640785271889670981617159067664384, 751228078637900591853495524728522482796078691806551261366914717184925025030230683207640433896807372358977024869928865366016, 617411146767075276948159318132149902406620029272499619909823330089046120306775735748612886851651997247142939800462602272768, 386703756372287566516864521055581275717446297953069609168199480228738688565998256995083376507454455014966678921607425032192, 891925991227307103208504661208160931523652124289318130723411011064475892095893977820130296187063082478347916348516940644352, 336316676033210942880573787134517761449113535461003260792463900809311955914293684844309591239667394764658503982274446360576, 409431191916009332270743861671783425616815894286493767517932734874463426476764005929035382322217295277327630799396973576192, 507889201226449883912054650933889378549784246411179413323071757360784998224421716102985159953179939005603147044241339842560, 129108108451346917744445201114216553104652355587254988510249918425248867739369498362512806797439278843098883679015206387712, 168059016096291344774223618910580945763887589535167621708990214716114541892039553521118865938485536466342547464337185832960, 208248840584344973248844460043459168565903927806691519307365999658277056986728877326271354777018314714087373871968883310592, 89185262823661532980493408166311259796208833829080138460276044580849516491491417362398890260557622501646103285905917739008, 73995443315848038974331165140887772975991091369214831379268584561933731953898224836335260128072596332888240642012106194944, 113900043058812720307501790835658709127320341376140201768919819449501538198603120425333731033521072585038555145970925961216, 862768950148024945599795514872994816840447777689729977306223416343141472459895892341566284697382143808689011965523132416, 60516513265890076928032575141329196018081232040190272944729846470898457381887642017757292870852960114700090672909060669440, 6854237866032605781217273871126614641023639502889600254829351936780001313612340173723119494256039857022030313193335685120, 21549369440291700040919259901929025210547423704005773113422907817247853427685251103168092371517913114256795648038814089216, 415821135752157349384879750694979285047366846725935453798557684558059602667967362155478716043854002257266815876066181120, 5051539532631872187846821897307687530873266677708957182854178439180251846141316511350494316511663033216735688826520862720, 894011711797580782191782036962882220068346206111700353626760676711116149172694495453098605868897077143827365734631079936, 501384689512010325608564401288528328888320633732292888929606246108398273535379263639294317497193120383642541496383569920, 234372601676532853994721868093730089388906867395593384498944918516945910842727353716026422744620196328369448437120237568, 37089609427681804896380139515618730675588282272824457275170943490084260392034654396451452864945169168631444875807555584, 2125655931874775789464583047526043539474985766158088954123525880907980490386277096812872576290843479923463226069614592]⟩
private def ce29_wQL : CeSosZ := ⟨268435456, [264769, -2230271, -68351526, -347766253, -533387950, 459993836, 2534166760, 3449140555, 2209347346, 559840273, -99652349, -95940124, -20723902, -1373037, 16384], [390717, 9123282, 37482600, -106693656, -946929475, -2180284285, -2043531619, -96995588, 1483529224, 1366417410, 563851279, 110676197, 7252455, -267122, 0], [4553582917653745241740607610008217470142846289896750628017136742980727523638902249701205217604259545088, 59787026792194601611810080604811263941827316381521711656353045950479190746876780255033113986730133815296, 62280051543548237803782041350170963542072763691266978481281564465091255543407821182869256778358942859264, 12134390483417987603940196032368342200511791328172471704869297902217831484620267490355930596830231920640], [29888415819092804597743063763856056051147962223901224290785010268996594523077343950355513441891037525468774400, 130905804992357680924157736081982368433291975682675052433001200482531872107683964150020689698873958799905914880, 2360019003117359157129814881647528193693906677006088477052703814203689668808364853449532988762649442708445200384, 22508313550384819292379599299032867698603435650358900672715451560904316849239234903061729779505193501332745486336, 147986760785098410331055399505399750847050316584650594514681839335447146503327781267930397394783376517252077584384, 832286037823205979987054358750150829667431940280553672289683608650215523274995076975708140681463016168316850929664, 4110780710501729468687124150138426321175926922529884393308522486346631179226963077533176969408079438701795316072448, 16864459984678746955704455994761824855204375740580494939527104147151602964545151610013115833486529195722828406587392, 56607156780556032865241462067179089038476864219645844857811347610444209420714934852409933520993013247889067521081344, 157955074222409774173065344820364664126134140242915749035428995035648386061265964467818970366572408822549656891293696, 373095195478859438532941488233290366945836501252374823132160517861856383115785959655143945628232766378587675957395456, 754504912021688267333051560022922222930335047281615036928920195420960073327524756527319205652714642972500303951167488, 1314378266429714962523631320746407739186163572366467203160686128385429400100494671258299865050632899060107876027596800, 1979478224576797270298844667100391030218351533480967287192985218797913717454744260825074237882462995856797032916189184, 2582931888369245988634359155548152828605879230732554476453515244398783422428278935888014324854571547652590995668729856, 2922953236530766647462311619037831513277006915671496005855495142682881043640950172507817643199448870300411145719119872, 2867469765105143306022650892528013423883916238454644076844844456752745996517502021490536643979468366377828239869476864, 2434249808009027672118281620603375372653003833200341917715785783450216382395944262527997077608077303917305953194606592, 1782611144454999381269953569662473464376173635446490124784324898626074257900302892314606268849165016466794224451321856, 1120947427391448079407292801193626888610067474070175540957097581486920896910868317293471185559822220100266799002550272, 601410462810133950886491847214073321312270151907950636148662437233636271380316402478543232863747708365526965719924736, 272823892201891911382628509524859896133830808754818874008653366630958095334642359618757380278134203407053770010394624, 103294121234858813585707798406602592114480970215838792910887960386546777899133437801752538551682967986813423377711104, 32042010259653183406203537806857219935342448269084463038805281058627945922536831234863789463994667840740885396455424, 7938802395006264125564932526935306531041747712621418485400970246825199381700518623740074359702150162024534263201792, 1518666321161624330330521016934825901837943464504021374328777618669680671865862028141166511883132983678690889039872, 214379978384746934290825985389535979073090694083348949234691964292292157470459878582491042407856280571575290298368, 20875319347069893947224964230240845162408482380272717398789627767744549005847054587983426352723656679551435538432, 1222006453942735927744313181877365894151510391118039772877251253427480457977299945192412947937651069661824942080, 27593362264660337994348993708322178846010278879333896341373979567878177064495869862340012229159284413686611968, 29295081419803983688883382697575536964944802792245586531412873846259908962064258245867322600814017140915961856, 29233450503458192381393486110461006684333057816088559748137994670305990434566779137985132933691472154365788160]⟩

private noncomputable def ce29_cR : Fin 32 → ℝ := fun k =>
  (ce29_a.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))

private theorem ce29_hprimal_eval (t : ℝ) :
    (laguerreCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR).eval t =
      evalZ ce29_P t := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, ce29_P, primalHalfComboZ, ce29_len,
    evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((27 : ℤ) : ℝ) / 2 = ((29 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce29_cR]

private theorem ce29_hdual_eval (t : ℝ) :
    (laguerreDualCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR).eval t =
      evalZ ce29_Q t := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, ce29_Q, dualHalfComboZ, ce29_len,
    evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((27 : ℤ) : ℝ) / 2 = ((29 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce29_cR]

set_option maxHeartbeats 8000000 in
private theorem ce29_checkP :
    ceCheckSosZ (polyScale (-1) (polyShiftScaleZ ce29_P 465 16 25)) ce29_wP = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce29_checkQR :
    ceCheckSosZ (polyShiftScaleZ ce29_Q 465 16 27) ce29_wQR = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce29_checkQL :
    ceCheckSosZ (polyMobiusLeftZ ce29_Q 465 16) ce29_wQL = true := by
  decide

set_option maxHeartbeats 16000000 in
private theorem ce29_bound_check :
    0 < ce29_P0 ∧
    0 < ce29_Q0 ∧
    (465 : ℕ) ^ 29 * 5000000 ^ 29 * (ce29_P0).toNat ^ 2 * 100000 ^ 29 ≤
      (16 : ℕ) ^ 29 * 31415926 ^ 29 * (ce29_Q0).toNat ^ 2 * 460259 ^ 29 := by
  decide

private theorem ce29_hat_nonneg :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR).eval t := by
  intro t ht
  rw [ce29_hdual_eval]
  let u0 : ℝ := (465 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  by_cases hge : u0 ≤ t
  · let y : ℝ := (t - u0) / 27
    have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
    have hsos := ceCheckSosZ_sound _ ce29_wQR ce29_checkQR y hy
    rw [evalZ_polyShiftScaleZ ce29_Q 465 16 27 (by norm_num) y] at hsos
    have ht_eq : ((((465 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((27 : ℕ) : ℝ) * y) = t := by
      dsimp only [y, u0] at *
      field_simp
      ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce29_Q.length - 1) := pow_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_right hsos hfac
  · have htlt : t < u0 := not_le.mp hge
    let Y : ℝ := t / (u0 - t)
    have hY : 0 ≤ Y := div_nonneg ht (by linarith)
    have hpos_den : 0 < 1 + Y := by
      have : 0 ≤ Y := hY
      linarith
    have hsos := ceCheckSosZ_sound _ ce29_wQL ce29_checkQL Y hY
    rw [evalZ_polyMobiusLeftZ ce29_Q 465 16 (by norm_num) hY] at hsos
    have ht_eq : ((((465 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y))) = t := by
      have hsub : u0 - t ≠ 0 := by linarith [htlt]
      have h1 : 1 + Y = u0 / (u0 - t) := by
        dsimp only [Y]
        field_simp [hsub]
        ring
      have h2 : Y / (1 + Y) = t / u0 := by
        rw [h1]
        dsimp only [Y]
        field_simp [hsub, hu0_pos.ne']
      have h16 : (((16 : ℕ) : ℝ)) ≠ 0 := by norm_num
      have h1Y : (1 + Y) ≠ 0 := by linarith [hpos_den]
      calc ((((465 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y)))
          = ((((465 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (Y / (1 + Y))) := by
            field_simp [h16, h1Y]
        _ = ((((465 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (t / u0)) := by rw [h2]
        _ = t := by
            dsimp only [u0]
            field_simp
            ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < ((((16 : ℕ) : ℝ)) * (1 + Y)) ^ (ce29_Q.length - 1) :=
      pow_pos (mul_pos (by norm_num) hpos_den) _
    exact nonneg_of_mul_nonneg_right hsos hfac

private theorem ce29_hat_zero :
    0 < (laguerreDualCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR).eval 0 := by
  rw [ce29_hdual_eval, evalZ_zero]
  exact_mod_cast ce29_bound_check.2.1

private theorem ce29_fn_nonpos :
    ∀ t : ℝ, (465 : ℝ) / 16 ≤ t →
      (laguerreCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR).eval t ≤ 0 := by
  intro t ht
  rw [ce29_hprimal_eval]
  let u0 : ℝ := (465 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  have ht_u0 : u0 ≤ t := by dsimp only [u0]; linarith
  let y : ℝ := (t - u0) / 25
  have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  have hsos := ceCheckSosZ_sound _ ce29_wP ce29_checkP y hy
  rw [evalZ_polyScale, evalZ_polyShiftScaleZ ce29_P 465 16 25 (by norm_num) y] at hsos
  have ht_eq : ((((465 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((25 : ℕ) : ℝ) * y) = t := by
    dsimp only [y, u0] at *
    field_simp
    ring
  rw [ht_eq] at hsos
  have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce29_P.length - 1) := pow_pos (by norm_num) _
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsos
  have : (((16 : ℕ) : ℝ)) ^ (ce29_P.length - 1) * evalZ ce29_P t ≤ 0 := neg_nonneg.mp hsos
  exact nonpos_of_mul_nonpos_right this hfac

noncomputable def cohnElkiesWitness_dim29_tight : CohnElkiesWitness 29 :=
  mkLaguerreWitness (n := 29) (M := 31) ce29_cR ((465 : ℝ) / 16) (by norm_num)
    ce29_hat_nonneg ce29_hat_zero ce29_fn_nonpos

private theorem ce29_hermiteFactor_eq :
    cohnElkiesWitness_dim29_tight.hermiteFactor =
      Real.sqrt (((465 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce29_P0 : ℝ) /
          (ce29_Q0 : ℝ)) ^ (((29 : ℕ) : ℝ)⁻¹) := by
  unfold cohnElkiesWitness_dim29_tight mkLaguerreWitness CohnElkiesWitness.hermiteFactor
  dsimp only
  have hfn0 : (radialPolyGaussian (laguerreCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR)
      (2 * Real.pi) Real.pi_pos (0 : EuclideanSpace ℝ (Fin 29))) =
      ((ce29_P0 : ℤ) : ℝ) := by
    rw [radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce29_hprimal_eval, evalZ_zero]
    rfl
  have hfhat0 : (𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo (((29 : ℕ) : ℝ) / 2 - 1) 31 ce29_cR)
      (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin 29) → ℂ) 0).re =
      ((ce29_Q0 : ℤ) : ℝ) := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce29_hdual_eval, evalZ_zero]
    rfl
  rw [hfn0, hfhat0]

private theorem ce29_const_le :
    (((465 : ℝ) / 16) / (2 * Real.pi)) *
      (((ce29_P0 : ℝ) /
        (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29)) ≤
      (460259 : ℝ) / 100000 := by
  have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hu0_pi_le : ((465 : ℝ) / 16) / (2 * Real.pi) ≤
      ((465 : ℝ) * 5000000) / ((16 : ℝ) * 31415926) := by
    have h1 : ((465 : ℝ) / 16) / (2 * Real.pi) ≤
        ((465 : ℝ) / 16) / ((31415926 : ℝ) / 5000000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    refine h1.trans_eq ?_
    field_simp
  have hP0_pos : 0 < ce29_P0 := ce29_bound_check.1
  have hQ0_pos : 0 < ce29_Q0 := ce29_bound_check.2.1
  have hboundNat := ce29_bound_check.2.2
  have hP0_toNat : ((ce29_P0.toNat : ℕ) : ℝ) = (ce29_P0 : ℝ) := by
    have : (ce29_P0.toNat : ℤ) = ce29_P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_toNat : ((ce29_Q0.toNat : ℕ) : ℝ) = (ce29_Q0 : ℝ) := by
    have : (ce29_Q0.toNat : ℤ) = ce29_Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hnatR :
      (465 : ℝ) ^ 29 * (5000000 : ℝ) ^ 29 * (ce29_P0 : ℝ) ^ 2 * (100000 : ℝ) ^ 29 ≤
      (16 : ℝ) ^ 29 * (31415926 : ℝ) ^ 29 * (ce29_Q0 : ℝ) ^ 2 * (460259 : ℝ) ^ 29 := by
    have hcast :
        (((465 : ℕ) ^ 29 * 5000000 ^ 29 * ce29_P0.toNat ^ 2 * 100000 ^ 29 : ℕ) : ℝ) ≤
        (((16 : ℕ) ^ 29 * 31415926 ^ 29 * ce29_Q0.toNat ^ 2 * 460259 ^ 29 : ℕ) : ℝ) := by
      exact_mod_cast hboundNat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hP0_toNat, hQ0_toNat] at hcast
    exact hcast
  have hpow_le :
      ((((465 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce29_P0 : ℝ) / (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29)) ^ 29 ≤
      ((460259 : ℝ) / 100000) ^ 29 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 29 * ((29 : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hden1 : (0 : ℝ) < (16 : ℝ) ^ 29 * (31415926 : ℝ) ^ 29 := by positivity
    have hden2 : (0 : ℝ) < (ce29_Q0 : ℝ) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 29 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
    linarith
  have hstep1 :
      (((465 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce29_P0 : ℝ) / (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29) ≤
      (((465 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce29_P0 : ℝ) / (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29) :=
    mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
  have hstep2 :
      (((465 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce29_P0 : ℝ) / (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29) ≤
      (460259 : ℝ) / 100000 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 29 ≠ 0)
    linarith
  exact hstep1.trans hstep2

theorem hermiteFactor_dim29_tight_lt :
    cohnElkiesWitness_dim29_tight.hermiteFactor < (429073 : ℝ) / 200000 := by
  have hP0_pos : (0 : ℝ) < (ce29_P0 : ℝ) := by
    exact_mod_cast ce29_bound_check.1
  have hQ0_pos : (0 : ℝ) < (ce29_Q0 : ℝ) := by
    exact_mod_cast ce29_bound_check.2.1
  have hsq : cohnElkiesWitness_dim29_tight.hermiteFactor ^ 2 < ((429073 : ℝ) / 200000) ^ 2 := by
    rw [ce29_hermiteFactor_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (((ce29_P0 : ℝ) /
        (ce29_Q0 : ℝ)) ^ (((29 : ℕ) : ℝ)⁻¹)) ^ 2 =
        ((ce29_P0 : ℝ) /
          (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [hexp]
    have h1 : (((465 : ℝ) / 16) / (2 * Real.pi)) *
        (((ce29_P0 : ℝ) /
          (ce29_Q0 : ℝ)) ^ ((2 : ℝ) / 29)) ≤
        (460259 : ℝ) / 100000 := ce29_const_le
    have h2 : (460259 : ℝ) / 100000 < ((429073 : ℝ) / 200000) ^ 2 := by norm_num
    linarith
  have hnn : 0 ≤ cohnElkiesWitness_dim29_tight.hermiteFactor :=
    cohnElkiesWitness_dim29_tight.hermiteFactor_pos.le
  have hH : (0 : ℝ) ≤ (429073 : ℝ) / 200000 := by norm_num
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hH] at hsqrt


private def ce31_a : List ℤ := [2395288278614209542100007832664665925194136350732672435856509819140625, -43334789769175152554806725632041219780717963072446477756222973593750, -3587463397704311166182062775548803687304448414683964264071467187500, 87281928663502432110362678107383377816165519216241850685667046875, 2363163497511113070221887263657371254196568908491644867237093750, -71010383579206011102286257783355475007304851967656548746546875, -985795163704019686481019097767500735727382453925581385015625, 37336211601660186159677830756888962411702562299258169546875, 290986157747977439126574583639545515829623104731491850000, -14260783854300070836406410291640316046067284049661034375, -64025524129819172526059677322048370171495580911075000, 4306564522777982792892787244120095879621297827018750, 10416936695133230877979425049180157466896814168750, -1061613668630581591566069318004151518931996396250, -1134018331300838587669069082851207075706690625, 220657844935288627741135136747911059100080000, 31668335688612313721401506534621227630625, -38994215138426959705009488158744202219375, 19447141245108535424242903278774872250, 5950817426042247796918408981073746125, -5533185348546371872993356367898250, -779104968374480366726306586387000, 933377521985991034421901807375, 87697746411315810184839178755, -114350447381272563114709965, -8215941039499366308822960, 10530432240430914145425, 625059514543372876695, -672426834034832604, -34267777356246707, 24902359536782, 1145756398498]
private def ce31_len : ce31_a.length = 32 := by decide
private def ce31_P : List ℤ := primalHalfComboZ 29 ce31_a
private def ce31_Q : List ℤ := dualHalfComboZ 29 ce31_a
private def ce31_P0 : ℤ := ce31_P.headD 0
private def ce31_Q0 : ℤ := ce31_Q.headD 0
private def ce31_wP : CeSosZ := ⟨18446744073709551616, [-1382308338610, 5592984516159, 9285770981917, -34657203069353, -17034458600857, 62056497093243, 7971662119104, -47211932653549, 4095713287701, 16379379488066, -4046422492233, -2179744359925, 888586125224, 12842516158, -40543839545, 4294967296], [-1327746872596, -4498307132410, 17616148128224, 15540831950052, -51494099435804, -14388250038394, 59376300522030, 251407767205, -31007169098822, 5245325033638, 6987211088408, -2164838443755, -424358063374, 234549340733, -23895218444, 0], [8915957560281621124086384924255276156454762323892955464676450424085842256770801238982487229595648, 1134702173628302711790569928552477095885625821053431717313647102393792024563330027173231808935438057472], [90837527300578345685571573636152264546131501235513235956465086540794026577330233045700245483066236205880135647232, 11560492878720940577752215176950890454567131725812148159038771013950079704105661051768868438357561593382087664838115328, 11067983164877711655053431906398019299774414432941639287414164282420121179950015445354395601892628474454527556542529536, 65836493963120964878633671810761008916418341620399000354112104666842328661025197037883912270341711932322703154377392128, 219996600029511177131012708164990257351279237116334107499309646961433300395142931099187522066107289650505012073201664, 166520829216325538358735025928346398502237860219646113135928683070192625596053472612029641322094588239689409193243049984, 136125727010332000289527498307129421767882363536055011928818712384180565353216268242241992934897541255344052354838167552, 138570542590234821375628628570581293361800139519628797044383416002419803783597599901412966513689808907150343399855357952, 281289312581405813885178393931042251659918269780422717862663240640595264723125737463844703076944394400108353286792282112, 82349702039830231422545610866417622243016209605914698286259893848510017520244799942994875726335839881237742674600001536, 183092454117370141805654522118453938857639775456137256942849885736110109210979047346322236138525813389916271209193930752, 201116988623025609976463495164900246284093577389535066714774005088703385870404870421501940736922466029309725282752528384, 26158261842364775503411560018585968664220395872079908266235957318566237619181895900378840819096674661035989283614228480, 98886363156348700449973944682509847176249280767050074262307323992369549696497422761612315341827078851565321616491544576, 83384348270692747700717241939838261646656269924116388961089922436570804748718789542617849923611546857003804824923275264, 12820586855713555004218337579132623454847267688818778934471235741211194214237083706029041809990707287579151727505440768, 28602078899110936082335931059750463204278824956405257099324759947734050549252540754602762118074392856887177934033387520, 30075377451371667567122771046032066631006341264850687092143690107976097435750782099958194663359373959382616407566974976, 8537767461748359272820524766775694664525051491560680464225683622832805787141217037995008767395412303960290125775110144, 11752182417989409925439124675841137442495091617041102733737669138824392054245149111173652763922481997779674018124660736, 10710877682165640999751580171409089146573146705296101998994583284834692987231841483693008797875259524846896827967995904, 2005271734936946490100215418802552719309758211982953565151959504119828909856744788300646955098022661212213290670751744, 4691351201097603321348264812795027364877731453838563885698404472210032153672925993493149939150632314686798232463343616, 181301935730016620222913347460757703526477754504988556550315161683562188178529537102301980261077990210516706129870848, 1274251379673723191129761395067502335605985041331848378622841947676194335962034932564751551547987913494354818513240064, 103666356859457028719340457215674385224547540050503483684135517102327132532611767292127892799843968928107846736805888, 219099067816436971319785969530313446408499908515728170104531115021680427462987358301186555430800728660618198564995072, 47971172894909987295562726211377691628809262531728828639356042435337445397921958683537212281293169005704517997559808, 14437962373413601575840450712064575097403882932513575036226102254263207402709124841621045232294376397613634888400896, 7344850964764421193940582374428337487814292170693621853738345967434946881614920753810080008001373004529890005876736, 1093358174183136344328236841227826807186269451815763401759297443204533715976102058577460690371800104287888486694912, 58036578748244954899765328956166332204895921685460079534538139378534488808702434669143049031697007323196841525248]⟩
private def ce31_wQR : CeSosZ := ⟨18446744073709551616, [-914697864, -33132850824, 874549823099, -1257832296852, -4407042462370, 6342723078198, 5809137895012, -9695891307778, -1687566916327, 5912021652019, -1009319949488, -1295042217911, 506551937755, 25105593828, -35812708757, 4294967296], [-3134040770, -219648425928, 213724567285, 2492488526249, -3272551291358, -5791892340143, 8814113785713, 3993087205726, -8564164957163, 194128846612, 3243797349932, -889292191042, -328711467138, 171470133011, -19626450550, 0], [130002472386957000420912340313714933866538513963527413452359208431180037903417414917707745968166025560064, 113000288647137840461194062616176920078882598241149227875361722484554179033373281207768288189311157796864], [4135940294066270457438032146440844226084510558665051718766905736139953673406061275603290271598476780772963863494656, 540214291427329037754101141461958220966607855383062110013723470701080553906442640580071709835914988372983819291066368, 16994719072070107830611915428413101547076014664963774468930564107775428764056892039189083095992010368095571569153146880, 44145636198986425575603562214228773970468525074882375276095240086140038127319670379766584635362426554958443032495521792, 112604142791129429481219528227190399108358926249041455984161740478424030579804891221577042989804449583185655767773478912, 168501248074491929778066959391190476863152881520474455276646665738747707425467273342306063880994417417852070428552462336, 457735303589474688277807203229298289661434098070626476013754610173692567272314166481201020049436170790891588060484468736, 78702264731601294692956362612331448767484642507200263500381762376343955398870338001032415353981228813526754681388269568, 920173911801770943267994151432683097967004581739050812207150229136816554272454133492556168206244463527197104066336391168, 587764833531136986650711787088292821450207179728824233666226122212292369441335293097735695849840329622754498368388464640, 718570494827915563716566248177396100633478620055681779146975297984250153285261773189565649978454988634990020147476955136, 1191375407164656040586309867381965691550415770462942298844972991246522200154141435615017728283033590498900823035051245568, 231525138640754698318198939044357313237073649527472788010207103505441347906378527622849184126692563428376316934820462592, 811423205578783376583863943857494619865024032430232432695043265218189749204269668478330133866084051612526869065278423040, 770133435626022888612378755902755155123162041187755731023912860783028729401298145393303114867195012624622398707576340480, 36324799224674662182296994259873207314796536583005710985651436086476320135549073911309181220472761655384719713235894272, 455285404618166061746999129669188146915233915964141406236716909887177510767398582902936480559932695471050414819616227328, 391170467229014026697187259375992001494365749732970431742441927796544484183561790341669882207648310618757920237341900800, 9547281088142396247379207509360372032512424268813679618292462274933501772853707280158626615415381227211686432806535168, 259533641388726861609854829734660609408052564153576289959620904487040096499473462632867834410474222110714565102950940672, 150774630725314061331839677983358347004918397458442798981135907523756902155041003074877283448969693262861660994123333632, 89778671503289931461392075816122301202295020071401184980580218074714078062566157104083067971668602391533924688955703296, 103762025645182251440112264414430441330813052742561844746422524739852881424607710770305826851977651132952922510193590272, 24525770602851178030072578225627880277127732909754316143516563014337115064279941431403064836974419700007462560382058496, 37379920026538424725176698943806166368065506374714461414732042094333190753431149088150466553061643502489341234377654272, 8232362814306384874364173765733765531657315437777305240029272986670992670030231977279617878149189894043174847083708416, 8310062971854158167092289256431405282147700487831773390048734430207366215367216966942470833042070899134198243781509120, 2880308971077817303688131045724153427897726738424686126510247165662320433197075412179038981406998202495563729716903936, 615466127029575789470944425388703487455599702429032928144389613204100091281327787382212344350296098404238875804303360, 473980083385321060616215667475184978530186323557158635337893800430352167020643800509174589901788473433470276688936960, 88828966487523238143141905899338712375303922725016917965346988710715052793412464809754599170365945951655739741175808, 5713453345031735083429334208286873946465234165626214440248575407706087357705492544772097258593290106179470776860672]⟩
private def ce31_wQL : CeSosZ := ⟨268435456, [199002, -1453705, -49635115, -259751896, -409922169, 325067632, 1891594525, 2594599622, 1667540824, 426653297, -70603025, -70022208, -15045524, -966355, 16384], [278015, 6697605, 28823282, -73804092, -700668896, -1639395370, -1553222137, -90412864, 1105359466, 1021773828, 421484438, 82839198, 5531991, -180338, 0], [28207395893726572634628572050455728913978364863212784868330334356003558025298559963489745071805032300544, 375133584410893485292988380740378111581602291294197941209415558043371613017369819484520546261318359842816, 388817606691967398542218016482127352626273425911204205865235171317925991915077158154752168582587982282752, 74827917814625288602794590275946346042461317872150761544375118532364584541407287970441839175799402397696], [79520385493830615029069283951829530130448950115462820912277710118099110883891842874737560542750178416393191424, 450931421091349827038671681065592383514605330480926610787819595753312106688378333260033918651410644101146607616, 9086322888225505644230674778501270301182385861399874715848553165620868081576148671504061563723856667613239181312, 83770680237870342527677591446883015580182164578197723700696739946442190650667368497924196491775094452461357760512, 465609807913983624461882563695669641748663632123614726952248736296308631445306573505059127684182134410424197578752, 2156089011256664370861898058231592089589602467855377828520397011616752406725591391741910660348466953792362402283520, 9890178508038499313565205750490292243376507967445297169421477088713975548305927596944015737781706014293316541087744, 41260015644185271071125290805705565189794121114888740419604222449977975299038902476617860721248055274944209654644736, 143034740493300907190402192155582472253524328550212772242503544793790231002737555664191322102898625695179548334751744, 407767371956275816243570829648890397613662395971275850055386090696701203735110490719571239880344046047017230277804032, 973549521959718652197764631841331316487696169144917786768366231799823426530755393494112442497346303664081486141718528, 1979962034018985560455340683685405447217291076277082864219874189735023585150810947648706278534344553902751487887409152, 3463928713332110591581999663950446282121232814145795236254217247446991320209868266431784375417595448878802885773623296, 5237456312108945708315911444470908961845743459404112730458228195492591479337263286652092207426357589767063308775456768, 6858358793710313156841670317152759459242667490813112890266041094562318245719200442022263445988690467777882311220002816, 7783430181874091349053357000866971562928154424343057937175833546238534914502361108385017501314457791282546079753568256, 7651612704168938195966424728349620015637040594048727570712775441334824355939277767589449864158021892906852197611864064, 6503812589865643864764836001530370584354665089238825198419480205752352907043819394042714283030279906530871994304430080, 4763859039475597891752575501898953053342584977922764056289198566975468871014980241135555961969231997300069372505620480, 2991951558865701431636428077505663585105926476794851094710909353663011989671323791884004215704492424404687797230764032, 1600725011655913023781048905490359594384738590807003195323788426766472786429503837338841919699223326234448659142934528, 723838553769252904867015720090134606301397196900736126583180647151416359590409995623063406235927635771719140344070144, 274001279564352005793309460080881653325753836853706589448169802211509979612068865498764956987961651918336453297307648, 85618936021799804785063858083467091695113769758895461493371344192104763313503231922052686309642767802622542411202560, 21561361983941578048912836078774580539942000152082286550035258088048387640828182736609215381787156942466221145587712, 4195723961444079207236795831639932768198597308498329909289994163754394988117414755313118370772330104376548573315072, 587529033993968386177268920374755506619615727379238014484724027829566044163207649933449754450116137568191041765376, 52153559278539797260843889410098106317744780752039721081375434044322325666667037728837774050124884900659555467264, 2150305153069683074307920871847320135892032938776247669331781631954659435696741889453711617149982191946429366272, 22728350246774417568935225564263184818385515869623842787370495892302548655246429881095291087612834949084741632, 78783072715185545646334423927117202157908463691881024757243553301010295036981980334166424477508867365722390528, 77849726684120328657912077942855046918699680284130890863488193294610290935297683524734433998208694946180890624]⟩

private noncomputable def ce31_cR : Fin 32 → ℝ := fun k =>
  (ce31_a.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))

private theorem ce31_hprimal_eval (t : ℝ) :
    (laguerreCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR).eval t =
      evalZ ce31_P t := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, ce31_P, primalHalfComboZ, ce31_len,
    evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((29 : ℤ) : ℝ) / 2 = ((31 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce31_cR]

private theorem ce31_hdual_eval (t : ℝ) :
    (laguerreDualCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR).eval t =
      evalZ ce31_Q t := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, ce31_Q, dualHalfComboZ, ce31_len,
    evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((29 : ℤ) : ℝ) / 2 = ((31 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce31_cR]

set_option maxHeartbeats 8000000 in
private theorem ce31_checkP :
    ceCheckSosZ (polyScale (-1) (polyShiftScaleZ ce31_P 490 16 25)) ce31_wP = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce31_checkQR :
    ceCheckSosZ (polyShiftScaleZ ce31_Q 490 16 29) ce31_wQR = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce31_checkQL :
    ceCheckSosZ (polyMobiusLeftZ ce31_Q 490 16) ce31_wQL = true := by
  decide

set_option maxHeartbeats 16000000 in
private theorem ce31_bound_check :
    0 < ce31_P0 ∧
    0 < ce31_Q0 ∧
    (490 : ℕ) ^ 31 * 5000000 ^ 31 * (ce31_P0).toNat ^ 2 * 100000 ^ 31 ≤
      (16 : ℕ) ^ 31 * 31415926 ^ 31 * (ce31_Q0).toNat ^ 2 * 484057 ^ 31 := by
  decide

private theorem ce31_hat_nonneg :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR).eval t := by
  intro t ht
  rw [ce31_hdual_eval]
  let u0 : ℝ := (490 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  by_cases hge : u0 ≤ t
  · let y : ℝ := (t - u0) / 29
    have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
    have hsos := ceCheckSosZ_sound _ ce31_wQR ce31_checkQR y hy
    rw [evalZ_polyShiftScaleZ ce31_Q 490 16 29 (by norm_num) y] at hsos
    have ht_eq : ((((490 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((29 : ℕ) : ℝ) * y) = t := by
      dsimp only [y, u0] at *
      field_simp
      ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce31_Q.length - 1) := pow_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_right hsos hfac
  · have htlt : t < u0 := not_le.mp hge
    let Y : ℝ := t / (u0 - t)
    have hY : 0 ≤ Y := div_nonneg ht (by linarith)
    have hpos_den : 0 < 1 + Y := by
      have : 0 ≤ Y := hY
      linarith
    have hsos := ceCheckSosZ_sound _ ce31_wQL ce31_checkQL Y hY
    rw [evalZ_polyMobiusLeftZ ce31_Q 490 16 (by norm_num) hY] at hsos
    have ht_eq : ((((490 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y))) = t := by
      have hsub : u0 - t ≠ 0 := by linarith [htlt]
      have h1 : 1 + Y = u0 / (u0 - t) := by
        dsimp only [Y]
        field_simp [hsub]
        ring
      have h2 : Y / (1 + Y) = t / u0 := by
        rw [h1]
        dsimp only [Y]
        field_simp [hsub, hu0_pos.ne']
      have h16 : (((16 : ℕ) : ℝ)) ≠ 0 := by norm_num
      have h1Y : (1 + Y) ≠ 0 := by linarith [hpos_den]
      calc ((((490 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y)))
          = ((((490 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (Y / (1 + Y))) := by
            field_simp [h16, h1Y]
        _ = ((((490 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (t / u0)) := by rw [h2]
        _ = t := by
            dsimp only [u0]
            field_simp
            ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < ((((16 : ℕ) : ℝ)) * (1 + Y)) ^ (ce31_Q.length - 1) :=
      pow_pos (mul_pos (by norm_num) hpos_den) _
    exact nonneg_of_mul_nonneg_right hsos hfac

private theorem ce31_hat_zero :
    0 < (laguerreDualCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR).eval 0 := by
  rw [ce31_hdual_eval, evalZ_zero]
  exact_mod_cast ce31_bound_check.2.1

private theorem ce31_fn_nonpos :
    ∀ t : ℝ, (490 : ℝ) / 16 ≤ t →
      (laguerreCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR).eval t ≤ 0 := by
  intro t ht
  rw [ce31_hprimal_eval]
  let u0 : ℝ := (490 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  have ht_u0 : u0 ≤ t := by dsimp only [u0]; linarith
  let y : ℝ := (t - u0) / 25
  have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  have hsos := ceCheckSosZ_sound _ ce31_wP ce31_checkP y hy
  rw [evalZ_polyScale, evalZ_polyShiftScaleZ ce31_P 490 16 25 (by norm_num) y] at hsos
  have ht_eq : ((((490 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((25 : ℕ) : ℝ) * y) = t := by
    dsimp only [y, u0] at *
    field_simp
    ring
  rw [ht_eq] at hsos
  have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce31_P.length - 1) := pow_pos (by norm_num) _
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsos
  have : (((16 : ℕ) : ℝ)) ^ (ce31_P.length - 1) * evalZ ce31_P t ≤ 0 := neg_nonneg.mp hsos
  exact nonpos_of_mul_nonpos_right this hfac

noncomputable def cohnElkiesWitness_dim31_ce : CohnElkiesWitness 31 :=
  mkLaguerreWitness (n := 31) (M := 31) ce31_cR ((490 : ℝ) / 16) (by norm_num)
    ce31_hat_nonneg ce31_hat_zero ce31_fn_nonpos

private theorem ce31_hermiteFactor_eq :
    cohnElkiesWitness_dim31_ce.hermiteFactor =
      Real.sqrt (((490 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce31_P0 : ℝ) /
          (ce31_Q0 : ℝ)) ^ (((31 : ℕ) : ℝ)⁻¹) := by
  unfold cohnElkiesWitness_dim31_ce mkLaguerreWitness CohnElkiesWitness.hermiteFactor
  dsimp only
  have hfn0 : (radialPolyGaussian (laguerreCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR)
      (2 * Real.pi) Real.pi_pos (0 : EuclideanSpace ℝ (Fin 31))) =
      ((ce31_P0 : ℤ) : ℝ) := by
    rw [radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce31_hprimal_eval, evalZ_zero]
    rfl
  have hfhat0 : (𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo (((31 : ℕ) : ℝ) / 2 - 1) 31 ce31_cR)
      (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin 31) → ℂ) 0).re =
      ((ce31_Q0 : ℤ) : ℝ) := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce31_hdual_eval, evalZ_zero]
    rfl
  rw [hfn0, hfhat0]

private theorem ce31_const_le :
    (((490 : ℝ) / 16) / (2 * Real.pi)) *
      (((ce31_P0 : ℝ) /
        (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31)) ≤
      (484057 : ℝ) / 100000 := by
  have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hu0_pi_le : ((490 : ℝ) / 16) / (2 * Real.pi) ≤
      ((490 : ℝ) * 5000000) / ((16 : ℝ) * 31415926) := by
    have h1 : ((490 : ℝ) / 16) / (2 * Real.pi) ≤
        ((490 : ℝ) / 16) / ((31415926 : ℝ) / 5000000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    refine h1.trans_eq ?_
    field_simp
  have hP0_pos : 0 < ce31_P0 := ce31_bound_check.1
  have hQ0_pos : 0 < ce31_Q0 := ce31_bound_check.2.1
  have hboundNat := ce31_bound_check.2.2
  have hP0_toNat : ((ce31_P0.toNat : ℕ) : ℝ) = (ce31_P0 : ℝ) := by
    have : (ce31_P0.toNat : ℤ) = ce31_P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_toNat : ((ce31_Q0.toNat : ℕ) : ℝ) = (ce31_Q0 : ℝ) := by
    have : (ce31_Q0.toNat : ℤ) = ce31_Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hnatR :
      (490 : ℝ) ^ 31 * (5000000 : ℝ) ^ 31 * (ce31_P0 : ℝ) ^ 2 * (100000 : ℝ) ^ 31 ≤
      (16 : ℝ) ^ 31 * (31415926 : ℝ) ^ 31 * (ce31_Q0 : ℝ) ^ 2 * (484057 : ℝ) ^ 31 := by
    have hcast :
        (((490 : ℕ) ^ 31 * 5000000 ^ 31 * ce31_P0.toNat ^ 2 * 100000 ^ 31 : ℕ) : ℝ) ≤
        (((16 : ℕ) ^ 31 * 31415926 ^ 31 * ce31_Q0.toNat ^ 2 * 484057 ^ 31 : ℕ) : ℝ) := by
      exact_mod_cast hboundNat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hP0_toNat, hQ0_toNat] at hcast
    exact hcast
  have hpow_le :
      ((((490 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce31_P0 : ℝ) / (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31)) ^ 31 ≤
      ((484057 : ℝ) / 100000) ^ 31 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 31 * ((31 : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hden1 : (0 : ℝ) < (16 : ℝ) ^ 31 * (31415926 : ℝ) ^ 31 := by positivity
    have hden2 : (0 : ℝ) < (ce31_Q0 : ℝ) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 31 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
    linarith
  have hstep1 :
      (((490 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce31_P0 : ℝ) / (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31) ≤
      (((490 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce31_P0 : ℝ) / (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31) :=
    mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
  have hstep2 :
      (((490 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce31_P0 : ℝ) / (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31) ≤
      (484057 : ℝ) / 100000 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 31 ≠ 0)
    linarith
  exact hstep1.trans hstep2

theorem hermiteFactor_dim31_ce_lt :
    cohnElkiesWitness_dim31_ce.hermiteFactor < (220013 : ℝ) / 100000 := by
  have hP0_pos : (0 : ℝ) < (ce31_P0 : ℝ) := by
    exact_mod_cast ce31_bound_check.1
  have hQ0_pos : (0 : ℝ) < (ce31_Q0 : ℝ) := by
    exact_mod_cast ce31_bound_check.2.1
  have hsq : cohnElkiesWitness_dim31_ce.hermiteFactor ^ 2 < ((220013 : ℝ) / 100000) ^ 2 := by
    rw [ce31_hermiteFactor_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (((ce31_P0 : ℝ) /
        (ce31_Q0 : ℝ)) ^ (((31 : ℕ) : ℝ)⁻¹)) ^ 2 =
        ((ce31_P0 : ℝ) /
          (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [hexp]
    have h1 : (((490 : ℝ) / 16) / (2 * Real.pi)) *
        (((ce31_P0 : ℝ) /
          (ce31_Q0 : ℝ)) ^ ((2 : ℝ) / 31)) ≤
        (484057 : ℝ) / 100000 := ce31_const_le
    have h2 : (484057 : ℝ) / 100000 < ((220013 : ℝ) / 100000) ^ 2 := by norm_num
    linarith
  have hnn : 0 ≤ cohnElkiesWitness_dim31_ce.hermiteFactor :=
    cohnElkiesWitness_dim31_ce.hermiteFactor_pos.le
  have hH : (0 : ℝ) ≤ (220013 : ℝ) / 100000 := by norm_num
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hH] at hsqrt
private def ce21_a : List ℤ := [72949501201381560893915826326597680205477525726838911156250, -1452686104008246729244958832348811325311421241489505031250, -153346342211986551293771413439047971831503160657895546875, 4695323957266121182638071619185515063640444245957567500, 131893866237650073864125573607197890317970514450883750, -5107029693844724032071879538008010995202773776431875, -71425628613873415816696191205468471269724805446875, 3643484205864132483812587856501541136683563124375, 26925100180740255303425962769732815049628084000, -1836996857700201158699533061118339510787764000, -7493880183889634732698590943660968008347500, 733411171235995512640540006160727436023000, 1493643272322072688087659897276433165500, -234184937707794259706172228655386181875, -177019137112670063320877641742593725, 62761566106621073691558571341379050, -3561694091301516659008208714025, -13935562620217214799001034931075, 8351553996434944906580621925, 2663363998005588685631809440, -2171667279704231146342050, -418318196921266629970710, 331599653460404144205, 55304813317387069926, -30955065691226571, -5263796504134938, 1634115550690, 352920895667]
private def ce21_len : ce21_a.length = 28 := by decide
private def ce21_P : List ℤ := primalHalfComboZ 19 ce21_a
private def ce21_Q : List ℤ := dualHalfComboZ 19 ce21_a
private def ce21_P0 : ℤ := ce21_P.headD 0
private def ce21_Q0 : ℤ := ce21_Q.headD 0
private def ce21_wP : CeSosZ := ⟨18446744073709551616, [381214942895, -3352265484185, -1725882919652, 14247332330057, 1389046138811, -17741809301907, 1929865801044, 8812515560045, -2362461089821, -1599636385407, 679585495170, 23268639793, -39386506596, 4294967296], [982393700378, 1311092756100, -8283522277524, -2258558809119, 17653671834185, -511170331438, -14075545511025, 2707005002214, 4409994590258, -1448231078064, -369926381754, 203547214164, -21698637832, 0], [27612119220977826681896755737880398890243831234680809729615197416497190950353764352, 2063177784341697428835789864247424219026011899300291640149109714327009723575093176565760], [1235283692919615129999256588505758076855078075926609179215722606927918391877403961793207396921769984, 92300426167512392831794222785897196333336398036134076120996374687641584585492933919762090262378431119360, 1668232613958632057597416920286846623241056547256948134971642064587471268987530917299022770105219022848, 385223122174608381263857971055062315571755536470219757072310710399418772259691031351833457232102060720128, 309608072260662335541198485027698849411299899916385439020671417493239337708438306668355986055065512181760, 490111857724786821759336291932092224321615179778492108945920895453793222716513403413686634791308454002688, 888229063839483406772840955388649158865501967421341744044118672845201393438674482045717108875928868487168, 187023566088031225629384342625971426611720314522654817941728174133736834889537371185925058627261620551680, 686926524865612560033308489404327431522278238433227460149177768650786926927930703898495240409517603684352, 685649670134074236026076422466713012068062586042931288419746783837344657633835706477109891685173740699648, 57573600624295972426586229137319928723502948648873573991096956764239750284416466592715266756938081239040, 342420534056548185352105514359256921823409577601853441650681936868756786970539358648870308888565388410880, 260884806535330841183076664657672275219428402904155681146801911466588596666393618756037462226004095270912, 47214887353201439968035534017387654978244827319362671329593178535130067694897224219129584097504463421440, 54349018055150912421519929316128242221136438327301032835390319636243965134797332471214334983237921669120, 83002502137711805769972134426099533221848120896964807680411089500535676736279404121072492133981920165888, 57506034387373489727396768185853317497303194644458438444749048852561124620770989642526525451323941322752, 20282083949831490421939656492876682942779990742952069444716140938748152605962365945212821330611666944000, 45816435845035730671578180781119892510950785824039414273215329489096539696967515880136392983986703433728, 119110133732103756193675741446324621720583278095830225669998638716857816132703285180074214332108374016, 17642760213107478678475843310411994303174638210392850013006818246293723222755042285118503733117023420416, 416871685557061708779304535038500685734368438423174402364997054553721338013165718311106748861799989248, 4127557089402437292458524876985688192859024224501300160393016118904973077459297925743863327479620960256, 768254776672082665459448660719481376803299853307817362036671566107902062909541463065685583348633698304, 400955474872014563772029862946517444923746413332894401030303956310549879954113381698703827822316617728, 184801332742015576929388080886792790541259800188953600345181490170314169707628662655802359801817595904, 28114317216733777836369091996533452290513853448278322007569129051721504561025543898722061820769599488, 1533307010909473006862736352997158350981960437025436284585594786137254041472952403564476711661731840]⟩
private def ce21_wQR : CeSosZ := ⟨4503599627370496, [-228883, -1292084936, -14926645522, 29103585270, 44461149621, -77133243309, -26165133191, 66702067373, -7532661825, -19263557803, 6817756993, 685120640, -591439553, 67108864], [55907641, 4979343270, -8288688664, -31680097843, 54285990256, 40886220847, -82463354285, -5733858023, 42232111030, -9898458332, -5676088942, 2634576808, -291408303, 0], [31465829723188320059182221852722577923756929434560008461577056628158189735936667850637312, 27048248746929036241344895332662965288135511547919494307034939666876877356680882455314432], [3028949058151228851512127988768260773355114365822080097215764625608960807251032104944035237462016, 602376079910214763244019758966955720576582841465893470802895611728021186355135225150291846709116928, 33288802268684209857242723449958373568794425655005443521121519087899897938431897981649633432060297216, 34404087066529178973758671311075111053712883988891160552151854824997990786969729921169672681327427584, 174894123233119762598515610321020684898572459531486494746068100950756292856798001225714680184623333376, 5287812885141073094843742886357358495401081206024073227277273272797994522288173531803762720942063616, 378892519476880118798909182000223428660492090810269522406625304840885496957790874573988902322076385280, 271251632511682371429723075104888139841238182832199028360297628984767850187548225319071617588123402240, 282805773639908706510941192602092244111484619713057719898767402865702550375841146479136946791351582720, 489165204841739347780074191295955955898455385001865295703748781642301088653056363573420957993841721344, 111401617265350101968246177774235089133364500663572963443266603485051954027976774194529094312252145664, 261050558715107691105106594019989287989829091127487979067748052417184404932879493600226872458404167680, 254090543353480672761073421577838862049525962285648077578146829589592258477075849506885501657523683328, 41839803396923510963810232504590757957059089245816674203651411776253255571672743244912228116302135296, 80111032619417650945962291247628095144462758273697132705693609340288746458877315165731097261914456064, 86817169933888971494725905687332632014772883168661383573806105056514221332203244831640095548906668032, 49108247634111025422470643860701216009708785995942801736400241388906858178647622026901226612968128512, 36566142024855330978301809234848163813832411199237756211672491359077847732934444596716642384509665280, 57474697673239692117680487102112461161245774466917870326479159319452363040855535968503037294618345472, 1672941656610980416786894677410204816774527916058006237263127981915686674679188633383854426839580672, 27376220890177475936639592933754687287988217978989470221895692043063593139323021796198772460427935744, 2317154970022663124003575241655720961207146930588966365773193500340947628136246817311034562792390656, 7872552382932417248693594240739359555441486462220226788700877190994217520299225437165529706247749632, 1659005648885847753954490632701050521507930106136067647413705696805308811075529756603678872756551680, 917046841402022622803273179725977606789391427597878400652969357951107851058681081900621649638588416, 490731334113936450320193872193852618046691911355936183177708464522569621704522020051730068714553344, 81177260051633583060474197792880255075356670078442708853518787517922977413657896304446571248877568, 5005907380492123632286691616776063406895443494247984989538797529565320492108518657196468224393216]⟩
private def ce21_wQL : CeSosZ := ⟨268435456, [-421137, -6723009, -18856761, 58636685, 358541958, 658245218, 543877591, 147865338, -75642886, -66122119, -17000341, -1387230, 16384], [165963, -2889093, -44872455, -170246121, -220462037, 64513092, 469011841, 520226701, 266568780, 63723981, 4537094, -350470, 0], [11946147297694366050822900303150130264594916552987438412146751626589272333486876677636096, 128744536910415651888113992872685732979923884775026119035031544119543909310522239253217280, 109159103216721375441892835207349056835703196475109970210635431690803428066801462636707840, 21322959279822501440844168858012871758395942798357247335514251133244335877273703948484608], [222965712440260366413319417137217723642977016981129223594572028369884570628567882062081925578752, 7509251331629754261619321070325463635419242503775835632703767566866770459203427105654504477949952, 116769620498735555987725839657400565276933190557576303929817215167377389809269833725438620017360896, 1139214619311648627995381582342671676626202844529224257782918455583904552697769596195832525460865024, 7811788650866584035784449118151017972784236000115654070222315560914916816526252625202631024593338368, 40235105259826834952025220980850773295317575063202516658649590115641412724418882057124246792668446720, 162249847278989404344090844716892259847563169101623267154916572173483164607416564730368476546468937728, 526961703923319597594484974675751515591802158480801543024763022318003406374811823476163573857698971648, 1405488713699087706457918700168599076599152968400788875535649149886421116771265319944312335059575111680, 3119414699227162039814485743179784666549271321950604635589092833177533196120017974669992051542170009600, 5813542394902416171177434882873639696290337918059771085841163134549386040653851600065605555310624243712, 9152770341904824350868866193061502721479887747333089378629118803941854132043420783453263982127969468416, 12217436471327817868244132719642068833793017913425485102688614994648816241485719758756128330476874104832, 13847420332853113495747986043941337210128029015955218488646095905376381281375691991228190609559596826624, 13319778020042108611082763424963514995436265418683004644768615453754869689813037426695214005862870810624, 10846183295528521477525345210794205577037176043078918968458111742962398268502041233456766726298084048896, 7442040657656957347316318697852675395236483514675516852368523378670595520040553899758721814456627625984, 4272199192314361983253844947022074769557711825454014149175027431397665185996566445374532231430911557632, 2031097128224602527219683104412157906203801209511355856878149646703094447486388757776740252693460680704, 788371139071973758829038350177248348059585227121878194534405782265590379692407641482924945970097553408, 244865392760282757916485853510891492883666429927820353463602386758315532144613541573160052586975330304, 59117538990934600792955578548714912097469381464977443743055752128809649602146361429333975230668865536, 10613948765629798327510789316435246470793959399395186874159059342798656501759701014220363363944235008, 1315227069561026109270672124834691536144719236250549486073604255213827556457800753714269957287575552, 96492990228024828928398636441687258798209571702511285797084459664955613185650733191485605701222400, 2463923127151699069552733072328427644356636905791070255485541437866844002656208770050144912539648, 138775010382089694111532338107895783282338930405243364839534755789957099620071469424444725788672, 138473588794337570122372002821108995014158860565101507982755901042457246533998588300042507911168]⟩

private noncomputable def ce21_cR : Fin 28 → ℝ := fun k =>
  (ce21_a.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))

private theorem ce21_hprimal_eval (t : ℝ) :
    (laguerreCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR).eval t =
      evalZ ce21_P t := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, ce21_P, primalHalfComboZ, ce21_len,
    evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((19 : ℤ) : ℝ) / 2 = ((21 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce21_cR]

private theorem ce21_hdual_eval (t : ℝ) :
    (laguerreDualCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR).eval t =
      evalZ ce21_Q t := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, ce21_Q, dualHalfComboZ, ce21_len,
    evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((19 : ℤ) : ℝ) / 2 = ((21 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce21_cR]

set_option maxHeartbeats 8000000 in
private theorem ce21_checkP :
    ceCheckSosZ (polyScale (-1) (polyShiftScaleZ ce21_P 368 16 20)) ce21_wP = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce21_checkQR :
    ceCheckSosZ (polyShiftScaleZ ce21_Q 368 16 22) ce21_wQR = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce21_checkQL :
    ceCheckSosZ (polyMobiusLeftZ ce21_Q 368 16) ce21_wQL = true := by
  decide

set_option maxHeartbeats 16000000 in
private theorem ce21_bound_check :
    0 < ce21_P0 ∧
    0 < ce21_Q0 ∧
    (368 : ℕ) ^ 21 * 5000000 ^ 21 * (ce21_P0).toNat ^ 2 * 100000 ^ 21 ≤
      (16 : ℕ) ^ 21 * 31415926 ^ 21 * (ce21_Q0).toNat ^ 2 * 364288 ^ 21 := by
  decide

private theorem ce21_hat_nonneg :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR).eval t := by
  intro t ht
  rw [ce21_hdual_eval]
  let u0 : ℝ := (368 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  by_cases hge : u0 ≤ t
  · let y : ℝ := (t - u0) / 22
    have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
    have hsos := ceCheckSosZ_sound _ ce21_wQR ce21_checkQR y hy
    rw [evalZ_polyShiftScaleZ ce21_Q 368 16 22 (by norm_num) y] at hsos
    have ht_eq : ((((368 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((22 : ℕ) : ℝ) * y) = t := by
      dsimp only [y, u0] at *
      field_simp
      ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce21_Q.length - 1) := pow_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_right hsos hfac
  · have htlt : t < u0 := not_le.mp hge
    let Y : ℝ := t / (u0 - t)
    have hY : 0 ≤ Y := div_nonneg ht (by linarith)
    have hpos_den : 0 < 1 + Y := by
      have : 0 ≤ Y := hY
      linarith
    have hsos := ceCheckSosZ_sound _ ce21_wQL ce21_checkQL Y hY
    rw [evalZ_polyMobiusLeftZ ce21_Q 368 16 (by norm_num) hY] at hsos
    have ht_eq : ((((368 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y))) = t := by
      have hsub : u0 - t ≠ 0 := by linarith [htlt]
      have h1 : 1 + Y = u0 / (u0 - t) := by
        dsimp only [Y]
        field_simp [hsub]
        ring
      have h2 : Y / (1 + Y) = t / u0 := by
        rw [h1]
        dsimp only [Y]
        field_simp [hsub, hu0_pos.ne']
      have h16 : (((16 : ℕ) : ℝ)) ≠ 0 := by norm_num
      have h1Y : (1 + Y) ≠ 0 := by linarith [hpos_den]
      calc ((((368 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y)))
          = ((((368 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (Y / (1 + Y))) := by
            field_simp [h16, h1Y]
        _ = ((((368 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (t / u0)) := by rw [h2]
        _ = t := by
            dsimp only [u0]
            field_simp
            ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < ((((16 : ℕ) : ℝ)) * (1 + Y)) ^ (ce21_Q.length - 1) :=
      pow_pos (mul_pos (by norm_num) hpos_den) _
    exact nonneg_of_mul_nonneg_right hsos hfac

private theorem ce21_hat_zero :
    0 < (laguerreDualCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR).eval 0 := by
  rw [ce21_hdual_eval, evalZ_zero]
  exact_mod_cast ce21_bound_check.2.1

private theorem ce21_fn_nonpos :
    ∀ t : ℝ, (368 : ℝ) / 16 ≤ t →
      (laguerreCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR).eval t ≤ 0 := by
  intro t ht
  rw [ce21_hprimal_eval]
  let u0 : ℝ := (368 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  have ht_u0 : u0 ≤ t := by dsimp only [u0]; linarith
  let y : ℝ := (t - u0) / 20
  have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  have hsos := ceCheckSosZ_sound _ ce21_wP ce21_checkP y hy
  rw [evalZ_polyScale, evalZ_polyShiftScaleZ ce21_P 368 16 20 (by norm_num) y] at hsos
  have ht_eq : ((((368 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((20 : ℕ) : ℝ) * y) = t := by
    dsimp only [y, u0] at *
    field_simp
    ring
  rw [ht_eq] at hsos
  have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce21_P.length - 1) := pow_pos (by norm_num) _
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsos
  have : (((16 : ℕ) : ℝ)) ^ (ce21_P.length - 1) * evalZ ce21_P t ≤ 0 := neg_nonneg.mp hsos
  exact nonpos_of_mul_nonpos_right this hfac

noncomputable def cohnElkiesWitness_dim21_ce : CohnElkiesWitness 21 :=
  mkLaguerreWitness (n := 21) (M := 27) ce21_cR ((368 : ℝ) / 16) (by norm_num)
    ce21_hat_nonneg ce21_hat_zero ce21_fn_nonpos

private theorem ce21_hermiteFactor_eq :
    cohnElkiesWitness_dim21_ce.hermiteFactor =
      Real.sqrt (((368 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce21_P0 : ℝ) /
          (ce21_Q0 : ℝ)) ^ (((21 : ℕ) : ℝ)⁻¹) := by
  unfold cohnElkiesWitness_dim21_ce mkLaguerreWitness CohnElkiesWitness.hermiteFactor
  dsimp only
  have hfn0 : (radialPolyGaussian (laguerreCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR)
      (2 * Real.pi) Real.pi_pos (0 : EuclideanSpace ℝ (Fin 21))) =
      ((ce21_P0 : ℤ) : ℝ) := by
    rw [radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce21_hprimal_eval, evalZ_zero]
    rfl
  have hfhat0 : (𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo (((21 : ℕ) : ℝ) / 2 - 1) 27 ce21_cR)
      (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin 21) → ℂ) 0).re =
      ((ce21_Q0 : ℤ) : ℝ) := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce21_hdual_eval, evalZ_zero]
    rfl
  rw [hfn0, hfhat0]

private theorem ce21_const_le :
    (((368 : ℝ) / 16) / (2 * Real.pi)) *
      (((ce21_P0 : ℝ) /
        (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21)) ≤
      (364288 : ℝ) / 100000 := by
  have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hu0_pi_le : ((368 : ℝ) / 16) / (2 * Real.pi) ≤
      ((368 : ℝ) * 5000000) / ((16 : ℝ) * 31415926) := by
    have h1 : ((368 : ℝ) / 16) / (2 * Real.pi) ≤
        ((368 : ℝ) / 16) / ((31415926 : ℝ) / 5000000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    refine h1.trans_eq ?_
    field_simp
  have hP0_pos : 0 < ce21_P0 := ce21_bound_check.1
  have hQ0_pos : 0 < ce21_Q0 := ce21_bound_check.2.1
  have hboundNat := ce21_bound_check.2.2
  have hP0_toNat : ((ce21_P0.toNat : ℕ) : ℝ) = (ce21_P0 : ℝ) := by
    have : (ce21_P0.toNat : ℤ) = ce21_P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_toNat : ((ce21_Q0.toNat : ℕ) : ℝ) = (ce21_Q0 : ℝ) := by
    have : (ce21_Q0.toNat : ℤ) = ce21_Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hnatR :
      (368 : ℝ) ^ 21 * (5000000 : ℝ) ^ 21 * (ce21_P0 : ℝ) ^ 2 * (100000 : ℝ) ^ 21 ≤
      (16 : ℝ) ^ 21 * (31415926 : ℝ) ^ 21 * (ce21_Q0 : ℝ) ^ 2 * (364288 : ℝ) ^ 21 := by
    have hcast :
        (((368 : ℕ) ^ 21 * 5000000 ^ 21 * ce21_P0.toNat ^ 2 * 100000 ^ 21 : ℕ) : ℝ) ≤
        (((16 : ℕ) ^ 21 * 31415926 ^ 21 * ce21_Q0.toNat ^ 2 * 364288 ^ 21 : ℕ) : ℝ) := by
      exact_mod_cast hboundNat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hP0_toNat, hQ0_toNat] at hcast
    exact hcast
  have hpow_le :
      ((((368 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce21_P0 : ℝ) / (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21)) ^ 21 ≤
      ((364288 : ℝ) / 100000) ^ 21 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 21 * ((21 : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hden1 : (0 : ℝ) < (16 : ℝ) ^ 21 * (31415926 : ℝ) ^ 21 := by positivity
    have hden2 : (0 : ℝ) < (ce21_Q0 : ℝ) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 21 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
    linarith
  have hstep1 :
      (((368 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce21_P0 : ℝ) / (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21) ≤
      (((368 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce21_P0 : ℝ) / (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21) :=
    mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
  have hstep2 :
      (((368 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce21_P0 : ℝ) / (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21) ≤
      (364288 : ℝ) / 100000 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 21 ≠ 0)
    linarith
  exact hstep1.trans hstep2

theorem hermiteFactor_dim21_ce_lt :
    cohnElkiesWitness_dim21_ce.hermiteFactor < (190864 : ℝ) / 100000 := by
  have hP0_pos : (0 : ℝ) < (ce21_P0 : ℝ) := by
    exact_mod_cast ce21_bound_check.1
  have hQ0_pos : (0 : ℝ) < (ce21_Q0 : ℝ) := by
    exact_mod_cast ce21_bound_check.2.1
  have hsq : cohnElkiesWitness_dim21_ce.hermiteFactor ^ 2 < ((190864 : ℝ) / 100000) ^ 2 := by
    rw [ce21_hermiteFactor_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (((ce21_P0 : ℝ) /
        (ce21_Q0 : ℝ)) ^ (((21 : ℕ) : ℝ)⁻¹)) ^ 2 =
        ((ce21_P0 : ℝ) /
          (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [hexp]
    have h1 : (((368 : ℝ) / 16) / (2 * Real.pi)) *
        (((ce21_P0 : ℝ) /
          (ce21_Q0 : ℝ)) ^ ((2 : ℝ) / 21)) ≤
        (364288 : ℝ) / 100000 := ce21_const_le
    have h2 : (364288 : ℝ) / 100000 < ((190864 : ℝ) / 100000) ^ 2 := by norm_num
    linarith
  have hnn : 0 ≤ cohnElkiesWitness_dim21_ce.hermiteFactor :=
    cohnElkiesWitness_dim21_ce.hermiteFactor_pos.le
  have hH : (0 : ℝ) ≤ (190864 : ℝ) / 100000 := by norm_num
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hH] at hsqrt

/-! ### Dimension 20 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

/-! ### Dimension 20 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

/-! ### Dimension 20 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

/-! ### Dimension 20 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

private def ce20_a : List ℤ := [17935066480743850809213571515172132602542707892551680000000, -370181075478189062199185943783500303925070044069888000000, -39137788243955695082977504583036894416947545899008000000, 1264450474680081108205157147456080977246742904832000000, 34397048296508931386580124310720787210414587904000000, -1418864259706153753605785062950986013619519488000000, -18947158124719838571392323980344672980146585600000, 1048015857139505429698665602140716396026265600000, 7156273880586308294762469828853273460736000000, -545289228297267680249429209949542337740800000, -1942851338024240473637206730551905484800000, 225021434442254421221993095426348154880000, 348390245441464246107693907464683520000, -74145513675784843366103322533560320000, -22183811753170482894485009203200000, 20636495709693625643377785569280000, -10623447992720663481853830758400, -4753090825012667716030719590400, 5030225793122847185240064000, 952395622920744795271987200, -1278296514724308000768000, -156232814134919440343040, 230067880571768279040, 21433589130722408640, -27735641294175360, -2073558791659320, 2072471340132, 139542616051]
private def ce20_len : ce20_a.length = 28 := by decide
private def ce20_P : List ℤ := primalHalfComboZ 18 ce20_a
private def ce20_Q : List ℤ := dualHalfComboZ 18 ce20_a
private def ce20_P0 : ℤ := ce20_P.headD 0
private def ce20_Q0 : ℤ := ce20_Q.headD 0
private def ce20_wP : CeSosZ := ⟨4503599627370496, [5686947823, -42335082034, -33434738923, 190490875936, 43396648994, -251527120415, 8719400815, 133568602751, -29796071158, -26311163010, 10154571569, 560166823, -635313317, 67108864], [12061242484, 20946974401, -107605383766, -48859932157, 243212450656, 17200166526, -206139237752, 27777647957, 69219471331, -20207821575, -6448436294, 3212678762, -334623458, 0], [11164370129500634041264242347988985971983433910178176689068755488827734954237493248, 815767017414553890366714385415649828649691261480162011039430557755287152016781278707712], [72912377306999886369611331388136583110521389124294409846115310085601546719390122698563171385344, 5327629286386545658607494884928924868224409429784050905009501864424731728714914711140178565873532928, 722314892930557518350173999627740200158027596186080651063519228697652489739835617414475994181402624, 22241847575669559958623572416917783403312711126818402744691547142305227466539984580112397816658132992, 20669641935505047621698235779788012488762196549951619886767784885890692164610005334184791856975446016, 26469745088258525730758113202320605878685874905166778350558468661820238051741334757806694659598057472, 54991057010731076972464576311875159999664081567024297598099604432160861470950739731508415347994656768, 17271410063776129516178147253919965312232407133605385808024788012080212001513257659296819323202437120, 39186840717252012332665883551973368520563646443127509429443595827452072853529518445574439441212112896, 44747147429726289786657733628299716782257754742089406909694995520229386822234932084064357447731511296, 8093178040210881158601192658796879196196852847398861885104984424048131505513983380518313035412013056, 20034251322232312391715139942804487254352034978696652411550366232646558620068023109907401411045359616, 17235677665674571141098508675870421754094851774327980672948463040629652872197187559665230561111179264, 4198944591285029087659863533872570537090722088237576552911136029126376007452587258206744707074097152, 1501180334012066680853978085702505915702255187570280632975919077178066189458663784700524808170897408, 4555458080306404588013807043143882708651603006066783423833767246646158959280746323058749072522346496, 5345840277925574707111717668808078791813084414517996159213791261514220002539909857139360892702425088, 98358250203852071528018976784134456094936990500463748523213140102645610418160394490065819940159488, 3587019079357852796450998865781379197479520171980921249514472981369776734669000144843351286735699968, 682654066290032385109124126984268169969245296427836463997067276014201455208463720127002733426245632, 1556257380534404803437847693365016074629722490399247099780437046267512508788425025774849312258260992, 140823934974343186858855614847268618344944960950688130648470080780813519364723464826938075356594176, 371631910000714658110313843512131242968172907775574243229129430845144282859604043874403530565484544, 50982662792718921648444695289406973185947729528290052963856987801655668522725417247567349970632704, 44575081113226150930279387634149027031948905036212337352306732114676419181978559955124110594408448, 17427856052116302958236338709634578744557728290383088523856913237673083335398549884741001133686784, 2585370314836130285949135046502681076022233617333234941512325040841213981947687101841405592469504, 134789774591220118606994641983665869894723847057152296492573955468557228666797755798140483534848]⟩
private def ce20_wQR : CeSosZ := ⟨18446744073709551616, [-91995167, -64826785934, -826090353688, 1548425178096, 2621215927050, -4332564654133, -1707926469475, 3950912643981, -367321482588, -1202872619479, 415043444212, 46998777992, -37939860073, 4294967296], [3831224696, 265188964395, -425964518283, -1804504296221, 2972834727400, 2518144777813, -4759881104697, -491176169045, 2564904891316, -569831364923, -364442582376, 165929357158, -18363652571, 0], [12081434981460007110420891705901863408848173367277931811190358937362930029025341195943936, 10694700782722699594778383536110325173130135863578450839739026429327837371602336665829376], [7805836611740594277292190763818272597732000026419438156556626624261675239193023585250685162597908480, 1092631040897087213468999286967979651326264056295818749775511139259789563239891069574559952963790438400, 38848599143491068783790944774157131865881728936932409096018490063935621527386771508117611256246356148224, 36975294760331352427646733446283781002187732190988340964901783055002957989946690206234456599722763223040, 206495690565637084299799950857875694022348557000013130203051413949323473475269899464989626873377175109632, 2341205883129750646954046488142090020136304653332999643873682356218362764168610324754464703514287276032, 456553806811612416840939735426763239262047878918708971103523497391406301891746497887619497254423636213760, 355880236167594315051572090676905045078961824173250826204391414678795819999335641642119568726527303483392, 312783900481945292627403352278152731581779760067495679622217336108106432430958523991744746555807197298688, 611391937524223993018463345681064426333612559832629165650402326676663217455701627292889024849389805371392, 188317208622552503945135168709812883489177742580067557235691139487986517643935246847510621635218950324224, 304980098446932594927217955554469017036559951562877830540052901672606460555161057530619254246721644920832, 332550191887790294731531064712863140844782999644875993527615923158882360890921039320521807665118379507712, 86902186381483229690115987282230882956819355316099851275656784232961961423210932206663378336187863269376, 83484421268861736462990501830415589873077522051450952642987511707632716427313968848966579351315669843968, 136285394594614551076823108703430955538674877096237280676415588199091915082700774115407888556613393448960, 92965779862608606716196002557481684818674464371094917675228351049734268803288330189874061983988200767488, 40160075595589012899833740067048871435886686984736775516611574574330813902241654682150299284254547247104, 93418441607964502365459908207505974123713211885875484962572946736744820410167989255155014719901165158400, 827313969214795744062111081664784923835029902595875541258016605083860053508963316937398524214010445824, 45203321806451821783965856169987483789140592060325479849588188515062055749662607686001136230855824375808, 533151460052166186558907112553382666902318184284757045052567070223344503492570232177177036410511687680, 13415501171818650300362051584206224953248873414355658799189016610882678749398043531956021330637880295424, 2624523019043287390398515383226351118180993807165399536195937929449538244024891850132445627400117551104, 1706306608459186444986796798936664634115204628508473354270209211986214171941800770059394513585968250880, 850665364410709388539851809170177484897300456638299502353827234609591093741341084517222256584658255872, 143274849529157507757514554056154788315027296474520166173542547457258299939254418774991052317332078592, 8662089772221775302276367152015897555678452027505763146226278448392950913240646554554092631913136128]⟩
private def ce20_wQL : CeSosZ := ⟨268435456, [-303039, -4759247, -13877657, 37550357, 247299056, 469970175, 405305894, 125114623, -45277637, -45945916, -12235767, -997936, 16384], [113759, -2036213, -31382607, -121416228, -166452834, 23754421, 315409669, 368113095, 195022932, 48256523, 3704556, -241423, 0], [6059832432020070045090012598040186225385474201660008904576949230456796610476104256323584, 62995155786337224882194677693736571335516343081841555839041857481250021007031572071710720, 49983776498205263120977623808273679803036842538016441718578159504494050142866057600172032, 9464022919465375427705523694786780765584778285871516819354698069052390620721963591532544], [72722166472476419910317173766969352194287689483911580664457841981983952138305224656256271122432, 2452080693638629515206295032180341088731473453685367014445202089870658589405349806425895728054272, 37813715273457547922456217612179918613597264783221844548033070039327855931482587701816386140504064, 362822896176586882367384618618414935937102757285899514634579875289161215461932211981341274216071168, 2450539093198512001935586219451504022502981190458966243175861377273233699218191384474597927749156864, 12495639905144000985253201195345934762841587064086283559118188920081984649140502282408109763219947520, 50092250548139633868064995423016041177467714438086914035704702541529712078513231889203777822217207808, 162014932434340260812452919544385160307280592690572246414587309822783138011044991690907683802142736384, 430440470955585825256445713405881272882692847477638337262303655910547047100712252970819113134984265728, 951511553885411179721832916262997170894405818894610578374428613185628901002803315164610417565865345024, 1766053666212027831276101578231606083813481059745820832264881714818529305406072175210839526674693881856, 2769173594043673544829605574769308270204517264983396575754242458349403853026694822919862480293976866816, 3681728693901243060269489552404328811092228519605425760673163100598332181507809817365123827920132898816, 4156869668694747156262199664893128317921846192275416224445310269019241944592135661560830098343469252608, 3983595055978025560831769924764032954796113335314219952880031332338163044869886518265089521942590914560, 3232103962230954078083452039664666084458724989203412774450681487742853907228971986342885662319372664832, 2209851977821893487763263387770241977566270230590656649428686379092778928198811116323248132245550006272, 1264105313267469572041427684629165589280223200228940531303290230208481889371238666068782265209412648960, 598775734041994684926416134824948655415591957847046815241549937576504230245678857919497048954020823040, 231487367490864205308578192927588481185858143445414410155200040356418058978998493644334862084717150208, 71569720245609146740130463932510741071562523669632053554818739924198319755127224599855997408965033984, 17179943727009296053707414179875066731764593131495346137894867211989107793310855572865524648835547136, 3058660523669216238553720541669214246985544532342736489124088601535685631521054900132236798044667904, 373126314165408992345996175219248848294036444296817530786964443213422405659258433720644657836195840, 26277310496988921922487978551619405697987044436181155643901154387866474993238302567019168617463808, 522113089712574999365425453670231899050622808903439972689955555869893297226336657663360132710400, 41521020136795774332822937108959136833458600039074696660099425831508195368005490606486126067712, 41568467816999470493267157689983147148125526455994791111224248752294289925847635997256419639296]⟩

private noncomputable def ce20_cR : Fin 28 → ℝ := fun k =>
  (ce20_a.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))

private theorem ce20_hprimal_eval (t : ℝ) :
    (laguerreCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR).eval t =
      evalZ ce20_P t := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, ce20_P, primalHalfComboZ, ce20_len,
    evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((18 : ℤ) : ℝ) / 2 = ((20 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce20_cR]

private theorem ce20_hdual_eval (t : ℝ) :
    (laguerreDualCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR).eval t =
      evalZ ce20_Q t := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, ce20_Q, dualHalfComboZ, ce20_len,
    evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((18 : ℤ) : ℝ) / 2 = ((20 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce20_cR]

set_option maxHeartbeats 8000000 in
private theorem ce20_checkP :
    ceCheckSosZ (polyScale (-1) (polyShiftScaleZ ce20_P 356 16 20)) ce20_wP = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce20_checkQR :
    ceCheckSosZ (polyShiftScaleZ ce20_Q 356 16 22) ce20_wQR = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce20_checkQL :
    ceCheckSosZ (polyMobiusLeftZ ce20_Q 356 16) ce20_wQL = true := by
  decide

set_option maxHeartbeats 16000000 in
private theorem ce20_bound_check :
    0 < ce20_P0 ∧
    0 < ce20_Q0 ∧
    (356 : ℕ) ^ 20 * 5000000 ^ 20 * (ce20_P0).toNat ^ 2 * 100000 ^ 20 ≤
      (16 : ℕ) ^ 20 * 31415926 ^ 20 * (ce20_Q0).toNat ^ 2 * 352077 ^ 20 := by
  decide

private theorem ce20_hat_nonneg :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR).eval t := by
  intro t ht
  rw [ce20_hdual_eval]
  let u0 : ℝ := (356 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  by_cases hge : u0 ≤ t
  · let y : ℝ := (t - u0) / 22
    have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
    have hsos := ceCheckSosZ_sound _ ce20_wQR ce20_checkQR y hy
    rw [evalZ_polyShiftScaleZ ce20_Q 356 16 22 (by norm_num) y] at hsos
    have ht_eq : ((((356 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((22 : ℕ) : ℝ) * y) = t := by
      dsimp only [y, u0] at *
      field_simp
      ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce20_Q.length - 1) := pow_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_right hsos hfac
  · have htlt : t < u0 := not_le.mp hge
    let Y : ℝ := t / (u0 - t)
    have hY : 0 ≤ Y := div_nonneg ht (by linarith)
    have hpos_den : 0 < 1 + Y := by
      have : 0 ≤ Y := hY
      linarith
    have hsos := ceCheckSosZ_sound _ ce20_wQL ce20_checkQL Y hY
    rw [evalZ_polyMobiusLeftZ ce20_Q 356 16 (by norm_num) hY] at hsos
    have ht_eq : ((((356 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y))) = t := by
      have hsub : u0 - t ≠ 0 := by linarith [htlt]
      have h1 : 1 + Y = u0 / (u0 - t) := by
        dsimp only [Y]
        field_simp [hsub]
        ring
      have h2 : Y / (1 + Y) = t / u0 := by
        rw [h1]
        dsimp only [Y]
        field_simp [hsub, hu0_pos.ne']
      have h16 : (((16 : ℕ) : ℝ)) ≠ 0 := by norm_num
      have h1Y : (1 + Y) ≠ 0 := by linarith [hpos_den]
      calc ((((356 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y)))
          = ((((356 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (Y / (1 + Y))) := by
            field_simp [h16, h1Y]
        _ = ((((356 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (t / u0)) := by rw [h2]
        _ = t := by
            dsimp only [u0]
            field_simp
            ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < ((((16 : ℕ) : ℝ)) * (1 + Y)) ^ (ce20_Q.length - 1) :=
      pow_pos (mul_pos (by norm_num) hpos_den) _
    exact nonneg_of_mul_nonneg_right hsos hfac

private theorem ce20_hat_zero :
    0 < (laguerreDualCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR).eval 0 := by
  rw [ce20_hdual_eval, evalZ_zero]
  exact_mod_cast ce20_bound_check.2.1

private theorem ce20_fn_nonpos :
    ∀ t : ℝ, (356 : ℝ) / 16 ≤ t →
      (laguerreCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR).eval t ≤ 0 := by
  intro t ht
  rw [ce20_hprimal_eval]
  let u0 : ℝ := (356 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  have ht_u0 : u0 ≤ t := by dsimp only [u0]; linarith
  let y : ℝ := (t - u0) / 20
  have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  have hsos := ceCheckSosZ_sound _ ce20_wP ce20_checkP y hy
  rw [evalZ_polyScale, evalZ_polyShiftScaleZ ce20_P 356 16 20 (by norm_num) y] at hsos
  have ht_eq : ((((356 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((20 : ℕ) : ℝ) * y) = t := by
    dsimp only [y, u0] at *
    field_simp
    ring
  rw [ht_eq] at hsos
  have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce20_P.length - 1) := pow_pos (by norm_num) _
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsos
  have : (((16 : ℕ) : ℝ)) ^ (ce20_P.length - 1) * evalZ ce20_P t ≤ 0 := neg_nonneg.mp hsos
  exact nonpos_of_mul_nonpos_right this hfac

noncomputable def cohnElkiesWitness_dim20_tight : CohnElkiesWitness 20 :=
  mkLaguerreWitness (n := 20) (M := 27) ce20_cR ((356 : ℝ) / 16) (by norm_num)
    ce20_hat_nonneg ce20_hat_zero ce20_fn_nonpos

private theorem ce20_hermiteFactor_eq :
    cohnElkiesWitness_dim20_tight.hermiteFactor =
      Real.sqrt (((356 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce20_P0 : ℝ) /
          (ce20_Q0 : ℝ)) ^ (((20 : ℕ) : ℝ)⁻¹) := by
  unfold cohnElkiesWitness_dim20_tight mkLaguerreWitness CohnElkiesWitness.hermiteFactor
  dsimp only
  have hfn0 : (radialPolyGaussian (laguerreCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR)
      (2 * Real.pi) Real.pi_pos (0 : EuclideanSpace ℝ (Fin 20))) =
      ((ce20_P0 : ℤ) : ℝ) := by
    rw [radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce20_hprimal_eval, evalZ_zero]
    rfl
  have hfhat0 : (𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo (((20 : ℕ) : ℝ) / 2 - 1) 27 ce20_cR)
      (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin 20) → ℂ) 0).re =
      ((ce20_Q0 : ℤ) : ℝ) := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce20_hdual_eval, evalZ_zero]
    rfl
  rw [hfn0, hfhat0]

private theorem ce20_const_le :
    (((356 : ℝ) / 16) / (2 * Real.pi)) *
      (((ce20_P0 : ℝ) /
        (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20)) ≤
      (352077 : ℝ) / 100000 := by
  have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hu0_pi_le : ((356 : ℝ) / 16) / (2 * Real.pi) ≤
      ((356 : ℝ) * 5000000) / ((16 : ℝ) * 31415926) := by
    have h1 : ((356 : ℝ) / 16) / (2 * Real.pi) ≤
        ((356 : ℝ) / 16) / ((31415926 : ℝ) / 5000000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    refine h1.trans_eq ?_
    field_simp
  have hP0_pos : 0 < ce20_P0 := ce20_bound_check.1
  have hQ0_pos : 0 < ce20_Q0 := ce20_bound_check.2.1
  have hboundNat := ce20_bound_check.2.2
  have hP0_toNat : ((ce20_P0.toNat : ℕ) : ℝ) = (ce20_P0 : ℝ) := by
    have : (ce20_P0.toNat : ℤ) = ce20_P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_toNat : ((ce20_Q0.toNat : ℕ) : ℝ) = (ce20_Q0 : ℝ) := by
    have : (ce20_Q0.toNat : ℤ) = ce20_Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hnatR :
      (356 : ℝ) ^ 20 * (5000000 : ℝ) ^ 20 * (ce20_P0 : ℝ) ^ 2 * (100000 : ℝ) ^ 20 ≤
      (16 : ℝ) ^ 20 * (31415926 : ℝ) ^ 20 * (ce20_Q0 : ℝ) ^ 2 * (352077 : ℝ) ^ 20 := by
    have hcast :
        (((356 : ℕ) ^ 20 * 5000000 ^ 20 * ce20_P0.toNat ^ 2 * 100000 ^ 20 : ℕ) : ℝ) ≤
        (((16 : ℕ) ^ 20 * 31415926 ^ 20 * ce20_Q0.toNat ^ 2 * 352077 ^ 20 : ℕ) : ℝ) := by
      exact_mod_cast hboundNat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hP0_toNat, hQ0_toNat] at hcast
    exact hcast
  have hpow_le :
      ((((356 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce20_P0 : ℝ) / (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20)) ^ 20 ≤
      ((352077 : ℝ) / 100000) ^ 20 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 20 * ((20 : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hden1 : (0 : ℝ) < (16 : ℝ) ^ 20 * (31415926 : ℝ) ^ 20 := by positivity
    have hden2 : (0 : ℝ) < (ce20_Q0 : ℝ) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 20 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
    linarith
  have hstep1 :
      (((356 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce20_P0 : ℝ) / (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20) ≤
      (((356 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce20_P0 : ℝ) / (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20) :=
    mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
  have hstep2 :
      (((356 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce20_P0 : ℝ) / (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20) ≤
      (352077 : ℝ) / 100000 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 20 ≠ 0)
    linarith
  exact hstep1.trans hstep2

theorem hermiteFactor_dim20_tight_lt :
    cohnElkiesWitness_dim20_tight.hermiteFactor < (1876372 : ℝ) / 1000000 := by
  have hP0_pos : (0 : ℝ) < (ce20_P0 : ℝ) := by
    exact_mod_cast ce20_bound_check.1
  have hQ0_pos : (0 : ℝ) < (ce20_Q0 : ℝ) := by
    exact_mod_cast ce20_bound_check.2.1
  have hsq : cohnElkiesWitness_dim20_tight.hermiteFactor ^ 2 < ((1876372 : ℝ) / 1000000) ^ 2 := by
    rw [ce20_hermiteFactor_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (((ce20_P0 : ℝ) /
        (ce20_Q0 : ℝ)) ^ (((20 : ℕ) : ℝ)⁻¹)) ^ 2 =
        ((ce20_P0 : ℝ) /
          (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [hexp]
    have h1 : (((356 : ℝ) / 16) / (2 * Real.pi)) *
        (((ce20_P0 : ℝ) /
          (ce20_Q0 : ℝ)) ^ ((2 : ℝ) / 20)) ≤
        (352077 : ℝ) / 100000 := ce20_const_le
    have h2 : (352077 : ℝ) / 100000 < ((1876372 : ℝ) / 1000000) ^ 2 := by norm_num
    linarith
  have hnn : 0 ≤ cohnElkiesWitness_dim20_tight.hermiteFactor :=
    cohnElkiesWitness_dim20_tight.hermiteFactor_pos.le
  have hH : (0 : ℝ) ≤ (1876372 : ℝ) / 1000000 := by norm_num
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hH] at hsqrt


/-! ### Dimension 19 Cohn-Elkies Witness via Pure-Integer SOS Certificate -/

private def ce19_a : List ℤ := [17084083973081506197305041221854056860450953766957509953125, -348090044599359172149160325052802793485867071920663343750, -39119419343425808198662081494630204445726754219130421875, 1278056860157240176016187490492344870065040970642734375, 35983632399882212089770215490586868126406208369222500, -1489606391100504267908765704082721258332540698376250, -20871492658488461034006615057239993710673898277500, 1153375012462742330713213264993915977660145537500, 8420233841346531269093478496282438224929156250, -623514347718721943780653059011688528778629000, -2540374359118978383494469584304950210958000, 266441384547617005330900498349025762633750, 545187887999231033560242393233564735250, -90208113600986277303070112842502109000, -68075238767194287311410204452550575, 25512475528093693738045591890345600, -3013648696276521884825835591000, -5933265249743246963863998057375, 4180047025823174601312767550, 1180352032584498653426946945, -1196782475307587435177820, -191160399767619416826510, 228347879356000944540, 26362094570789183115, -26145756399675738, -2609440539770043, 1679073334129, 196012400177]
private def ce19_len : ce19_a.length = 28 := by decide
private def ce19_P : List ℤ := primalHalfComboZ 17 ce19_a
private def ce19_Q : List ℤ := dualHalfComboZ 17 ce19_a
private def ce19_P0 : ℤ := ce19_P.headD 0
private def ce19_Q0 : ℤ := ce19_Q.headD 0
private def ce19_wP : CeSosZ := ⟨4503599627370496, [10664632770, -64666787707, -66092072584, 277203790462, 94164895116, -347972378215, -11575049185, 176585772714, -31123376581, -33424495971, 11433362738, 750472943, -678101340, 67108864], [18977465992, 38940382932, -160659311080, -97667259783, 345153433417, 54955996917, -278464862058, 22203000859, 89404626578, -22552485589, -8087997436, 3615037164, -355760180, 0], [4338591150023126487463539732901386949702637534898222595981082004063078498468626432, 286866720261060827594557803088448446748230763059564508406086719695579623110309362794496], [89211141732039575878446255581719739781982845171512470820268371902305119494392161136119161815040, 5898639339333517812066672117149171086218565408926960786640708546273142512810847097696979154196496384, 1206777761753106968819157815383244005659375041339526434333557282068107562005331543840031345639161856, 22563072509696548354859605418712864042134028329036453844656277722864048630533383007838219420552921088, 21928401798693991260331509431745533924017723126531038644457520288320412604867070264906242385265033216, 22718526206603133768156529556985578786677987278205380605683907312600316319459920385002734680581079040, 51213516844940054593993450744564972318149427389057795982954321683770940666421023164727063597709000704, 18694684810312392850788658199468914762958493185796786210203381270071020440932124806998320580181098496, 30526120606042623914173719999619786497941351513372417167279226094920774162787549778356299563062525952, 37768054719598289594547056711373949825088254050839615410634693662796836247018511681211549018623049728, 8295162902567115062351209326462259953123599091532046989117970711424064843848057128918096437393227776, 14263774283378327211961163443952466227058964092574763236268310195990317852256788837359519729683791872, 12991070770601256223519483492022440060964943026133551713538120866748320473075514370990300162540175360, 2476824325934717348264887402060036556835669378635031766954090087134317084443608813240727718695272448, 1227781601659300570638864517420862237379651427225585209308362705061978069205415526331672128718372864, 1759103684193675611687895432257494493236753478397400459468041112120533199982492782285416896135168000, 2674928105796252924247581220594739012493586512318172232601599544867092919166211516634665066206068736, 751902319368402530767695390322457115495875412188529964739387926088234213120104253967578006890217472, 1751759434383038397045261052925053520819651595269673156382504051063566733515436820171774012961062912, 804543743807397053592210825752516330319031860846489956236279349100462429567219803437340493608910848, 709515071763778990975860624488241708650312970522435664029996026181230542939415744417851137924792320, 164516084345280675224786330052847800238844315987389920982937985763930951028783856821889315821846528, 199648771806533940049956917002442310716376695386717109263483277747866146538056123822823764536590336, 10343421795141037264760779550683832591546653293511970627860549251464109105462013902298484502953984, 24887277081442737295130582506802371527381381604486253406377964274852273656402287950847686136037376, 8558617565895908782847234999743340354556004683838466620477420319608991007471450659225749921202176, 1141334783016963736365445434657030625601399823873602490546067215557779320596321596185365301952512, 56080668080169182896877272991593530664371569226547899126845105133769334018470118690797668794368]⟩
private def ce19_wQR : CeSosZ := ⟨18446744073709551616, [607008329, -57210417956, -1309895026051, 1903749260522, 4200201060320, -5463044420836, -3002059984324, 5005362101864, -128808198908, -1518426835089, 452911674625, 62448174361, -40847104767, 4294967296], [4407978005, 413823392759, -479860837265, -2868900009141, 3716765397563, 4165458552903, -6021793512539, -1205054747123, 3237604999256, -562877736812, -461321571752, 187343962439, -19463686730, 0], [4896373005102010073765599517105561364354018993468058150383036752582973170692348415311872, 4278129215707868050795363743407576840724221740549096764574102567636373916656798890196992], [4759319827678960896189614873724250159373710836326595896181816013187610726741264076861117463407886336, 864181288788304997594662875882395873215950422472300804683368291685225561535276361712547166897095835648, 41321924923904026542064551824346547012889077937544124454722555602517182949003275031090818308347583791104, 29557158929685652795755503289363698110540923825150748528996748936521969679857416568307631837398947594240, 203148445462556282475198540576738322134318190233164400397712685808812116734634447540549360908825933119488, 33622561540647014954965225274569093128104763595407930846105581720433534927438985909751900518376793964544, 394933309215883146594283801906515113117905854956984065639353160992634646326822656146128169084737820819456, 353999397965227700626715620524505474104661583384457046648522577683239269848339237495527954249673445736448, 204367448291357758824710277933468615707496135070974376005238536552753732116093197701475662381038878851072, 498673534066804133889734021526574762376777871661395534444881457041229300284881079915036105902948484120576, 196815738139750192323949138266166512154861173547432430986820333160520194462765697123054340646537556656128, 203977754960970754742954825097098474920139023731773896238683503165644618664689038137538661147207079559168, 248090480494349415989833255340562935897607933421473919194419468053582714822976238875305272719118790819840, 60548898740943224176477143353318121875700369404753572177887373419490958227203390203383693757473269743616, 53204124376633400937679219192191714397283674890777938655202689500990554931488765980058878297811305103360, 61533625584241624946922697315835516254542565254098854500716668335677415804065011236172231266321446207488, 50953223738671177242845721887417479339907758278018068767808778544748473342855337422104904866663694860288, 1914548104113498665610201192244780515718287242500284376538505664883291586688828474921313954841598361600, 47138596531143790353024125867417976073150598990011565678654085113265746382559019539284704423794712772608, 14938735051256272678056322429127795051786762184952090284363410787564999808291391567199886297408884178944, 23115468217917835911092087051049361401919996371854151820407627580744858847190800324506508071817623633920, 4727652426348697315631443426776550849335777990089687408649255764870880939609252300087467084952295702528, 7661510757655133278652205571926393988431233849454972102784272329107369006208198016062180847402050650112, 591329140130975795899705826633725358187699437846597668340659912496190188795664588210260694431499812864, 1166399112917127980963869628249446068602419690299088353388426348832995101734500245797310130761926443008, 458547004298337770437438820797693850604947789530110158012813054765390346623059278936897506744570216448, 69298076716369264412249258986130224994129544718368984538113331113680230853774771922969184377117868032, 3876714132680293122119399691220188181615662424121181899646620105904405961950242482423914254663942144]⟩
private def ce19_wQL : CeSosZ := ⟨268435456, [-439726, -6374602, -15794309, 63187795, 352447909, 638640315, 528291105, 144953343, -73951149, -65357279, -16904728, -1378704, 16384], [119549, -3398024, -44806683, -163079473, -206242481, 69191461, 458071998, 508087117, 261579025, 62643075, 4324447, -382020, 0], [3029248273230556612737845420494017285264550226936177454534129477820784684377951180947456, 30775856182079194820334946480171846711498562456011375608034990214147655054780682672799744, 25942866509471647534016294625018604146682839083855306290202516188435272985287575979687936, 5101713716376056207143453172764201053218406327234800102329205056026056146567998900011008], [74630946850815205827941951454488380821773107732434617832271577419192142923575974574891611455488, 2489891549184857784294351239891188740397908224298284194678700654759338692483239605465192280883200, 38252652291262136080131639959526632486282265978098079444504261510678632045919477842285466753171456, 366924210529782591312863598881361440865046725598356366655653164688620096984208909274374489128304640, 2477955460229569304133346544681620486363851856803443193981936214557307676096544289771536900746641408, 12615974606409413695816680575143048803472786537764333965644599131444045900878969707446925698250309632, 50439800862216172836409855984690355495618319060653958548699540187257303944224568083380365304432427008, 162628495961356011820090989593909868159368834602733831616967710667092649604401457085025086518220292096, 430732215437898916188731241730857639795166905448461775817381454346948986962196396911423459214072217600, 949493587944029365600241144126627258056726650314781349571876054695801110902563113420377404437474312192, 1758116715398841370887685495626018194834955623783361881517413580128559338204717786980299639503133343744, 2751463360353850172241221622501651262154355842028272020953419733301551156474129643691939071974728269824, 3653049060892537966052091848235816582916331006957866311865171890057933415488575338061379921238760095744, 4120997180158097967771095420021339034720165612112010537754620517798499084755373750842222004396019941376, 3948336154422407954518255965166460694494733155873838742775739023568233314101932228548721859762935824384, 3205053251534720447384485057467976213752023189192021256529444946958526186780869777574401015844037459968, 2194232779539862632346894392262915544281800781625208280429237949394491427030216415203102842942885199872, 1258069992175192028549166059959494821599890142898379174965066597229350745247948528776104264923015544832, 598037290607630250101243260686645653751017670717539045476182611458304595101704321588291501742543077376, 232396158229749743777067572423887803382859088334658953092364439683571256243746483200188062997745238016, 72375611517581244362738134378199164204804902446353344184166454817359894546265637576744077350498467840, 17553271946360291938577466536726810866319789210867969709032947591763484327650409626842317483596054528, 3172967768011629291764590117418076706970197316786158798465073403385951367085649968951117041077583872, 396882761511793168402836708852662994005634403335681153191475484548591057128103956396795245560332288, 29486756596688051465171236155010800313960366666405744592732495855601183252346305029644809599451136, 769599739752341590276569943802431236088307730228469239692833234262400840280916904471378738020352, 41201909825668111931533982716027200523757349019613941768374962183420397929034767491276182913024, 41210452123475152384994543304743429847457268150025723474986870285620887085731305507063081205760]⟩

private noncomputable def ce19_cR : Fin 28 → ℝ := fun k =>
  (ce19_a.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))

private theorem ce19_hprimal_eval (t : ℝ) :
    (laguerreCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR).eval t =
      evalZ ce19_P t := by
  rw [laguerreCombo, Polynomial.eval_finsetSum, ce19_P, primalHalfComboZ, ce19_len,
    evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((17 : ℤ) : ℝ) / 2 = ((19 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce19_cR]

private theorem ce19_hdual_eval (t : ℝ) :
    (laguerreDualCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR).eval t =
      evalZ ce19_Q t := by
  rw [laguerreDualCombo, Polynomial.eval_finsetSum, ce19_Q, dualHalfComboZ, ce19_len,
    evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hα : (((17 : ℤ) : ℝ) / 2 = ((19 : ℕ) : ℝ) / 2 - 1) := by norm_num
  rw [hα]
  simp [ce19_cR]

set_option maxHeartbeats 8000000 in
private theorem ce19_checkP :
    ceCheckSosZ (polyScale (-1) (polyShiftScaleZ ce19_P 343 16 19)) ce19_wP = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce19_checkQR :
    ceCheckSosZ (polyShiftScaleZ ce19_Q 343 16 21) ce19_wQR = true := by
  decide

set_option maxHeartbeats 8000000 in
private theorem ce19_checkQL :
    ceCheckSosZ (polyMobiusLeftZ ce19_Q 343 16) ce19_wQL = true := by
  decide

set_option maxHeartbeats 16000000 in
private theorem ce19_bound_check :
    0 < ce19_P0 ∧
    0 < ce19_Q0 ∧
    (343 : ℕ) ^ 19 * 5000000 ^ 19 * (ce19_P0).toNat ^ 2 * 100000 ^ 19 ≤
      (16 : ℕ) ^ 19 * 31415926 ^ 19 * (ce19_Q0).toNat ^ 2 * 339822 ^ 19 := by
  decide

private theorem ce19_hat_nonneg :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (laguerreDualCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR).eval t := by
  intro t ht
  rw [ce19_hdual_eval]
  let u0 : ℝ := (343 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  by_cases hge : u0 ≤ t
  · let y : ℝ := (t - u0) / 21
    have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
    have hsos := ceCheckSosZ_sound _ ce19_wQR ce19_checkQR y hy
    rw [evalZ_polyShiftScaleZ ce19_Q 343 16 21 (by norm_num) y] at hsos
    have ht_eq : ((((343 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((21 : ℕ) : ℝ) * y) = t := by
      dsimp only [y, u0] at *
      field_simp
      ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce19_Q.length - 1) := pow_pos (by norm_num) _
    exact nonneg_of_mul_nonneg_right hsos hfac
  · have htlt : t < u0 := not_le.mp hge
    let Y : ℝ := t / (u0 - t)
    have hY : 0 ≤ Y := div_nonneg ht (by linarith)
    have hpos_den : 0 < 1 + Y := by
      have : 0 ≤ Y := hY
      linarith
    have hsos := ceCheckSosZ_sound _ ce19_wQL ce19_checkQL Y hY
    rw [evalZ_polyMobiusLeftZ ce19_Q 343 16 (by norm_num) hY] at hsos
    have ht_eq : ((((343 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y))) = t := by
      have hsub : u0 - t ≠ 0 := by linarith [htlt]
      have h1 : 1 + Y = u0 / (u0 - t) := by
        dsimp only [Y]
        field_simp [hsub]
        ring
      have h2 : Y / (1 + Y) = t / u0 := by
        rw [h1]
        dsimp only [Y]
        field_simp [hsub, hu0_pos.ne']
      have h16 : (((16 : ℕ) : ℝ)) ≠ 0 := by norm_num
      have h1Y : (1 + Y) ≠ 0 := by linarith [hpos_den]
      calc ((((343 : ℕ) : ℝ) * Y) / (((16 : ℕ) : ℝ) * (1 + Y)))
          = ((((343 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (Y / (1 + Y))) := by
            field_simp [h16, h1Y]
        _ = ((((343 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (t / u0)) := by rw [h2]
        _ = t := by
            dsimp only [u0]
            field_simp
            ring
    rw [ht_eq] at hsos
    have hfac : (0 : ℝ) < ((((16 : ℕ) : ℝ)) * (1 + Y)) ^ (ce19_Q.length - 1) :=
      pow_pos (mul_pos (by norm_num) hpos_den) _
    exact nonneg_of_mul_nonneg_right hsos hfac

private theorem ce19_hat_zero :
    0 < (laguerreDualCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR).eval 0 := by
  rw [ce19_hdual_eval, evalZ_zero]
  exact_mod_cast ce19_bound_check.2.1

private theorem ce19_fn_nonpos :
    ∀ t : ℝ, (343 : ℝ) / 16 ≤ t →
      (laguerreCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR).eval t ≤ 0 := by
  intro t ht
  rw [ce19_hprimal_eval]
  let u0 : ℝ := (343 : ℝ) / 16
  have hu0_pos : 0 < u0 := by norm_num [u0]
  have ht_u0 : u0 ≤ t := by dsimp only [u0]; linarith
  let y : ℝ := (t - u0) / 19
  have hy : 0 ≤ y := div_nonneg (by linarith) (by norm_num)
  have hsos := ceCheckSosZ_sound _ ce19_wP ce19_checkP y hy
  rw [evalZ_polyScale, evalZ_polyShiftScaleZ ce19_P 343 16 19 (by norm_num) y] at hsos
  have ht_eq : ((((343 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) + ((19 : ℕ) : ℝ) * y) = t := by
    dsimp only [y, u0] at *
    field_simp
    ring
  rw [ht_eq] at hsos
  have hfac : (0 : ℝ) < (((16 : ℕ) : ℝ)) ^ (ce19_P.length - 1) := pow_pos (by norm_num) _
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hsos
  have : (((16 : ℕ) : ℝ)) ^ (ce19_P.length - 1) * evalZ ce19_P t ≤ 0 := neg_nonneg.mp hsos
  exact nonpos_of_mul_nonpos_right this hfac

noncomputable def cohnElkiesWitness_dim19_ce : CohnElkiesWitness 19 :=
  mkLaguerreWitness (n := 19) (M := 27) ce19_cR ((343 : ℝ) / 16) (by norm_num)
    ce19_hat_nonneg ce19_hat_zero ce19_fn_nonpos

private theorem ce19_hermiteFactor_eq :
    cohnElkiesWitness_dim19_ce.hermiteFactor =
      Real.sqrt (((343 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce19_P0 : ℝ) /
          (ce19_Q0 : ℝ)) ^ (((19 : ℕ) : ℝ)⁻¹) := by
  unfold cohnElkiesWitness_dim19_ce mkLaguerreWitness CohnElkiesWitness.hermiteFactor
  dsimp only
  have hfn0 : (radialPolyGaussian (laguerreCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR)
      (2 * Real.pi) Real.pi_pos (0 : EuclideanSpace ℝ (Fin 19))) =
      ((ce19_P0 : ℤ) : ℝ) := by
    rw [radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce19_hprimal_eval, evalZ_zero]
    rfl
  have hfhat0 : (𝓕 (ofRealSchwartz (radialPolyGaussian (laguerreCombo (((19 : ℕ) : ℝ) / 2 - 1) 27 ce19_cR)
      (2 * Real.pi) Real.pi_pos) : EuclideanSpace ℝ (Fin 19) → ℂ) 0).re =
      ((ce19_Q0 : ℤ) : ℝ) := by
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    rw [ce19_hdual_eval, evalZ_zero]
    rfl
  rw [hfn0, hfhat0]

private theorem ce19_const_le :
    (((343 : ℝ) / 16) / (2 * Real.pi)) *
      (((ce19_P0 : ℝ) /
        (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19)) ≤
      (339822 : ℝ) / 100000 := by
  have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hu0_pi_le : ((343 : ℝ) / 16) / (2 * Real.pi) ≤
      ((343 : ℝ) * 5000000) / ((16 : ℝ) * 31415926) := by
    have h1 : ((343 : ℝ) / 16) / (2 * Real.pi) ≤
        ((343 : ℝ) / 16) / ((31415926 : ℝ) / 5000000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
    refine h1.trans_eq ?_
    field_simp
  have hP0_pos : 0 < ce19_P0 := ce19_bound_check.1
  have hQ0_pos : 0 < ce19_Q0 := ce19_bound_check.2.1
  have hboundNat := ce19_bound_check.2.2
  have hP0_toNat : ((ce19_P0.toNat : ℕ) : ℝ) = (ce19_P0 : ℝ) := by
    have : (ce19_P0.toNat : ℤ) = ce19_P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_toNat : ((ce19_Q0.toNat : ℕ) : ℝ) = (ce19_Q0 : ℝ) := by
    have : (ce19_Q0.toNat : ℤ) = ce19_Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hnatR :
      (343 : ℝ) ^ 19 * (5000000 : ℝ) ^ 19 * (ce19_P0 : ℝ) ^ 2 * (100000 : ℝ) ^ 19 ≤
      (16 : ℝ) ^ 19 * (31415926 : ℝ) ^ 19 * (ce19_Q0 : ℝ) ^ 2 * (339822 : ℝ) ^ 19 := by
    have hcast :
        (((343 : ℕ) ^ 19 * 5000000 ^ 19 * ce19_P0.toNat ^ 2 * 100000 ^ 19 : ℕ) : ℝ) ≤
        (((16 : ℕ) ^ 19 * 31415926 ^ 19 * ce19_Q0.toNat ^ 2 * 339822 ^ 19 : ℕ) : ℝ) := by
      exact_mod_cast hboundNat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hP0_toNat, hQ0_toNat] at hcast
    exact hcast
  have hpow_le :
      ((((343 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce19_P0 : ℝ) / (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19)) ^ 19 ≤
      ((339822 : ℝ) / 100000) ^ 19 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 19 * ((19 : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hden1 : (0 : ℝ) < (16 : ℝ) ^ 19 * (31415926 : ℝ) ^ 19 := by positivity
    have hden2 : (0 : ℝ) < (ce19_Q0 : ℝ) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < (100000 : ℝ) ^ 19 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
    linarith
  have hstep1 :
      (((343 : ℝ) / 16) / (2 * Real.pi)) *
        ((ce19_P0 : ℝ) / (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19) ≤
      (((343 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce19_P0 : ℝ) / (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19) :=
    mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
  have hstep2 :
      (((343 : ℝ) * 5000000) / ((16 : ℝ) * 31415926)) *
        ((ce19_P0 : ℝ) / (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19) ≤
      (339822 : ℝ) / 100000 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 19 ≠ 0)
    linarith
  exact hstep1.trans hstep2

theorem hermiteFactor_dim19_ce_lt :
    cohnElkiesWitness_dim19_ce.hermiteFactor < (1843427 : ℝ) / 1000000 := by
  have hP0_pos : (0 : ℝ) < (ce19_P0 : ℝ) := by
    exact_mod_cast ce19_bound_check.1
  have hQ0_pos : (0 : ℝ) < (ce19_Q0 : ℝ) := by
    exact_mod_cast ce19_bound_check.2.1
  have hsq : cohnElkiesWitness_dim19_ce.hermiteFactor ^ 2 < ((1843427 : ℝ) / 1000000) ^ 2 := by
    rw [ce19_hermiteFactor_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (((ce19_P0 : ℝ) /
        (ce19_Q0 : ℝ)) ^ (((19 : ℕ) : ℝ)⁻¹)) ^ 2 =
        ((ce19_P0 : ℝ) /
          (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [hexp]
    have h1 : (((343 : ℝ) / 16) / (2 * Real.pi)) *
        (((ce19_P0 : ℝ) /
          (ce19_Q0 : ℝ)) ^ ((2 : ℝ) / 19)) ≤
        (339822 : ℝ) / 100000 := ce19_const_le
    have h2 : (339822 : ℝ) / 100000 < ((1843427 : ℝ) / 1000000) ^ 2 := by norm_num
    linarith
  have hnn : 0 ≤ cohnElkiesWitness_dim19_ce.hermiteFactor :=
    cohnElkiesWitness_dim19_ce.hermiteFactor_pos.le
  have hH : (0 : ℝ) ≤ (1843427 : ℝ) / 1000000 := by norm_num
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq hH] at hsqrt

end HermiteSVP.AnthropicLattice.CohnElkies

end _mod_Submission_AnthropicLattice_CohnElkiesCerts
