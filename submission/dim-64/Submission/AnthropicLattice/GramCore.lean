/-
Ported and refactored from `anthropics/formal-math/lattices/` (Apache 2.0, Copyright (c) 2026 Anthropic, PBC)
for direct integration with `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
-/
import Challenge
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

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
