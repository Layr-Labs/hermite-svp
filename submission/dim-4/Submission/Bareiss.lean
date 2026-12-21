import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exact 4×4 Bareiss Factorization, Gram–Schmidt Orthogonalization, and Norm Bounds

For `1 ≤ k ≤ 4`, we embed any `k × k` integer column basis into `Mat4 := Fin 4 → Fin 4 → Int`
(column-major: `B c r` is row `r` of column `c`, padded with `0` for `r ≥ k`).
Every Bareiss divisibility, determinant identity, GSO orthogonality, and Hadamard bound
is proved algebraically via exact polynomial identities.
-/

namespace HermiteSVP.Dim4

open scoped Matrix

abbrev Vec4 := Fin 4 → Int
abbrev Mat4 := Fin 4 → Vec4
abbrev Vec4R := Fin 4 → ℝ

def dot4 (u v : Vec4) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def normSq4 (u : Vec4) : Int := dot4 u u

def dot4R (u v : Vec4R) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def normSq4R (u : Vec4R) : ℝ := dot4R u u

def toVec4R (u : Vec4) : Vec4R := fun r => (u r : ℝ)

@[simp] theorem dot4_symm (u v : Vec4) : dot4 u v = dot4 v u := by
  unfold dot4; ring

@[simp] theorem dot4R_symm (u v : Vec4R) : dot4R u v = dot4R v u := by
  unfold dot4R; ring

theorem normSq4_nonneg (u : Vec4) : 0 ≤ normSq4 u := by
  unfold normSq4 dot4
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]

theorem normSq4R_nonneg (u : Vec4R) : 0 ≤ normSq4R u := by
  unfold normSq4R dot4R
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]

theorem normSq4R_eq_zero_iff (u : Vec4R) : normSq4R u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq4R dot4R at h
    funext r
    have h0 : 0 ≤ u 0 * u 0 := mul_self_nonneg _
    have h1 : 0 ≤ u 1 * u 1 := mul_self_nonneg _
    have h2 : 0 ≤ u 2 * u 2 := mul_self_nonneg _
    have h3 : 0 ≤ u 3 * u 3 := mul_self_nonneg _
    fin_cases r <;> dsimp only
    · exact mul_self_eq_zero.mp (by change u 0 * u 0 = 0; linarith)
    · exact mul_self_eq_zero.mp (by change u 1 * u 1 = 0; linarith)
    · exact mul_self_eq_zero.mp (by change u 2 * u 2 = 0; linarith)
    · exact mul_self_eq_zero.mp (by change u 3 * u 3 = 0; linarith)
  · rintro rfl; unfold normSq4R dot4R; simp

theorem dot4_cast (u v : Vec4) : (dot4 u v : ℝ) = dot4R (toVec4R u) (toVec4R v) := by
  unfold dot4 dot4R toVec4R; push_cast; ring

theorem normSq4_cast (u : Vec4) : (normSq4 u : ℝ) = normSq4R (toVec4R u) :=
  dot4_cast u u

theorem cauchy_schwarz_4R (u v : Vec4R) : (dot4R u v) ^ 2 ≤ normSq4R u * normSq4R v := by
  have h : normSq4R u * normSq4R v - (dot4R u v) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    unfold normSq4R dot4R; ring
  linarith [h, sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
    sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]

theorem cauchy_schwarz_4 (u v : Vec4) : (dot4 u v) ^ 2 ≤ normSq4 u * normSq4 v := by
  have h : normSq4 u * normSq4 v - (dot4 u v) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    unfold normSq4 dot4; ring
  linarith [h, sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
    sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]

theorem coord_sq_le_normSq4 (u : Vec4) (r : Fin 4) : u r ^ 2 ≤ normSq4 u := by
  unfold normSq4 dot4
  fin_cases r <;> dsimp only
  · change u 0 ^ 2 ≤ _; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  · change u 1 ^ 2 ≤ _; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  · change u 2 ^ 2 ≤ _; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  · change u 3 ^ 2 ≤ _; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]

/-- Gram matrix of a 4-column integer matrix. -/
def gram (B : Mat4) (i j : Fin 4) : Int := dot4 (B i) (B j)

theorem gram_symm (B : Mat4) (i j : Fin 4) : gram B i j = gram B j i := dot4_symm _ _

/-! ## Explicit Bareiss Polynomials for `k ≤ 4` -/

def barD1 (B : Mat4) : Int := gram B 0 0

def barU1 (B : Mat4) (i j : Fin 4) : Int :=
  gram B 0 0 * gram B i j - gram B i 0 * gram B j 0

def barD2 (B : Mat4) : Int := barU1 B 1 1

def barU2 (B : Mat4) (i j : Fin 4) : Int :=
  gram B 0 0 * gram B 1 1 * gram B i j - gram B 0 0 * gram B i 1 * gram B j 1 -
  gram B 1 1 * gram B i 0 * gram B j 0 - gram B 1 0 * gram B 1 0 * gram B i j +
  gram B 1 0 * gram B i 0 * gram B j 1 + gram B 1 0 * gram B j 0 * gram B i 1

def barD3 (B : Mat4) : Int := barU2 B 2 2

def gramDet4 (B : Mat4) : Int :=
  (Matrix.of (fun i j : Fin 4 => gram B i j)).det

theorem barU2_symm (B : Mat4) (i j : Fin 4) : barU2 B i j = barU2 B j i := by
  unfold barU2; rw [gram_symm B i j]; ring

theorem bareiss_p1_id (B : Mat4) (i j : Fin 4) :
    barD1 B * barU2 B i j = barD2 B * barU1 B i j - barU1 B i 1 * barU1 B j 1 := by
  unfold barD1 barD2 barU1 barU2
  ring

theorem bareiss_p2_id (B : Mat4) :
    barD2 B * gramDet4 B = barD3 B * barU2 B 3 3 - barU2 B 3 2 * barU2 B 3 2 := by
  unfold barD2 barD3 barU1 barU2 gramDet4
  simp only [Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.val_succ, Fin.val_castSucc, pow_zero, pow_one]
  norm_num
  have h01 : gram B 0 1 = gram B 1 0 := gram_symm B 0 1
  have h02 : gram B 0 2 = gram B 2 0 := gram_symm B 0 2
  have h03 : gram B 0 3 = gram B 3 0 := gram_symm B 0 3
  have h12 : gram B 1 2 = gram B 2 1 := gram_symm B 1 2
  have h13 : gram B 1 3 = gram B 3 1 := gram_symm B 1 3
  have h23 : gram B 2 3 = gram B 3 2 := gram_symm B 2 3
  rw [h01, h02, h03, h12, h13, h23]
  ring

def barD (B : Mat4) : Fin 5 → Int
  | 0 => 1
  | 1 => barD1 B
  | 2 => barD2 B
  | 3 => barD3 B
  | 4 => gramDet4 B

def barNu (B : Mat4) (i j : Fin 4) : Int :=
  match j.val with
  | 0 => gram B i 0
  | 1 => barU1 B i 1
  | 2 => barU2 B i 2
  | _ => 0

/-! ## Relation to Basis Determinant -/

def embedBasis {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) : Mat4 :=
  fun c r =>
    if hc : c.val < k then
      if hr : r.val < k then basis ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0

def extractBasis {k : Nat} (hk : k ≤ 4) (B : Mat4) : Matrix (Fin k) (Fin k) Int :=
  Matrix.of fun r c => B ⟨c.val, by omega⟩ ⟨r.val, by omega⟩

theorem extract_embed {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) :
    extractBasis hk (embedBasis hk basis) = basis := by
  ext r c
  simp [extractBasis, embedBasis, r.isLt, c.isLt]

def RowPadded (k : Nat) (B : Mat4) : Prop :=
  ∀ c r : Fin 4, c.val < k → k ≤ r.val → B c r = 0

theorem embed_rowPadded {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) :
    RowPadded k (embedBasis hk basis) := by
  intro c r hc hr
  simp [embedBasis, hc, show ¬ r.val < k by omega]

theorem gram_eq_mul_transpose {k : Nat} (hk : k ≤ 4) (B : Mat4) (hpad : RowPadded k B)
    (i j : Fin k) :
    gram B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      ((extractBasis hk B)ᵀ * extractBasis hk B) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extractBasis, Matrix.of_apply, gram, dot4]
  have hi := i.isLt
  have hj := j.isLt
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact absurd hi (by omega)
  · have h1 := hpad ⟨i.val, by omega⟩ 1 hi (by decide)
    have h2 := hpad ⟨i.val, by omega⟩ 2 hi (by decide)
    have h3 := hpad ⟨i.val, by omega⟩ 3 hi (by decide)
    fin_cases i; fin_cases j; simp only [Fin.sum_univ_one] at h1 h2 h3 ⊢
    change B 0 0 * B 0 0 + B 0 1 * B 0 1 + B 0 2 * B 0 2 + B 0 3 * B 0 3 = B 0 0 * B 0 0
    have h1' : B 0 1 = 0 := h1; have h2' : B 0 2 = 0 := h2; have h3' : B 0 3 = 0 := h3
    rw [h1', h2', h3']; ring
  · have h2 := hpad ⟨i.val, by omega⟩ 2 hi (by decide)
    have h3 := hpad ⟨i.val, by omega⟩ 3 hi (by decide)
    simp only [Fin.sum_univ_two, h2, h3]
    change B ⟨i.val, _⟩ 0 * B ⟨j.val, _⟩ 0 + B ⟨i.val, _⟩ 1 * B ⟨j.val, _⟩ 1 + 0 * _ + 0 * _ =
      B ⟨i.val, _⟩ 0 * B ⟨j.val, _⟩ 0 + B ⟨i.val, _⟩ 1 * B ⟨j.val, _⟩ 1
    ring
  · have h3 := hpad ⟨i.val, by omega⟩ 3 hi (by decide)
    simp only [Fin.sum_univ_three, h3]
    change B ⟨i.val, _⟩ 0 * B ⟨j.val, _⟩ 0 + B ⟨i.val, _⟩ 1 * B ⟨j.val, _⟩ 1 + B ⟨i.val, _⟩ 2 * B ⟨j.val, _⟩ 2 + 0 * _ =
      B ⟨i.val, _⟩ 0 * B ⟨j.val, _⟩ 0 + B ⟨i.val, _⟩ 1 * B ⟨j.val, _⟩ 1 + B ⟨i.val, _⟩ 2 * B ⟨j.val, _⟩ 2
    ring
  · simp only [Fin.sum_univ_four]

theorem barD_eq_det_sq {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4) (hpad : RowPadded k B) :
    barD B ⟨k, by omega⟩ = (extractBasis hk4 B).det ^ 2 := by
  have hdet_sq : ((extractBasis hk4 B)ᵀ * extractBasis hk4 B).det = (extractBasis hk4 B).det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdet_sq]
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · simp only [barD, barD1, Matrix.det_fin_one]
    exact gram_eq_mul_transpose hk4 B hpad 0 0
  · simp only [barD, barD2, barU1, Matrix.det_fin_two]
    have h00 : gram B 0 0 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 0 0 := gram_eq_mul_transpose hk4 B hpad 0 0
    have h01 : gram B 0 1 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 0 1 := gram_eq_mul_transpose hk4 B hpad 0 1
    have h10 : gram B 1 0 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 1 0 := gram_eq_mul_transpose hk4 B hpad 1 0
    have h11 : gram B 1 1 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 1 1 := gram_eq_mul_transpose hk4 B hpad 1 1
    have hsym : gram B 0 1 = gram B 1 0 := gram_symm B 0 1
    rw [← h00, ← h01, ← h10, ← h11, hsym]
  · simp only [barD, barD3, barU2, Matrix.det_fin_three]
    have h00 : gram B 0 0 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 0 0 := gram_eq_mul_transpose hk4 B hpad 0 0
    have h01 : gram B 0 1 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 0 1 := gram_eq_mul_transpose hk4 B hpad 0 1
    have h02 : gram B 0 2 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 0 2 := gram_eq_mul_transpose hk4 B hpad 0 2
    have h10 : gram B 1 0 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 1 0 := gram_eq_mul_transpose hk4 B hpad 1 0
    have h11 : gram B 1 1 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 1 1 := gram_eq_mul_transpose hk4 B hpad 1 1
    have h12 : gram B 1 2 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 1 2 := gram_eq_mul_transpose hk4 B hpad 1 2
    have h20 : gram B 2 0 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 2 0 := gram_eq_mul_transpose hk4 B hpad 2 0
    have h21 : gram B 2 1 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 2 1 := gram_eq_mul_transpose hk4 B hpad 2 1
    have h22 : gram B 2 2 = ((extractBasis hk4 B)ᵀ * extractBasis hk4 B) 2 2 := gram_eq_mul_transpose hk4 B hpad 2 2
    have h01s := gram_symm B 0 1
    have h02s := gram_symm B 0 2
    have h12s := gram_symm B 1 2
    rw [← h00, ← h01, ← h02, ← h10, ← h11, ← h12, ← h20, ← h21, ← h22,
      h01s, h02s, h12s]; ring
  · simp only [barD, gramDet4]
    congr 1
    ext i j
    exact gram_eq_mul_transpose hk4 B hpad i j

/-! ## Explicit Gram–Schmidt Orthogonalization over `ℝ` -/

noncomputable def bstar0 (B : Mat4) : Vec4R := toVec4R (B 0)

noncomputable def bstar1 (B : Mat4) : Vec4R :=
  fun r => toVec4R (B 1) r - ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r

noncomputable def bstar2 (B : Mat4) : Vec4R :=
  fun r => toVec4R (B 2) r
    - ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
    - ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r

noncomputable def bstar3 (B : Mat4) : Vec4R :=
  fun r => toVec4R (B 3) r
    - ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * bstar2 B r
    - ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
    - ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r

noncomputable def bstar (B : Mat4) : Fin 4 → Vec4R
  | 0 => bstar0 B
  | 1 => bstar1 B
  | 2 => bstar2 B
  | 3 => bstar3 B

theorem bstar0_normSq (B : Mat4) : normSq4R (bstar0 B) = (barD1 B : ℝ) := by
  unfold bstar0 barD1 gram; exact (normSq4_cast (B 0)).symm

theorem dot_b1_bstar0 (B : Mat4) : dot4R (toVec4R (B 1)) (bstar0 B) = (barNu B 1 0 : ℝ) := by
  unfold bstar0 barNu gram; exact (dot4_cast (B 1) (B 0)).symm

theorem dot_bstar1_bstar0 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) :
    dot4R (bstar1 B) (bstar0 B) = 0 := by
  have h10 := dot_b1_bstar0 B
  have h00 := bstar0_normSq B
  have hexp : dot4R (bstar1 B) (bstar0 B) =
      dot4R (toVec4R (B 1)) (bstar0 B) - ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * normSq4R (bstar0 B) := by
    unfold bstar1 normSq4R dot4R; ring
  rw [hexp, h10, h00]; field_simp [hd1]; ring

theorem bstar1_normSq (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) :
    normSq4R (bstar1 B) = (barD2 B : ℝ) / (barD1 B : ℝ) := by
  have h11 : dot4R (toVec4R (B 1)) (toVec4R (B 1)) = (gram B 1 1 : ℝ) := (dot4_cast _ _).symm
  have h10 := dot_b1_bstar0 B
  have h00 := bstar0_normSq B
  have hexp : normSq4R (bstar1 B) =
      dot4R (toVec4R (B 1)) (toVec4R (B 1))
      - 2 * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B 1)) (bstar0 B)
      + ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) := by
    unfold bstar1 normSq4R dot4R; ring
  rw [hexp, h11, h10, h00]
  have hd2 : (barD2 B : ℝ) = (barD1 B : ℝ) * (gram B 1 1 : ℝ) - (barNu B 1 0 : ℝ) ^ 2 := by
    change ((gram B 0 0 * gram B 1 1 - gram B 1 0 * gram B 1 0 : Int) : ℝ) =
      (gram B 0 0 : ℝ) * (gram B 1 1 : ℝ) - (gram B 1 0 : ℝ) ^ 2
    push_cast; ring
  field_simp [hd1]; linarith [hd2]

theorem dot_bi_bstar1 (B : Mat4) (i : Fin 4) (hd1 : (barD1 B : ℝ) ≠ 0) :
    dot4R (toVec4R (B i)) (bstar1 B) = (barU1 B i 1 : ℝ) / (barD1 B : ℝ) := by
  have hi1 : dot4R (toVec4R (B i)) (toVec4R (B 1)) = (gram B i 1 : ℝ) := (dot4_cast _ _).symm
  have hi0 : dot4R (toVec4R (B i)) (bstar0 B) = (gram B i 0 : ℝ) := (dot4_cast _ _).symm
  have hexp : dot4R (toVec4R (B i)) (bstar1 B) =
      dot4R (toVec4R (B i)) (toVec4R (B 1)) - ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B i)) (bstar0 B) := by
    unfold bstar1 dot4R; ring
  rw [hexp, hi1, hi0]
  have hu1 : (barU1 B i 1 : ℝ) = (barD1 B : ℝ) * (gram B i 1 : ℝ) - (gram B i 0 : ℝ) * (barNu B 1 0 : ℝ) := by
    change ((gram B 0 0 * gram B i 1 - gram B i 0 * gram B 1 0 : Int) : ℝ) =
      (gram B 0 0 : ℝ) * (gram B i 1 : ℝ) - (gram B i 0 : ℝ) * (gram B 1 0 : ℝ)
    push_cast; ring
  field_simp [hd1]; linarith [hu1]

theorem dot_bstar2_bstar0 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) :
    dot4R (bstar2 B) (bstar0 B) = 0 := by
  have h20 : dot4R (toVec4R (B 2)) (bstar0 B) = (barNu B 2 0 : ℝ) := (dot4_cast _ _).symm
  have h10 := dot_bstar1_bstar0 B hd1
  have h00 := bstar0_normSq B
  have hexp : dot4R (bstar2 B) (bstar0 B) =
      dot4R (toVec4R (B 2)) (bstar0 B)
      - ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar1 B) (bstar0 B)
      - ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * normSq4R (bstar0 B) := by
    unfold bstar2 normSq4R dot4R; ring
  rw [hexp, h20, h10, h00]; field_simp [hd1]; ring

theorem dot_bstar2_bstar1 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) :
    dot4R (bstar2 B) (bstar1 B) = 0 := by
  have h21 : dot4R (toVec4R (B 2)) (bstar1 B) = (barNu B 2 1 : ℝ) / (barD1 B : ℝ) := dot_bi_bstar1 B 2 hd1
  have h11 := bstar1_normSq B hd1
  have h01 : dot4R (bstar0 B) (bstar1 B) = 0 := by rw [dot4R_symm]; exact dot_bstar1_bstar0 B hd1
  have hexp : dot4R (bstar2 B) (bstar1 B) =
      dot4R (toVec4R (B 2)) (bstar1 B)
      - ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * normSq4R (bstar1 B)
      - ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar0 B) (bstar1 B) := by
    unfold bstar2 normSq4R dot4R; ring
  rw [hexp, h21, h11, h01]; field_simp [hd1, hd2]; ring

theorem bstar2_normSq (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) :
    normSq4R (bstar2 B) = (barD3 B : ℝ) / (barD2 B : ℝ) := by
  have h1 : dot4R (toVec4R (B 2)) (toVec4R (B 2)) = (gram B 2 2 : ℝ) := (dot4_cast _ _).symm
  have h2 : dot4R (toVec4R (B 2)) (bstar0 B) = (barNu B 2 0 : ℝ) := (dot4_cast _ _).symm
  have h3 : dot4R (toVec4R (B 2)) (bstar1 B) = (barNu B 2 1 : ℝ) / (barD1 B : ℝ) := dot_bi_bstar1 B 2 hd1
  have h01 := dot_bstar1_bstar0 B hd1
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1
  have hexpand : normSq4R (bstar2 B) =
      dot4R (toVec4R (B 2)) (toVec4R (B 2))
      - 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * dot4R (toVec4R (B 2)) (bstar1 B)
      - 2 * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B 2)) (bstar0 B)
      + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
      + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
      + 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
    unfold bstar2 normSq4R dot4R; ring
  rw [hexpand, h1, h2, h3, h01, hn0, hn1]
  have hidR : (barD1 B : ℝ) * (barD3 B : ℝ) = (barD2 B : ℝ) * (barU1 B 2 2 : ℝ) - (barNu B 2 1 : ℝ) ^ 2 := by
    have hid := bareiss_p1_id B 2 2
    have : barD1 B * barD3 B = barD2 B * barU1 B 2 2 - barNu B 2 1 ^ 2 := by
      unfold barD3 barNu; simpa [sq] using hid
    exact_mod_cast this
  have hu1 : (barU1 B 2 2 : ℝ) = (barD1 B : ℝ) * (gram B 2 2 : ℝ) - (barNu B 2 0 : ℝ) ^ 2 := by
    change ((gram B 0 0 * gram B 2 2 - gram B 2 0 * gram B 2 0 : Int) : ℝ) =
      (gram B 0 0 : ℝ) * (gram B 2 2 : ℝ) - (gram B 2 0 : ℝ) ^ 2
    push_cast; ring
  field_simp [hd1, hd2]
  linear_combination -hidR - (barD2 B : ℝ) * hu1

theorem dot_b3_bstar2 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) :
    dot4R (toVec4R (B 3)) (bstar2 B) = (barNu B 3 2 : ℝ) / (barD2 B : ℝ) := by
  have h1 : dot4R (toVec4R (B 3)) (toVec4R (B 2)) = (gram B 3 2 : ℝ) := (dot4_cast _ _).symm
  have h2 : dot4R (toVec4R (B 3)) (bstar0 B) = (barNu B 3 0 : ℝ) := (dot4_cast _ _).symm
  have h3 : dot4R (toVec4R (B 3)) (bstar1 B) = (barNu B 3 1 : ℝ) / (barD1 B : ℝ) := dot_bi_bstar1 B 3 hd1
  have hexpand : dot4R (toVec4R (B 3)) (bstar2 B) =
      dot4R (toVec4R (B 3)) (toVec4R (B 2))
      - ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * dot4R (toVec4R (B 3)) (bstar1 B)
      - ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B 3)) (bstar0 B) := by
    unfold bstar2 dot4R; ring
  rw [hexpand, h1, h2, h3]
  have hidR : (barD1 B : ℝ) * (barNu B 3 2 : ℝ) = (barD2 B : ℝ) * (barU1 B 3 2 : ℝ) - (barNu B 3 1 : ℝ) * (barNu B 2 1 : ℝ) := by
    have hid := bareiss_p1_id B 3 2
    have : barD1 B * barNu B 3 2 = barD2 B * barU1 B 3 2 - barNu B 3 1 * barNu B 2 1 := hid
    exact_mod_cast this
  have hu1 : (barU1 B 3 2 : ℝ) = (barD1 B : ℝ) * (gram B 3 2 : ℝ) - (barNu B 3 0 : ℝ) * (barNu B 2 0 : ℝ) := by
    change ((gram B 0 0 * gram B 3 2 - gram B 3 0 * gram B 2 0 : Int) : ℝ) =
      (gram B 0 0 : ℝ) * (gram B 3 2 : ℝ) - (gram B 3 0 : ℝ) * (gram B 2 0 : ℝ)
    push_cast; ring
  field_simp [hd1, hd2]
  linear_combination -hidR - (barD2 B : ℝ) * hu1

theorem dot_bstar3_bstar0 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) (hd3 : (barD3 B : ℝ) ≠ 0) :
    dot4R (bstar3 B) (bstar0 B) = 0 := by
  have h00 := bstar0_normSq B
  have h10 := dot_bstar1_bstar0 B hd1
  have h20 := dot_bstar2_bstar0 B hd1 hd2
  have hb30 : dot4R (toVec4R (B 3)) (bstar0 B) = (barNu B 3 0 : ℝ) := (dot4_cast _ _).symm
  have hexp : dot4R (bstar3 B) (bstar0 B) =
      dot4R (toVec4R (B 3)) (bstar0 B)
      - ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
      - ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar1 B) (bstar0 B)
      - ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * normSq4R (bstar0 B) := by
    unfold bstar3 normSq4R dot4R; ring
  rw [hexp, hb30, h20, h10, h00]; field_simp [hd1]; ring

theorem dot_bstar3_bstar1 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) (hd3 : (barD3 B : ℝ) ≠ 0) :
    dot4R (bstar3 B) (bstar1 B) = 0 := by
  have h01 : dot4R (bstar0 B) (bstar1 B) = 0 := by rw [dot4R_symm]; exact dot_bstar1_bstar0 B hd1
  have h11 := bstar1_normSq B hd1
  have h21 := dot_bstar2_bstar1 B hd1 hd2
  have hb31 : dot4R (toVec4R (B 3)) (bstar1 B) = (barNu B 3 1 : ℝ) / (barD1 B : ℝ) := dot_bi_bstar1 B 3 hd1
  have hexp : dot4R (bstar3 B) (bstar1 B) =
      dot4R (toVec4R (B 3)) (bstar1 B)
      - ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
      - ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * normSq4R (bstar1 B)
      - ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar0 B) (bstar1 B) := by
    unfold bstar3 normSq4R dot4R; ring
  rw [hexp, hb31, h21, h11, h01]; field_simp [hd1, hd2]; ring

theorem dot_bstar3_bstar2 (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) (hd3 : (barD3 B : ℝ) ≠ 0) :
    dot4R (bstar3 B) (bstar2 B) = 0 := by
  have h02 : dot4R (bstar0 B) (bstar2 B) = 0 := by rw [dot4R_symm]; exact dot_bstar2_bstar0 B hd1 hd2
  have h12 : dot4R (bstar1 B) (bstar2 B) = 0 := by rw [dot4R_symm]; exact dot_bstar2_bstar1 B hd1 hd2
  have h22 := bstar2_normSq B hd1 hd2
  have hb32 := dot_b3_bstar2 B hd1 hd2
  have hexp : dot4R (bstar3 B) (bstar2 B) =
      dot4R (toVec4R (B 3)) (bstar2 B)
      - ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * normSq4R (bstar2 B)
      - ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar1 B) (bstar2 B)
      - ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar0 B) (bstar2 B) := by
    unfold bstar3 normSq4R dot4R; ring
  rw [hexp, hb32, h22, h12, h02]; field_simp [hd2, hd3]; ring

theorem bstar3_normSq (B : Mat4) (hd1 : (barD1 B : ℝ) ≠ 0) (hd2 : (barD2 B : ℝ) ≠ 0) (hd3 : (barD3 B : ℝ) ≠ 0) :
    normSq4R (bstar3 B) = (gramDet4 B : ℝ) / (barD3 B : ℝ) := by
  have h00 := bstar0_normSq B
  have h11 := bstar1_normSq B hd1
  have h22 := bstar2_normSq B hd1 hd2
  have h10 := dot_bstar1_bstar0 B hd1
  have h20 := dot_bstar2_bstar0 B hd1 hd2
  have h21 := dot_bstar2_bstar1 B hd1 hd2
  have hb33 : dot4R (toVec4R (B 3)) (toVec4R (B 3)) = (gram B 3 3 : ℝ) := (dot4_cast _ _).symm
  have hb30 : dot4R (toVec4R (B 3)) (bstar0 B) = (barNu B 3 0 : ℝ) := (dot4_cast _ _).symm
  have hb31 : dot4R (toVec4R (B 3)) (bstar1 B) = (barNu B 3 1 : ℝ) / (barD1 B : ℝ) := dot_bi_bstar1 B 3 hd1
  have hb32 := dot_b3_bstar2 B hd1 hd2
  have hexp : normSq4R (bstar3 B) =
      dot4R (toVec4R (B 3)) (toVec4R (B 3))
      - 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (toVec4R (B 3)) (bstar2 B)
      - 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (toVec4R (B 3)) (bstar1 B)
      - 2 * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B 3)) (bstar0 B)
      + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
      + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
      + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
      + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
      + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
      + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
    unfold bstar3 normSq4R dot4R; ring
  rw [hexp, hb33, hb32, hb31, hb30, h22, h11, h00, h21, h20, h10]
  have hid1R : (barD1 B : ℝ) * (barU2 B 3 3 : ℝ) = (barD2 B : ℝ) * (barU1 B 3 3 : ℝ) - (barNu B 3 1 : ℝ) ^ 2 := by
    have : barD1 B * barU2 B 3 3 = barD2 B * barU1 B 3 3 - barNu B 3 1 ^ 2 := by
      unfold barNu; simpa [sq] using bareiss_p1_id B 3 3
    exact_mod_cast this
  have hid2R : (barD2 B : ℝ) * (gramDet4 B : ℝ) = (barD3 B : ℝ) * (barU2 B 3 3 : ℝ) - (barNu B 3 2 : ℝ) ^ 2 := by
    have : barD2 B * gramDet4 B = barD3 B * barU2 B 3 3 - barNu B 3 2 ^ 2 := by
      unfold barNu; simpa [sq] using bareiss_p2_id B
    exact_mod_cast this
  have hu1 : (barU1 B 3 3 : ℝ) = (barD1 B : ℝ) * (gram B 3 3 : ℝ) - (barNu B 3 0 : ℝ) ^ 2 := by
    change ((gram B 0 0 * gram B 3 3 - gram B 3 0 * gram B 3 0 : Int) : ℝ) =
      (gram B 0 0 : ℝ) * (gram B 3 3 : ℝ) - (gram B 3 0 : ℝ) ^ 2
    push_cast; ring
  field_simp [hd1, hd2, hd3]
  linear_combination -(barD1 B : ℝ) * hid2R - (barD3 B : ℝ) * hid1R - (barD3 B : ℝ) * (barD2 B : ℝ) * hu1

/-! ## Positivity and Hadamard Upper Bounds on Bareiss Entries -/

theorem barD_pos {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4) (hpad : RowPadded k B)
    (hdet : (extractBasis hk4 B).det ≠ 0) :
    ∀ p : Fin 5, p.val ≤ k → 0 < barD B p := by
  have hcol_nz : ∀ c : Fin k, B ⟨c.val, by omega⟩ ≠ 0 := by
    intro c hzero
    apply hdet
    apply Matrix.det_eq_zero_of_column_eq_zero c
    intro r
    simp [extractBasis, congrFun hzero ⟨r.val, by omega⟩]
  have hd1_pos : 0 < barD1 B := by
    have h0 := hcol_nz ⟨0, by omega⟩
    have hnn := normSq4_nonneg (B 0)
    have hne : normSq4 (B 0) ≠ 0 := by
      intro hz
      have hzR : normSq4R (toVec4R (B 0)) = 0 := by rw [← normSq4_cast, hz]; simp
      have hvec := (normSq4R_eq_zero_iff _).mp hzR
      apply h0; funext r
      have hr : (B 0 r : ℝ) = 0 := congrFun hvec r
      exact_mod_cast hr
    change 0 < normSq4 (B 0); omega
  have hdk_pos : 0 < barD B ⟨k, by omega⟩ := by
    rw [barD_eq_det_sq hk1 hk4 B hpad]
    exact sq_pos_of_ne_zero hdet
  have hlin_indep : ∀ (c0 c1 c2 c3 : ℝ),
      (k ≤ 1 → c1 = 0) → (k ≤ 2 → c2 = 0) → (k ≤ 3 → c3 = 0) →
      (∀ r : Fin 4, c0 * toVec4R (B 0) r + c1 * toVec4R (B 1) r + c2 * toVec4R (B 2) r + c3 * toVec4R (B 3) r = 0) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h1 h2 h3 hsum
    let coeff : Fin k → ℝ := fun j =>
      match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
    let M : Matrix (Fin k) (Fin k) ℝ := (extractBasis hk4 B).map (Int.cast : Int → ℝ)
    have hMdet : M.det ≠ 0 := by
      have hmap : M.det = ((extractBasis hk4 B).det : ℝ) :=
        ((Int.castRingHom ℝ).map_det (extractBasis hk4 B)).symm
      rw [hmap]
      exact_mod_cast hdet
    have hMv : M.mulVec coeff = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, M, Matrix.map_apply, extractBasis, Matrix.of_apply, Pi.zero_apply]
      have hr := hsum ⟨r.val, by omega⟩
      unfold toVec4R at hr
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · simp only [Fin.sum_univ_one, coeff, Fin.val_zero]; rw [h1 (by omega), h2 (by omega), h3 (by omega)] at hr
        change (B 0 ⟨r.val, _⟩ : ℝ) * c0 = 0; linarith
      · simp only [Fin.sum_univ_two, coeff, Fin.val_zero, Fin.val_one]; rw [h2 (by omega), h3 (by omega)] at hr
        change (B 0 ⟨r.val, _⟩ : ℝ) * c0 + (B 1 ⟨r.val, _⟩ : ℝ) * c1 = 0; linarith
      · simp only [Fin.sum_univ_three, coeff, Fin.val_zero, Fin.val_one, Fin.val_two]; rw [h3 (by omega)] at hr
        change (B 0 ⟨r.val, _⟩ : ℝ) * c0 + (B 1 ⟨r.val, _⟩ : ℝ) * c1 + (B 2 ⟨r.val, _⟩ : ℝ) * c2 = 0; linarith
      · simp only [Fin.sum_univ_four, coeff, Fin.val_zero, Fin.val_one, Fin.val_two]
        change (B 0 ⟨r.val, _⟩ : ℝ) * c0 + (B 1 ⟨r.val, _⟩ : ℝ) * c1 + (B 2 ⟨r.val, _⟩ : ℝ) * c2 + (B 3 ⟨r.val, _⟩ : ℝ) * c3 = 0; linarith
    have hcoeff0 : coeff = 0 := Matrix.eq_zero_of_mulVec_eq_zero hMdet hMv
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun hcoeff0 ⟨0, by omega⟩
    · by_cases hk2 : 2 ≤ k
      · exact congrFun hcoeff0 ⟨1, by omega⟩
      · exact h1 (by omega)
    · by_cases hk3 : 3 ≤ k
      · exact congrFun hcoeff0 ⟨2, by omega⟩
      · exact h2 (by omega)
    · by_cases hk4' : 4 ≤ k
      · exact congrFun hcoeff0 ⟨3, by omega⟩
      · exact h3 (by omega)
  have hd2_pos : 2 ≤ k → 0 < barD2 B := by
    intro hk2
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
    have hne : bstar1 B ≠ 0 := by
      intro hz
      have hres := hlin_indep (-((barNu B 1 0 : ℝ) / (barD1 B : ℝ))) 1 0 0 (by omega) (fun _ => rfl) (fun _ => rfl)
        (fun r => by
          have hr : bstar1 B r = 0 := congrFun hz r
          unfold bstar1 bstar0 at hr; linarith)
      norm_num at hres
    have hpos : 0 < normSq4R (bstar1 B) :=
      lt_of_le_of_ne (normSq4R_nonneg _) (Ne.symm (mt (normSq4R_eq_zero_iff _).mp hne))
    rw [bstar1_normSq B hd1R] at hpos
    have hd1R_pos : (0 : ℝ) < barD1 B := by exact_mod_cast hd1_pos
    have hd2R_pos : (0 : ℝ) < barD2 B := (div_pos_iff_of_pos_right hd1R_pos).mp hpos
    exact_mod_cast hd2R_pos
  have hd3_pos : 3 ≤ k → 0 < barD3 B := by
    intro hk3
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
    have hd2P : 0 < barD2 B := hd2_pos (by omega)
    have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2P.ne'
    have hne : bstar2 B ≠ 0 := by
      intro hz
      have hres := hlin_indep
        ((barNu B 2 1 : ℝ) / (barD2 B : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) - (barNu B 2 0 : ℝ) / (barD1 B : ℝ))
        (-((barNu B 2 1 : ℝ) / (barD2 B : ℝ))) 1 0 (by omega) (by omega) (fun _ => rfl)
        (fun r => by
          have hr : bstar2 B r = 0 := congrFun hz r
          unfold bstar2 bstar1 bstar0 at hr; linarith)
      norm_num at hres
    have hpos : 0 < normSq4R (bstar2 B) :=
      lt_of_le_of_ne (normSq4R_nonneg _) (Ne.symm (mt (normSq4R_eq_zero_iff _).mp hne))
    rw [bstar2_normSq B hd1R hd2R] at hpos
    have hd2R_pos : (0 : ℝ) < barD2 B := by exact_mod_cast hd2P
    have hd3R_pos : (0 : ℝ) < barD3 B := (div_pos_iff_of_pos_right hd2R_pos).mp hpos
    exact_mod_cast hd3R_pos
  intro p hp
  fin_cases p <;> dsimp only at hp ⊢
  · change (0 : Int) < 1; omega
  · exact hd1_pos
  · exact hd2_pos (by omega)
  · exact hd3_pos (by omega)
  · have : k = 4 := by omega
    subst this; exact hdk_pos

theorem barU1_diag_bounds (B : Mat4) (i : Fin 4) :
    0 ≤ barU1 B i i ∧ barU1 B i i ≤ normSq4 (B 0) * normSq4 (B i) := by
  unfold barU1 gram
  have hcs := cauchy_schwarz_4 (B i) (B 0)
  have hsq : 0 ≤ (dot4 (B i) (B 0)) ^ 2 := sq_nonneg _
  change 0 ≤ normSq4 (B 0) * normSq4 (B i) - dot4 (B i) (B 0) * dot4 (B i) (B 0) ∧
    normSq4 (B 0) * normSq4 (B i) - dot4 (B i) (B 0) * dot4 (B i) (B 0) ≤ normSq4 (B 0) * normSq4 (B i)
  constructor <;> nlinarith [hcs, hsq]

theorem barU1_off_sq_le (B : Mat4) (i j : Fin 4) :
    barU1 B i j ^ 2 ≤ barU1 B i i * barU1 B j j := by
  by_cases hd1 : barD1 B = 0
  · have h0 : normSq4 (B 0) = 0 := hd1
    have hcs_i := cauchy_schwarz_4 (B i) (B 0)
    have hcs_j := cauchy_schwarz_4 (B j) (B 0)
    rw [h0, mul_zero] at hcs_i hcs_j
    have hi0 : dot4 (B i) (B 0) = 0 := sq_eq_zero_iff.mp (le_antisymm hcs_i (sq_nonneg _))
    have hj0 : dot4 (B j) (B 0) = 0 := sq_eq_zero_iff.mp (le_antisymm hcs_j (sq_nonneg _))
    unfold barU1 gram
    have h0' : dot4 (B 0) (B 0) = 0 := h0
    simp [h0', hi0, hj0]
  · have hd1_pos : (0 : ℝ) < barD1 B := by
      have hnn := normSq4_nonneg (B 0)
      have hne : normSq4 (B 0) ≠ 0 := hd1
      exact_mod_cast (by omega : 0 < normSq4 (B 0))
    let ui : Vec4R := fun r => (barD1 B : ℝ) * toVec4R (B i) r - (gram B i 0 : ℝ) * toVec4R (B 0) r
    let uj : Vec4R := fun r => (barD1 B : ℝ) * toVec4R (B j) r - (gram B j 0 : ℝ) * toVec4R (B 0) r
    have hcs := cauchy_schwarz_4R ui uj
    have hdu : dot4R ui uj = (barD1 B : ℝ) * (barU1 B i j : ℝ) := by
      unfold ui uj barU1 barD1 dot4R toVec4R gram dot4; push_cast; ring
    have hui : normSq4R ui = (barD1 B : ℝ) * (barU1 B i i : ℝ) := by
      unfold ui barU1 barD1 normSq4R dot4R toVec4R gram dot4; push_cast; ring
    have huj : normSq4R uj = (barD1 B : ℝ) * (barU1 B j j : ℝ) := by
      unfold uj barU1 barD1 normSq4R dot4R toVec4R gram dot4; push_cast; ring
    rw [hdu, hui, huj] at hcs
    have hd1_sq : (0 : ℝ) < (barD1 B : ℝ) ^ 2 := sq_pos_of_pos hd1_pos
    have hR : (barU1 B i j : ℝ) ^ 2 ≤ (barU1 B i i : ℝ) * (barU1 B j j : ℝ) := by
      nlinarith [hcs, hd1_sq]
    exact_mod_cast hR

theorem barU2_diag_bounds (B : Mat4) (hd1 : 0 < barD1 B) (hd2 : 0 < barD2 B) (i : Fin 4) :
    0 ≤ barU2 B i i ∧ barU2 B i i ≤ normSq4 (B 0) * normSq4 (B 1) * normSq4 (B i) := by
  have hid := bareiss_p1_id B i i
  have hcs := barU1_off_sq_le B i 1
  have h1 := barU1_diag_bounds B 1
  have hi := barU1_diag_bounds B i
  have hnn : 0 ≤ barU2 B i i := by
    have hd2_eq : barD2 B = barU1 B 1 1 := rfl
    nlinarith [hid, hcs, hd1, hd2_eq]
  have hle : barD1 B * barU2 B i i ≤ barD1 B * (normSq4 (B 0) * normSq4 (B 1) * normSq4 (B i)) := by
    have hsq : 0 ≤ barU1 B i 1 * barU1 B i 1 := mul_self_nonneg _
    have hbarD2_le : barD2 B ≤ normSq4 (B 0) * normSq4 (B 1) := h1.2
    have hbarD1_eq : barD1 B = normSq4 (B 0) := rfl
    have hprod : barD2 B * barU1 B i i ≤ (normSq4 (B 0) * normSq4 (B 1)) * (normSq4 (B 0) * normSq4 (B i)) :=
      mul_le_mul hbarD2_le hi.2 hi.1 (by have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1); positivity)
    rw [hbarD1_eq]; nlinarith [hid, hsq, hprod, hbarD1_eq]
  exact ⟨hnn, by nlinarith [hle, hd1]⟩

theorem barU2_off_sq_le (B : Mat4) (hd1 : 0 < barD1 B) (hd2 : 0 < barD2 B) (i j : Fin 4) :
    barU2 B i j ^ 2 ≤ barU2 B i i * barU2 B j j := by
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
  let proj (t : Fin 4) : Vec4R := fun r =>
    toVec4R (B t) r
    - ((barU1 B t 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
    - ((gram B t 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r
  have hcs := cauchy_schwarz_4R (proj i) (proj j)
  have hdot_proj : ∀ a b : Fin 4, dot4R (proj a) (proj b) = (barU2 B a b : ℝ) / (barD2 B : ℝ) := by
    intro a b
    have h00 := bstar0_normSq B
    have h11 := bstar1_normSq B hd1R
    have h10 := dot_bstar1_bstar0 B hd1R
    have hab : dot4R (toVec4R (B a)) (toVec4R (B b)) = (gram B a b : ℝ) := (dot4_cast _ _).symm
    have ha0 : dot4R (toVec4R (B a)) (bstar0 B) = (gram B a 0 : ℝ) := (dot4_cast _ _).symm
    have hb0 : dot4R (toVec4R (B b)) (bstar0 B) = (gram B b 0 : ℝ) := (dot4_cast _ _).symm
    have ha1 := dot_bi_bstar1 B a hd1R
    have hb1 := dot_bi_bstar1 B b hd1R
    have hexp : dot4R (proj a) (proj b) =
        dot4R (toVec4R (B a)) (toVec4R (B b))
        - ((barU1 B b 1 : ℝ) / (barD2 B : ℝ)) * dot4R (toVec4R (B a)) (bstar1 B)
        - ((gram B b 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B a)) (bstar0 B)
        - ((barU1 B a 1 : ℝ) / (barD2 B : ℝ)) * dot4R (toVec4R (B b)) (bstar1 B)
        - ((gram B a 0 : ℝ) / (barD1 B : ℝ)) * dot4R (toVec4R (B b)) (bstar0 B)
        + ((barU1 B a 1 : ℝ) / (barD2 B : ℝ)) * ((barU1 B b 1 : ℝ) / (barD2 B : ℝ)) * normSq4R (bstar1 B)
        + ((gram B a 0 : ℝ) / (barD1 B : ℝ)) * ((gram B b 0 : ℝ) / (barD1 B : ℝ)) * normSq4R (bstar0 B)
        + (((barU1 B a 1 : ℝ) / (barD2 B : ℝ)) * ((gram B b 0 : ℝ) / (barD1 B : ℝ))
          + ((barU1 B b 1 : ℝ) / (barD2 B : ℝ)) * ((gram B a 0 : ℝ) / (barD1 B : ℝ))) * dot4R (bstar1 B) (bstar0 B) := by
      unfold proj normSq4R dot4R; ring
    rw [hexp, hab, ha1, hb1, ha0, hb0, h11, h00, h10]
    have hidR : (barD1 B : ℝ) * (barU2 B a b : ℝ) = (barD2 B : ℝ) * (barU1 B a b : ℝ) - (barU1 B a 1 : ℝ) * (barU1 B b 1 : ℝ) := by
      exact_mod_cast bareiss_p1_id B a b
    have hu1 : (barU1 B a b : ℝ) = (barD1 B : ℝ) * (gram B a b : ℝ) - (gram B a 0 : ℝ) * (gram B b 0 : ℝ) := by
      unfold barU1 barD1; push_cast; ring
    field_simp [hd1R, hd2R]
    linear_combination -hidR - (barD2 B : ℝ) * hu1
  have hij := hdot_proj i j
  have hii : normSq4R (proj i) = (barU2 B i i : ℝ) / (barD2 B : ℝ) := hdot_proj i i
  have hjj : normSq4R (proj j) = (barU2 B j j : ℝ) / (barD2 B : ℝ) := hdot_proj j j
  rw [hij, hii, hjj] at hcs
  have hd2_sq : (0 : ℝ) < (barD2 B : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hd2)
  have hR : (barU2 B i j : ℝ) ^ 2 ≤ (barU2 B i i : ℝ) * (barU2 B j j : ℝ) := by
    have : ((barU2 B i j : ℝ) ^ 2) / (barD2 B : ℝ) ^ 2 ≤ ((barU2 B i i : ℝ) * (barU2 B j j : ℝ)) / (barD2 B : ℝ) ^ 2 := by
      simpa [div_pow, div_mul_div_comm, sq] using hcs
    exact (div_le_div_iff_of_pos_right hd2_sq).mp this
  exact_mod_cast hR

theorem gramDet4_le (B : Mat4) (hd1 : 0 < barD1 B) (hd2 : 0 < barD2 B) :
    0 ≤ gramDet4 B ∧ gramDet4 B ≤ normSq4 (B 0) * normSq4 (B 1) * normSq4 (B 2) * normSq4 (B 3) := by
  have hid := bareiss_p2_id B
  have hcs := barU2_off_sq_le B hd1 hd2 3 2
  have h2 := barU2_diag_bounds B hd1 hd2 2
  have h3 := barU2_diag_bounds B hd1 hd2 3
  have hnn : 0 ≤ gramDet4 B := by
    have hd3_eq : barD3 B = barU2 B 2 2 := rfl
    nlinarith [hid, hcs, hd2, hd3_eq]
  have hle : gramDet4 B ≤ normSq4 (B 0) * normSq4 (B 1) * normSq4 (B 2) * normSq4 (B 3) := by
    by_cases hd3 : barD3 B = 0
    · have : barD2 B * gramDet4 B ≤ 0 := by rw [hd3] at hid; nlinarith [mul_self_nonneg (barU2 B 3 2)]
      have h0 : gramDet4 B ≤ 0 := by nlinarith
      have hpos : 0 ≤ normSq4 (B 0) * normSq4 (B 1) * normSq4 (B 2) * normSq4 (B 3) := by
        have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1)
        have := normSq4_nonneg (B 2); have := normSq4_nonneg (B 3); positivity
      linarith
    · have hd3_pos : 0 < barD3 B := by have := h2.1; change 0 ≤ barD3 B at this; omega
      have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
      have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
      have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3_pos.ne'
      have h3n := bstar3_normSq B hd1R hd2R hd3R
      have hle3 : normSq4R (bstar3 B) ≤ normSq4R (toVec4R (B 3)) := by
        have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
        have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
        have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
        have h10 := dot_bstar1_bstar0 B hd1R
        have h20 := dot_bstar2_bstar0 B hd1R hd2R
        have h21 := dot_bstar2_bstar1 B hd1R hd2R
        have hpyth : normSq4R (toVec4R (B 3)) =
            normSq4R (bstar3 B)
            + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
            + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
            + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar3 B) (bstar2 B)
            + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar3 B) (bstar1 B)
            + 2 * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar3 B) (bstar0 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
            + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
          have hb3 : ∀ r, toVec4R (B 3) r = bstar3 B r
              + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * bstar2 B r
              + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
              + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar3; ring
          unfold normSq4R dot4R; simp only [hb3]; ring
        rw [hpyth, h32, h31, h30, h21, h20, h10]
        nlinarith [sq_nonneg ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)),
          sq_nonneg ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)),
          sq_nonneg ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)),
          normSq4R_nonneg (bstar2 B), normSq4R_nonneg (bstar1 B), normSq4R_nonneg (bstar0 B)]
      rw [h3n, ← normSq4_cast] at hle3
      have hd3R_pos : (0 : ℝ) < barD3 B := by exact_mod_cast hd3_pos
      have hdet_le_d3 : (gramDet4 B : ℝ) ≤ (normSq4 (B 3) : ℝ) * (barD3 B : ℝ) :=
        (div_le_iff₀ hd3R_pos).mp hle3
      have hdet_le_int : gramDet4 B ≤ barD3 B * normSq4 (B 3) := by
        have : gramDet4 B ≤ normSq4 (B 3) * barD3 B := by exact_mod_cast hdet_le_d3
        linarith [mul_comm (normSq4 (B 3)) (barD3 B)]
      have hd3_le : barD3 B ≤ normSq4 (B 0) * normSq4 (B 1) * normSq4 (B 2) := h2.2
      nlinarith [hdet_le_int, hd3_le, normSq4_nonneg (B 3)]
  exact ⟨hnn, hle⟩

end HermiteSVP.Dim4
