import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Pure integer proofs of the exact Hermite constants in dimensions 1, 2, 3, and 4:
- `k = 1`: `‖v‖² ≤ det(B)²`
- `k = 2`: `3 * ‖v‖⁴ ≤ 4 * det(B)²`
- `k = 3`: `‖v‖⁶ ≤ 2 * det(B)²`
- `k = 4`: `‖v‖⁸ ≤ 4 * det(B)²`

Dimensions 2 and 3 use `Nat.find` on the positive-definite integer Gram matrix
`G = Bᵀ B`, an expectation/sign-flip argument showing the successive minima form a
full `ℤ`-basis, and three exact SOS identities. Dimension 4 applies self-dual
Mordell to the integer lattice `B ℤ⁴` and scaled dual `adjugate(B)ᵀ ℤ⁴`, reducing
directly to the 3D Gram-matrix theorem with zero compactness or real analysis. -/

namespace HermiteSVP.Dim4

/-- Integer quadratic form `xᵀ G x`. -/
def qform {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) : Int :=
  ∑ i, ∑ j, x i * G i j * x j

/-- Symmetric bilinear form `xᵀ G y`. -/
def bform {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x y : Fin k → Int) : Int :=
  ∑ i, ∑ j, x i * G i j * y j

/-- `G` is a symmetric positive-definite integer `k × k` matrix. -/
structure PosDefInt (k : Nat) (G : Matrix (Fin k) (Fin k) Int) : Prop where
  symm : ∀ i j, G i j = G j i
  pos : ∀ x : Fin k → Int, x ≠ 0 → 0 < qform G x

theorem qform_zero {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : qform G 0 = 0 := by
  simp [qform]

theorem qform_neg {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) :
    qform G (-x) = qform G x := by
  simp [qform]

theorem bform_symm {k : Nat} {G : Matrix (Fin k) (Fin k) Int} (hG : G.IsSymm)
    (x y : Fin k → Int) : bform G x y = bform G y x := by
  unfold bform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : G j i = G i j := by
    have := congrFun (congrFun hG.eq i) j
    exact this
  rw [hij]; ring

theorem qform_add_smul {k : Nat} {G : Matrix (Fin k) (Fin k) Int} (hS : ∀ i j, G i j = G j i)
    (x y : Fin k → Int) (t : Int) :
    qform G (fun i => x i + t * y i) = qform G x + 2 * t * bform G x y + t ^ 2 * qform G y := by
  unfold qform bform
  have h1 : ∀ i j, (x i + t * y i) * G i j * (x j + t * y j) =
      x i * G i j * x j + t * (x i * G i j * y j) + t * (y i * G i j * x j) +
      t ^ 2 * (y i * G i j * y j) := fun i j => by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ i, ∑ j, y i * G i j * x j) = ∑ i, ∑ j, x i * G i j * y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS j i]; ring
  rw [hswap]; ring

theorem qform_eq_bform {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) :
    qform G x = bform G x x := rfl

theorem bform_add_left {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x y z : Fin k → Int) :
    bform G (x + y) z = bform G x z + bform G y z := by
  simp [bform, add_mul, Finset.sum_add_distrib]

theorem bform_smul_left {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (t : Int) (x y : Fin k → Int) :
    bform G (t • x) y = t * bform G x y := by
  simp [bform, Finset.mul_sum, mul_assoc]

theorem bform_eq_dot {m k : Nat} (M : Matrix (Fin m) (Fin k) Int) (x y : Fin k → Int) :
    bform (M.transpose * M) x y = ∑ r : Fin m, (∑ i, M r i * x i) * (∑ j, M r j * y j) := by
  unfold bform
  calc ∑ i, ∑ j, x i * (M.transpose * M) i j * y j
      = ∑ i, ∑ j, ∑ r, x i * (M r i * M r j) * y j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ r, ∑ j, (M r i * x i) * (M r j * y j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r, ∑ i, ∑ j, (M r i * x i) * (M r j * y j) := Finset.sum_comm
    _ = ∑ r, (∑ i, M r i * x i) * (∑ j, M r j * y j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]

theorem qform_gram {m k : Nat} (M : Matrix (Fin m) (Fin k) Int) (x : Fin k → Int) :
    qform (M.transpose * M) x = ∑ r : Fin m, (∑ i, M r i * x i) ^ 2 := by
  simpa [qform_eq_bform, sq] using bform_eq_dot M x x

theorem posDefInt_gram {m k : Nat} (M : Matrix (Fin m) (Fin k) Int)
    (hinj : ∀ x : Fin k → Int, (∀ r, ∑ i, M r i * x i = 0) → x = 0) :
    PosDefInt k (M.transpose * M) where
  symm i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  pos x hx := by
    rw [qform_gram]
    have hne : ∃ r : Fin m, ∑ i, M r i * x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (hinj x h)
    obtain ⟨r0, hr0⟩ := hne
    have hpos : 0 < (∑ i, M r0 i * x i) ^ 2 := sq_pos_of_ne_zero hr0
    exact hpos.trans_le (Finset.single_le_sum (f := fun r : Fin m => (∑ i, M r i * x i) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ r0))

theorem gram_det_mul_eq {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (U : Matrix (Fin k) (Fin k) Int) :
    (U.transpose * G * U).det = U.det ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Core 2D Hermite inequality: `3 * a * b ≤ 4 * det(G)` when `0 < a ≤ b`, `|2x| ≤ a`. -/
theorem hermite2_alg {a b x : Int} (ha : 0 < a) (hab : a ≤ b) (hx : |2 * x| ≤ a) :
    3 * (a * a) ≤ 4 * (a * b - x * x) := by
  have hx2 : 4 * x * x ≤ a * a := by
    have h1 := abs_le.mp hx
    nlinarith
  nlinarith

/-- Core 3D Minkowski algebraic inequality: `a * b * c ≤ 2 * det(G)` for any
3D Minkowski-reduced symmetric Gram matrix `[[a,x,y],[x,b,z],[y,z,c]]`. -/
theorem hermite3_alg {a b c x y z : Int}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : |2 * x| ≤ a) (hy : |2 * y| ≤ a) (hz : |2 * z| ≤ b)
    (h111 : a + b + c + 2 * x + 2 * y + 2 * z ≥ c)
    (h1n1 : a + b + c - 2 * x + 2 * y - 2 * z ≥ c)
    (h11n : a + b + c - 2 * x - 2 * y + 2 * z ≥ c)
    (hn11 : a + b + c + 2 * x - 2 * y - 2 * z ≥ c) :
    a * b * c ≤ 2 * (a * (b * c - z * z) - x * (x * c - y * z) + y * (x * z - y * b)) := by
  -- Reduce to `c = b` using `a * b - 2 * x * x ≥ 0`.
  have hx1 := abs_le.mp hx
  have hy1 := abs_le.mp hy
  have hz1 := abs_le.mp hz
  have hcoef_c : 0 ≤ a * b - 2 * x * x := by nlinarith
  have hdrop_c : 0 ≤ a * b * b - 2 * b * x * x - 2 * b * y * y - 2 * a * z * z + 4 * x * y * z := by
    -- Switch to `ℝ` so we can divide by `a` and `b` cleanly and invoke `nlinarith`.
    have hgoalR : (0 : ℝ) ≤ (a : ℝ) * b * b - 2 * b * x * x - 2 * b * y * y - 2 * a * z * z + 4 * x * y * z := by
      have haR : (0 : ℝ) < a := by exact_mod_cast ha
      have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hxR : - (a : ℝ) ≤ 2 * (x : ℝ) ∧ 2 * (x : ℝ) ≤ (a : ℝ) :=
        ⟨by exact_mod_cast hx1.1, by exact_mod_cast hx1.2⟩
      have hyR : - (a : ℝ) ≤ 2 * (y : ℝ) ∧ 2 * (y : ℝ) ≤ (a : ℝ) :=
        ⟨by exact_mod_cast hy1.1, by exact_mod_cast hy1.2⟩
      have hzR : - (b : ℝ) ≤ 2 * (z : ℝ) ∧ 2 * (z : ℝ) ≤ (b : ℝ) :=
        ⟨by exact_mod_cast hz1.1, by exact_mod_cast hz1.2⟩
      have hbpos : (0 : ℝ) < b := lt_of_lt_of_le haR habR
      -- Flip signs of (x, y, z) to make x, y ≥ 0
      suffices ∀ (X Y Z : ℝ),
          0 ≤ X → 0 ≤ Y → 2 * X ≤ a → 2 * Y ≤ a → - (b : ℝ) ≤ 2 * Z → 2 * Z ≤ b →
          (0 ≤ Z ∨ (Z < 0 ∧ 2 * (-Z) ≤ (a : ℝ) + b - 2 * X - 2 * Y)) →
          0 ≤ (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * Z * Z + 4 * X * Y * Z by
        by_cases hx0 : 0 ≤ (x : ℝ)
        · by_cases hy0 : 0 ≤ (y : ℝ)
          · rcases le_or_gt 0 (z : ℝ) with hz0 | hz0
            · exact this x y z hx0 hy0 hxR.2 hyR.2 hzR.1 hzR.2 (Or.inl hz0)
            · have hm : 2 * (-(z : ℝ)) ≤ (a : ℝ) + b - 2 * x - 2 * y := by
                have : (a : ℝ) + b + c - 2 * x - 2 * y + 2 * z ≥ c := by exact_mod_cast h11n
                linarith only [this]
              exact this x y z hx0 hy0 hxR.2 hyR.2 hzR.1 hzR.2 (Or.inr ⟨hz0, hm⟩)
          · push Not at hy0
            rcases le_or_gt 0 (-(z : ℝ)) with hz0 | hz0
            · have heq := this x (-y) (-z) hx0 (by linarith only [hy0]) hxR.2 (by linarith only [hyR.1])
                (by linarith only [hzR.2]) (by linarith only [hzR.1]) (Or.inl hz0)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
            · have hm : 2 * (-(-(z : ℝ))) ≤ (a : ℝ) + b - 2 * x - 2 * (-y) := by
                have : (a : ℝ) + b + c - 2 * x + 2 * y - 2 * z ≥ c := by exact_mod_cast h1n1
                linarith only [this]
              have heq := this x (-y) (-z) hx0 (by linarith only [hy0]) hxR.2 (by linarith only [hyR.1])
                (by linarith only [hzR.2]) (by linarith only [hzR.1]) (Or.inr ⟨hz0, hm⟩)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
        · push Not at hx0
          by_cases hy0 : 0 ≤ (y : ℝ)
          · rcases le_or_gt 0 (-(z : ℝ)) with hz0 | hz0
            · have heq := this (-x) y (-z) (by linarith only [hx0]) hy0 (by linarith only [hxR.1]) hyR.2
                (by linarith only [hzR.2]) (by linarith only [hzR.1]) (Or.inl hz0)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
            · have hm : 2 * (-(-(z : ℝ))) ≤ (a : ℝ) + b - 2 * (-x) - 2 * y := by
                have : (a : ℝ) + b + c + 2 * x - 2 * y - 2 * z ≥ c := by exact_mod_cast hn11
                linarith only [this]
              have heq := this (-x) y (-z) (by linarith only [hx0]) hy0 (by linarith only [hxR.1]) hyR.2
                (by linarith only [hzR.2]) (by linarith only [hzR.1]) (Or.inr ⟨hz0, hm⟩)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
          · push Not at hy0
            rcases le_or_gt 0 (z : ℝ) with hz0 | hz0
            · have heq := this (-x) (-y) z (by linarith only [hx0]) (by linarith only [hy0])
                (by linarith only [hxR.1]) (by linarith only [hyR.1]) hzR.1 hzR.2 (Or.inl hz0)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
            · have hm : 2 * (-(z : ℝ)) ≤ (a : ℝ) + b - 2 * (-x) - 2 * (-y) := by
                have : (a : ℝ) + b + c + 2 * x + 2 * y + 2 * z ≥ c := by exact_mod_cast h111
                linarith only [this]
              have heq := this (-x) (-y) z (by linarith only [hx0]) (by linarith only [hy0])
                (by linarith only [hxR.1]) (by linarith only [hyR.1]) hzR.1 hzR.2 (Or.inr ⟨hz0, hm⟩)
              calc (0 : ℝ) ≤ _ := heq
                _ = _ := by ring
      intro X Y Z hX0 hY0 hX1 hY1 hZlo hZhi hcase
      set u : ℝ := 2 * X / a with hu_def
      set v : ℝ := 2 * Y / a with hv_def
      have hu0 : 0 ≤ u := div_nonneg (by linarith) haR.le
      have hv0 : 0 ≤ v := div_nonneg (by linarith) haR.le
      have hu1 : u ≤ 1 := (div_le_one haR).mpr hX1
      have hv1 : v ≤ 1 := (div_le_one haR).mpr hY1
      have hXeq : X = u * a / 2 := by rw [hu_def]; field_simp
      have hYeq : Y = v * a / 2 := by rw [hv_def]; field_simp
      rcases hcase with hZ0 | hZmink
      · -- Case 1: X, Y, Z ≥ 0
        set t : ℝ := 2 * Z / b with ht_def
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hbpos.le
        have ht1 : t ≤ 1 := (div_le_one hbpos).mpr hZhi
        have hZeq : Z = t * b / 2 := by rw [ht_def]; field_simp
        have hrew : (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * Z * Z + 4 * X * Y * Z =
            (a : ℝ) * b * b * (1 - t * t / 2) + (a : ℝ) * a * b * (u * v * t / 2 - (u * u + v * v) / 2) := by
          rw [hXeq, hYeq, hZeq]; ring
        rw [hrew]
        have ht_sq : t * t ≤ 1 := by nlinarith only [ht0, ht1]
        have hcoeff : 0 ≤ 1 - t * t / 2 := by linarith only [ht_sq]
        have hstep : (a : ℝ) * a * b * (1 - t * t / 2) ≤ (a : ℝ) * b * b * (1 - t * t / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habR haR.le) hbpos.le) hcoeff
        have hsos : 2 - u * u - v * v - t * t + u * v * t =
            (1 - t) * (2 + t - u * u - v * v) + t * ((1 - u) * (1 - v) + u * (1 - u) + v * (1 - v)) := by ring
        have hu_sq : u * u ≤ 1 := by nlinarith only [hu0, hu1]
        have hv_sq : v * v ≤ 1 := by nlinarith only [hv0, hv1]
        have huv_nn : 0 ≤ (1 - u) * (1 - v) + u * (1 - u) + v * (1 - v) :=
          add_nonneg (add_nonneg (mul_nonneg (by linarith only [hu1]) (by linarith only [hv1]))
            (mul_nonneg hu0 (by linarith only [hu1]))) (mul_nonneg hv0 (by linarith only [hv1]))
        have hnonneg : 0 ≤ 2 - u * u - v * v - t * t + u * v * t := by
          rw [hsos]
          exact add_nonneg (mul_nonneg (by linarith only [ht1]) (by linarith only [ht0, hu_sq, hv_sq]))
                           (mul_nonneg ht0 huv_nn)
        have haab : 0 ≤ (a : ℝ) * a * b := mul_nonneg (mul_nonneg haR.le haR.le) hbpos.le
        have hcomb : (a : ℝ) * a * b * (1 - t * t / 2) + (a : ℝ) * a * b * (u * v * t / 2 - (u * u + v * v) / 2) =
            (a : ℝ) * a * b / 2 * (2 - u * u - v * v - t * t + u * v * t) := by ring
        linarith only [hstep, hcomb, mul_nonneg (div_nonneg haab (by norm_num : (0 : ℝ) ≤ 2)) hnonneg]
      · -- Case 2: X, Y ≥ 0, Z < 0, set W = -Z > 0
        obtain ⟨hZneg, hZmink⟩ := hZmink
        set W : ℝ := -Z with hW_def
        have hW_nn : 0 ≤ W := by linarith only [hZneg]
        have hWhi : 2 * W ≤ b := by linarith only [hZlo]
        by_cases huv : u + v ≤ 1
        · set t : ℝ := 2 * W / b with ht_def
          have ht0 : 0 ≤ t := div_nonneg (by linarith only [hW_nn]) hbpos.le
          have ht1 : t ≤ 1 := (div_le_one hbpos).mpr hWhi
          have hZeq : Z = -(t * b / 2) := by rw [ht_def, hW_def]; field_simp
          have hrew : (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * Z * Z + 4 * X * Y * Z =
              (a : ℝ) * b * b * (1 - t * t / 2) + (a : ℝ) * a * b * (-u * v * t / 2 - (u * u + v * v) / 2) := by
            rw [hXeq, hYeq, hZeq]; ring
          rw [hrew]
          have ht_sq : t * t ≤ 1 := by nlinarith only [ht0, ht1]
          have hcoeff : 0 ≤ 1 - t * t / 2 := by linarith only [ht_sq]
          have hstep : (a : ℝ) * a * b * (1 - t * t / 2) ≤ (a : ℝ) * b * b * (1 - t * t / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habR haR.le) hbpos.le) hcoeff
          have hsos : 2 - u * u - v * v - t * t - u * v * t =
              (1 - t * t) + (1 - (u + v) ^ 2) + u * v * (2 - t) := by ring
          have huv_sq : (u + v) ^ 2 ≤ 1 := by nlinarith only [hu0, hv0, huv]
          have hnonneg : 0 ≤ 2 - u * u - v * v - t * t - u * v * t := by
            rw [hsos]
            exact add_nonneg (add_nonneg (by linarith only [ht_sq]) (by linarith only [huv_sq]))
              (mul_nonneg (mul_nonneg hu0 hv0) (by linarith only [ht1]))
          have haab : 0 ≤ (a : ℝ) * a * b := mul_nonneg (mul_nonneg haR.le haR.le) hbpos.le
          have hcomb : (a : ℝ) * a * b * (1 - t * t / 2) + (a : ℝ) * a * b * (-u * v * t / 2 - (u * u + v * v) / 2) =
              (a : ℝ) * a * b / 2 * (2 - u * u - v * v - t * t - u * v * t) := by ring
          linarith only [hstep, hcomb, mul_nonneg (div_nonneg haab (by norm_num : (0 : ℝ) ≤ 2)) hnonneg]
        · -- Subcase 2b: u + v > 1, substitute 2*W ≤ a + b - 2*X - 2*Y
          push Not at huv
          set W0 : ℝ := ((a : ℝ) + b - 2 * X - 2 * Y) / 2 with hW0_def
          have hWW0 : W ≤ W0 := by linarith only [hZmink, hW0_def, hW_def]
          have hW0_nn : 0 ≤ W0 := by linarith only [hW_nn, hWW0]
          have hdiff : 2 * a * (W0 * W0 - W * W) + 4 * X * Y * (W0 - W) ≥ 0 := by
            have hd1 : 0 ≤ W0 - W := by linarith only [hWW0]
            have hd2 : 0 ≤ W0 + W := by linarith only [hW_nn, hW0_nn]
            have : W0 * W0 - W * W = (W0 - W) * (W0 + W) := by ring
            rw [this]
            exact add_nonneg (mul_nonneg (by linarith only [haR]) (mul_nonneg hd1 hd2))
              (mul_nonneg (mul_nonneg (by linarith only [hX0]) hY0) hd1)
          have hmono : (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * W0 * W0 - 4 * X * Y * W0 ≤
              (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * W * W - 4 * X * Y * W := by
            linarith only [hdiff]
          have hZeq : (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * Z * Z + 4 * X * Y * Z =
              (a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * W * W - 4 * X * Y * W := by
            rw [hW_def]; ring
          rw [hZeq]
          set r : ℝ := (b - a) / a with hr_def
          set s1 : ℝ := 1 - u
          set s2 : ℝ := 1 - v
          have hr0 : 0 ≤ r := div_nonneg (by linarith only [habR]) haR.le
          have hs1 : 0 ≤ s1 := by linarith only [hu1]
          have hs2 : 0 ≤ s2 := by linarith only [hv1]
          have hs12 : s1 + s2 ≤ 1 := by linarith only [huv]
          have hbeq : (b : ℝ) = a * (1 + r) := by rw [hr_def]; field_simp; ring
          have hval : 2 * ((a : ℝ) * b * b - 2 * b * X * X - 2 * b * Y * Y - 2 * a * W0 * W0 - 4 * X * Y * W0) =
              a ^ 3 * (r * r + ((1 - (s1 + s2) ^ 2) + (s1 + s2) + s1 * s2) * r +
                ((s1 + s2) * (1 - s1 - s2) + s1 * s2 * (2 - s1 - s2))) := by
            rw [hW0_def, hXeq, hYeq, hbeq]; dsimp [s1, s2]; ring
          have hpoly : 0 ≤ r * r + ((1 - (s1 + s2) ^ 2) + (s1 + s2) + s1 * s2) * r +
              ((s1 + s2) * (1 - s1 - s2) + s1 * s2 * (2 - s1 - s2)) := by
            have hs_nn : 0 ≤ s1 + s2 := by linarith only [hs1, hs2]
            have hs_sq : (s1 + s2) ^ 2 ≤ 1 := by nlinarith only [hs_nn, hs12]
            have h1 : 0 ≤ 1 - (s1 + s2) ^ 2 := by linarith only [hs_sq]
            have h2 : 0 ≤ s1 * s2 := mul_nonneg hs1 hs2
            have h3 : 0 ≤ 1 - s1 - s2 := by linarith only [hs12]
            have h4 : 0 ≤ 2 - s1 - s2 := by linarith only [hs12]
            exact add_nonneg (add_nonneg (mul_self_nonneg r)
              (mul_nonneg (by linarith only [h1, hs_nn, h2]) hr0))
              (add_nonneg (mul_nonneg hs_nn h3) (mul_nonneg h2 h4))
          have ha3 : 0 ≤ (a : ℝ) ^ 3 := pow_nonneg haR.le 3
          linarith only [hmono, hval, mul_nonneg ha3 hpoly]
    exact_mod_cast hgoalR
  have hrew : 2 * (a * (b * c - z * z) - x * (x * c - y * z) + y * (x * z - y * b)) - a * b * c =
      c * (a * b - 2 * x * x) + (4 * x * y * z - 2 * a * z * z - 2 * b * y * y) := by ring
  nlinarith

/-- Helper: extend a primitive vector `c ∈ ℤ^k` to `W ∈ SL_k(ℤ)` whose last row is `c`.
We only need `k = 4` (proved by three elementary unimodular row swaps / Euclidean steps!). -/
private def gcdList : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (gcdList xs)

/-- Elementary unimodular step on two integers: given `(a, b)` produce `(p, q, r, s)`
with `p*s - q*r = 1`, `p*a + q*b = gcd(|a|, |b|)`, `r*a + s*b = 0`. -/
private theorem bezout_step (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ p q r s : Int, p * s - q * r = 1 ∧ p * a + q * b = (Nat.gcd a.natAbs b.natAbs : Int) ∧
      r * a + s * b = 0 := by
  set g : Nat := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := by
    rcases h with ha | hb
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hbez := Int.gcd_eq_gcd_ab a b
  have hda : (g : Int) ∣ a := Int.gcd_dvd_left a b
  have hdb : (g : Int) ∣ b := Int.gcd_dvd_right a b
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  have hpq : a' * Int.gcdA a b + b' * Int.gcdB a b = 1 := by
    have hmul : (g : Int) * (a' * Int.gcdA a b + b' * Int.gcdB a b) = (g : Int) * 1 := by
      calc (g : Int) * (a' * Int.gcdA a b + b' * Int.gcdB a b)
          = a * Int.gcdA a b + b * Int.gcdB a b := by rw [ha', hb']; ring
        _ = (g : Int) := hbez.symm
        _ = (g : Int) * 1 := by ring
    exact mul_left_cancel₀ (by exact_mod_cast hg_pos.ne') hmul
  refine ⟨Int.gcdA a b, Int.gcdB a b, -b', a', by linarith, ?_, ?_⟩
  · simpa [g, Int.gcd, mul_comm] using hbez.symm
  · rw [ha', hb']; ring

/-- Extend a primitive vector `c : Fin 4 → Int` (with `gcd = 1`) to a matrix `W ∈ SL_4(ℤ)`
whose row `3` is `c`. -/
theorem extend_primitive_row4 (c : Fin 4 → Int)
    (hprim : ∀ d : Int, (∀ i, d ∣ c i) → d = 1 ∨ d = -1) :
    ∃ W : Matrix (Fin 4) (Fin 4) Int, W.det = 1 ∧ ∀ j, W 3 j = c j := by
  have mk1 : ∀ a b : Int, ∃ M : Matrix (Fin 4) (Fin 4) Int, M.det = 1 ∧
      (∀ v : Fin 4 → Int, v 0 = a → v 1 = b →
        (Matrix.vecMul v M) 0 = 0 ∧ (Matrix.vecMul v M) 1 = (Nat.gcd a.natAbs b.natAbs : Int) ∧
        (Matrix.vecMul v M) 2 = v 2 ∧ (Matrix.vecMul v M) 3 = v 3) := by
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨1, Matrix.det_one, fun v h0 h1 => ?_⟩
      simp [hab.1, hab.2, h0, h1]
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      obtain ⟨p, q, r, s, hdet, hg, hz⟩ := bezout_step a b hne
      let M : Matrix (Fin 4) (Fin 4) Int := !![-r, p, 0, 0; -s, q, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
      refine ⟨M, ?_, fun v h0 h1 => ?_⟩
      · rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
        simp [M, Matrix.det_succ_row _ 2, Fin.sum_univ_three, Matrix.det_fin_two,
          Matrix.submatrix_apply, Fin.succAbove]
        linear_combination hdet
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h0, h1] <;> linarith only [hg, hz]
  have mk2 : ∀ a b : Int, ∃ M : Matrix (Fin 4) (Fin 4) Int, M.det = 1 ∧
      (∀ v : Fin 4 → Int, v 0 = 0 → v 1 = a → v 2 = b →
        (Matrix.vecMul v M) 0 = 0 ∧ (Matrix.vecMul v M) 1 = 0 ∧
        (Matrix.vecMul v M) 2 = (Nat.gcd a.natAbs b.natAbs : Int) ∧
        (Matrix.vecMul v M) 3 = v 3) := by
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨1, Matrix.det_one, fun v h0 h1 h2 => ?_⟩
      simp [hab.1, hab.2, h0, h1, h2]
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      obtain ⟨p, q, r, s, hdet, hg, hz⟩ := bezout_step a b hne
      let M : Matrix (Fin 4) (Fin 4) Int := !![1, 0, 0, 0; 0, -r, p, 0; 0, -s, q, 0; 0, 0, 0, 1]
      refine ⟨M, ?_, fun v h0 h1 h2 => ?_⟩
      · rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
        simp [M, Matrix.det_succ_row _ 2, Fin.sum_univ_three, Matrix.det_fin_two,
          Matrix.submatrix_apply, Fin.succAbove]
        linear_combination hdet
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h0, h1, h2] <;> linarith only [hg, hz]
  have mk3 : ∀ a b : Int, ∃ M : Matrix (Fin 4) (Fin 4) Int, M.det = 1 ∧
      (∀ v : Fin 4 → Int, v 0 = 0 → v 1 = 0 → v 2 = a → v 3 = b →
        (Matrix.vecMul v M) 0 = 0 ∧ (Matrix.vecMul v M) 1 = 0 ∧
        (Matrix.vecMul v M) 2 = 0 ∧ (Matrix.vecMul v M) 3 = (Nat.gcd a.natAbs b.natAbs : Int)) := by
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨1, Matrix.det_one, fun v h0 h1 h2 h3 => ?_⟩
      simp [hab.1, hab.2, h0, h1, h2, h3]
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      obtain ⟨p, q, r, s, hdet, hg, hz⟩ := bezout_step a b hne
      let M : Matrix (Fin 4) (Fin 4) Int := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -r, p; 0, 0, -s, q]
      refine ⟨M, ?_, fun v h0 h1 h2 h3 => ?_⟩
      · rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
        simp [M, Matrix.det_succ_row _ 2, Fin.sum_univ_three, Matrix.det_fin_two,
          Matrix.submatrix_apply, Fin.succAbove]
        linear_combination hdet
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h0, h1, h2, h3] <;> linarith only [hg, hz]
  obtain ⟨M1, hM1d, hM1⟩ := mk1 (c 0) (c 1)
  let v1 := Matrix.vecMul c M1
  obtain ⟨hv10, hv11, hv12, hv13⟩ := hM1 c rfl rfl
  obtain ⟨M2, hM2d, hM2⟩ := mk2 (v1 1) (v1 2)
  let v2 := Matrix.vecMul v1 M2
  obtain ⟨hv20, hv21, hv22, hv23⟩ := hM2 v1 hv10 rfl rfl
  obtain ⟨M3, hM3d, hM3⟩ := mk3 (v2 2) (v2 3)
  let v3 := Matrix.vecMul v2 M3
  obtain ⟨hv30, hv31, hv32, hv33⟩ := hM3 v2 hv20 hv21 rfl rfl
  let U := M1 * M2 * M3
  have hUd : U.det = 1 := by simp [U, Matrix.det_mul, hM1d, hM2d, hM3d]
  have hvec : Matrix.vecMul c U = v3 := by
    simp only [U, v3, v2, v1, ← Matrix.vecMul_vecMul]
  have hUinv : U * U.adjugate = 1 := by simpa [hUd] using Matrix.mul_adjugate U
  have hc_back : Matrix.vecMul v3 U.adjugate = c := by
    rw [← hvec, Matrix.vecMul_vecMul, hUinv, Matrix.vecMul_one]
  have hv30' : v3 0 = 0 := hv30
  have hv31' : v3 1 = 0 := hv31
  have hv32' : v3 2 = 0 := hv32
  have hdvd_c : ∀ i : Fin 4, v3 3 ∣ c i := by
    intro i
    rw [← hc_back]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hv30', hv31', hv32', zero_mul, add_zero, zero_add]
    exact ⟨U.adjugate 3 i, by ring⟩
  have hg_pos : 0 ≤ v3 3 := by dsimp [v3]; rw [hv33]; exact Int.natCast_nonneg _
  have hg1 : v3 3 = 1 := by
    rcases hprim (v3 3) hdvd_c with h1 | hm1
    · exact h1
    · omega
  let W := U.adjugate
  have hWd : W.det = 1 := by
    have hmul : U.det * W.det = 1 := by
      have := congrArg Matrix.det hUinv
      rw [Matrix.det_mul, Matrix.det_one] at this; exact this
    rw [hUd, one_mul] at hmul; exact hmul
  refine ⟨W, hWd, fun j => ?_⟩
  have := congrFun hc_back j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, hv30', hv31', hv32', hg1,
    zero_mul, one_mul, add_zero, zero_add] at this
  exact this

/-- Every positive-definite `1 × 1` integer Gram matrix has a nonzero vector with `qform ≤ det`. -/
theorem hermite1_gram (G : Matrix (Fin 1) (Fin 1) Int) (hG : PosDefInt 1 G) :
    ∃ x : Fin 1 → Int, x ≠ 0 ∧ qform G x ≤ G.det := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h; have := congrFun h 0; norm_num at this
  · simp [qform, Matrix.det_fin_one]

/-- Every positive-definite `2 × 2` integer Gram matrix has a nonzero vector with
`3 * (qform G x)^2 ≤ 4 * G.det`. -/
theorem hermite2_gram (G : Matrix (Fin 2) (Fin 2) Int) (hG : PosDefInt 2 G) :
    ∃ x : Fin 2 → Int, x ≠ 0 ∧ 3 * qform G x ^ 2 ≤ 4 * G.det := by
  classical
  have hex1 : ∃ n : Nat, ∃ x : Fin 2 → Int, x ≠ 0 ∧ qform G x = (n : Int) := by
    refine ⟨(qform G ![1, 0]).toNat, ![1, 0], ?_, ?_⟩
    · intro h; have := congrFun h 0; norm_num at this
    · have hp := hG.pos ![1, 0] (by intro h; have := congrFun h 0; norm_num at this)
      omega
  let aN := Nat.find hex1
  obtain ⟨v1, hv1_ne, hv1_q⟩ := Nat.find_spec hex1
  have hv1_min : ∀ x : Fin 2 → Int, x ≠ 0 → (aN : Int) ≤ qform G x := by
    intro x hx
    have hp := hG.pos x hx
    have hle := Nat.find_min' hex1 ⟨x, hx, (Int.toNat_of_nonneg hp.le).symm⟩
    omega
  have ha_pos : 0 < (aN : Int) := by
    rw [← hv1_q]; exact hG.pos v1 hv1_ne
  -- Pick v2 minimizing qform over vectors not in ℤ v1
  have hlin : ∃ w : Fin 2 → Int, ∀ t : Int, w ≠ t • v1 := by
    by_cases h0 : v1 0 = 0
    · refine ⟨![1, 0], fun t ht => ?_⟩
      have := congrFun ht 0; simp [h0] at this
    · by_cases h1 : v1 1 = 0
      · refine ⟨![0, 1], fun t ht => ?_⟩
        have := congrFun ht 1; simp [h1] at this
      · refine ⟨![1, 0], fun t ht => ?_⟩
        have e0 := congrFun ht 0
        have e1 := congrFun ht 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at e0 e1
        have : t = 0 := by
          rcases mul_eq_zero.mp e1.symm with ht0 | hv10
          · exact ht0
          · exact absurd hv10 h1
        simp [this] at e0
  have hex2 : ∃ n : Nat, ∃ x : Fin 2 → Int, (∀ t : Int, x ≠ t • v1) ∧ qform G x = (n : Int) := by
    obtain ⟨w, hw⟩ := hlin
    have hne : w ≠ 0 := fun h => hw 0 (by simp [h])
    have hp := hG.pos w hne
    exact ⟨(qform G w).toNat, w, hw, by omega⟩
  let bN := Nat.find hex2
  obtain ⟨v2, hv2_ind, hv2_q⟩ := Nat.find_spec hex2
  have hv2_min : ∀ x : Fin 2 → Int, (∀ t : Int, x ≠ t • v1) → (bN : Int) ≤ qform G x := by
    intro x hx
    have hne : x ≠ 0 := fun h => hx 0 (by simp [h])
    have hp := hG.pos x hne
    have hle := Nat.find_min' hex2 ⟨x, hx, (Int.toNat_of_nonneg hp.le).symm⟩
    omega
  have hv2_ne : v2 ≠ 0 := fun h => hv2_ind 0 (by simp [h])
  have hab : (aN : Int) ≤ (bN : Int) := by
    rw [← hv2_q]; exact hv1_min v2 hv2_ne
  -- Show |2 * bform G v1 v2| ≤ aN
  have hred : |2 * bform G v1 v2| ≤ (aN : Int) := by
    have hstep : ∀ s : Int, qform G (fun i => v2 i + s * v1 i) ≥ (bN : Int) := by
      intro s
      apply hv2_min
      intro t ht
      apply hv2_ind (t - s)
      funext i
      have := congrFun ht i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hp1 := hstep 1
    have hm1 := hstep (-1)
    rw [qform_add_smul hG.symm v2 v1 1] at hp1
    rw [qform_add_smul hG.symm v2 v1 (-1)] at hm1
    have hcomm : bform G v2 v1 = bform G v1 v2 := by
      apply bform_symm; ext i j; exact hG.symm j i
    rw [hcomm, hv1_q, hv2_q] at hp1 hm1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Build U = [v1, v2] (columns) and prove U.det ≠ 0, hence U.det^2 ≥ 1
  let U : Matrix (Fin 2) (Fin 2) Int := Matrix.of fun i j => if j = 0 then v1 i else v2 i
  have hUdet_ne : U.det ≠ 0 := by
    intro h0
    simp [U, Matrix.det_fin_two] at h0
    -- v1 0 * v2 1 = v1 1 * v2 0; show U is not full rank so G = U^T G U has nonzero kernel;
    -- wait: we just need `|U.det| ≥ 1`, which holds whenever `v1 0 * v2 1 - v1 1 * v2 0 ≠ 0`!
    by_cases hv0 : v1 0 = 0
    · have hv11 : v1 1 ≠ 0 := fun h => hv1_ne (by funext i; fin_cases i <;> assumption)
      have hv20 : v2 0 = 0 := by
        rw [hv0, zero_mul, zero_sub] at h0
        have hmul0 : v2 0 * v1 1 = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_right hv11
      -- Wait: if v2 = (0, m) and v1 = (0, d), then (m*v1 - d*v2) = 0, so gcd gives smaller vector!
      set d := Nat.gcd (v1 1).natAbs (v2 1).natAbs
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hv11)
      have hdv1 : (d : Int) ∣ v1 1 := Int.gcd_dvd_left _ _
      have hdv2 : (d : Int) ∣ v2 1 := Int.gcd_dvd_right _ _
      obtain ⟨k1, hk1⟩ := hdv1; obtain ⟨k2, hk2⟩ := hdv2
      have hk1_ne : k1 ≠ 0 := by rintro rfl; simp at hk1; exact hv11 hk1
      have hmin : (aN : Int) ≤ qform G (fun i => if i = 0 then 0 else (d : Int)) := by
        apply hv1_min
        intro hz; have := congrFun hz 1; simp at this; omega
      have hq1 : qform G v1 = (k1 ^ 2) * qform G (fun i => if i = 0 then 0 else (d : Int)) := by
        have hv1eq : v1 = k1 • (fun i => if i = 0 then 0 else (d : Int)) := by
          funext i; fin_cases i <;> simp [hv0, hk1]; ring
        rw [hv1eq, qform_eq_bform, bform_smul_left]
        rw [bform_symm (by ext i j; exact hG.symm j i), bform_smul_left]
        rw [← qform_eq_bform]; ring
      have hk1_abs : k1 = 1 ∨ k1 = -1 := by
        by_contra hne
        have : 2 ≤ k1.natAbs := by omega
        have : 4 ≤ k1 ^ 2 := by
          have : (2 : Int) ≤ |k1| := by rw [← Int.natCast_natAbs]; exact_mod_cast this
          nlinarith [sq_abs k1]
        have hposd : 0 < qform G (fun i => if i = 0 then 0 else (d : Int)) := by nlinarith
        nlinarith [hv1_q]
      have hdvd : v1 1 ∣ v2 1 := by
        rcases hk1_abs with rfl | rfl
        · exact ⟨k2, by rw [hk2, hk1]; ring⟩
        · exact ⟨-k2, by rw [hk2, hk1]; ring⟩
      obtain ⟨t, ht⟩ := hdvd
      exact hv2_ind t (by funext i; fin_cases i <;> simp [hv0, hv20, ht]; ring)
    · -- General case: let w = (v1 0) • v2 - (v2 0) • v1; then w 0 = 0 and w 1 = v1 0 * v2 1 - v1 1 * v2 0 = 0,
      -- so v2 = (v2 0 / v1 0) • v1 over ℚ; clear denominators using primitive v1!
      have hw : v1 0 • v2 = v2 0 • v1 := by
        funext i; fin_cases i
        · simp; ring
        · simp; linarith
      set d := Nat.gcd (v1 0).natAbs (v1 1).natAbs
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hv0)
      obtain ⟨k0, hk0⟩ := Int.gcd_dvd_left (v1 0) (v1 1)
      obtain ⟨k1, hk1⟩ := Int.gcd_dvd_right (v1 0) (v1 1)
      let u : Fin 2 → Int := ![k0, k1]
      have hu_ne : u ≠ 0 := by
        intro hz; have := congrFun hz 0; simp [u] at this; subst this; simp at hk0; exact hv0 hk0
      have hv1_eq : v1 = (d : Int) • u := by
        funext i; fin_cases i
        · simp only [u, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]; exact hk0
        · simp only [u, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; exact hk1
      have hd_eq : (d : Int) = 1 := by
        have hq : qform G v1 = (d : Int) ^ 2 * qform G u := by
          rw [hv1_eq, qform_eq_bform, bform_smul_left,
            bform_symm (by ext i j; exact hG.symm j i), bform_smul_left, ← qform_eq_bform]; ring
        have hmu := hv1_min u hu_ne
        have hpu := hG.pos u hu_ne
        have hd_le : (d : Int) ^ 2 ≤ 1 := by nlinarith [hv1_q]
        have hd_nn : 1 ≤ (d : Int) := by exact_mod_cast hd_pos
        nlinarith
      -- Since d = 1, gcd(v1 0, v1 1) = 1, so v1 0 ∣ v2 0!
      have hdv : v1 0 ∣ v2 0 := by
        have : v1 0 ∣ v1 1 * v2 0 := ⟨v2 1, by linarith⟩
        have hcop : IsCoprime (v1 0) (v1 1) := by
          refine ⟨Int.gcdA (v1 0) (v1 1), Int.gcdB (v1 0) (v1 1), ?_⟩
          have := Int.gcd_eq_gcd_ab (v1 0) (v1 1)
          change (d : Int) = _ at this
          rw [hd_eq] at this; linarith
        exact hcop.dvd_of_dvd_mul_left this
      obtain ⟨t, ht⟩ := hdv
      have : v1 0 • v2 = v1 0 • (t • v1) := by
        rw [hw]; funext i; simp [ht]; ring
      exact hv2_ind t (by
        funext i; have := congrFun this i; simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ hv0 this)
  -- Prove `U.det ^ 2 = 1` (if `|U.det| ≥ 2`, prime `p ∣ U.det` gives `w = (k0 v1 + k1 v2)/p ∈ ℤ²` with `|k_i| ≤ p/2`!).
  have hUdet_sq1 : U.det ^ 2 = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ U.det.natAbs := by
      have := Int.natAbs_pos.mpr hUdet_ne
      by_contra hlt; push Not at hlt
      have h1 : U.det.natAbs = 1 := by omega
      have hsq : U.det ^ 2 = (U.det.natAbs : Int) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      rw [hsq, h1] at hne1; norm_num at hne1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : U.det.natAbs ≠ 1)
    have hp_pos : 0 < (p : Int) := by exact_mod_cast hp_prime.pos
    have hp_int_dvd : (p : Int) ∣ U.det := by
      have := Int.natCast_dvd_natCast.mpr hp_dvd
      rwa [Int.natCast_natAbs, dvd_abs] at this
    letI : Fact p.Prime := ⟨hp_prime⟩
    let Up : Matrix (Fin 2) (Fin 2) (ZMod p) := U.map Int.cast
    have hUp_det : Up.det = 0 := by
      have : Up.det = (U.det : ZMod p) := by simp [Up, Matrix.det_fin_two]
      rw [this]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd U.det p).mpr hp_int_dvd
    obtain ⟨kp, hkp_ne, hkp_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hUp_det
    let lift (z : ZMod p) : Int := if 2 * z.val ≤ p then (z.val : Int) else (z.val : Int) - (p : Int)
    let k : Fin 2 → Int := fun i => lift (kp i)
    have hk_bound : ∀ i : Fin 2, 2 * |k i| ≤ (p : Int) := by
      intro i; have hu := ZMod.val_lt (kp i)
      dsimp [k, lift]; split_ifs with h
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hk_ne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra hz; push Not at hz; apply hkp_ne; funext i
      have hki : k i = 0 := by fin_cases i <;> simp [hz]
      have hu := ZMod.val_lt (kp i)
      have hv0 : (kp i).val = 0 := by dsimp [k, lift] at hki; split_ifs at hki <;> omega
      exact (ZMod.val_eq_zero (kp i)).mp hv0
    have hdiv_p : ∀ i : Fin 2, (p : Int) ∣ k 0 * v1 i + k 1 * v2 i := by
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have hi := congrFun hkp_mul i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Up, U] at hi
      have hcast : ∀ j : Fin 2, (k j : ZMod p) = kp j := by
        intro j; dsimp [k, lift]; split_ifs <;> simp [ZMod.natCast_zmod_val]
      push_cast; rw [hcast 0, hcast 1]
      calc kp 0 * (v1 i : ZMod p) + kp 1 * (v2 i : ZMod p)
          = (v1 i : ZMod p) * kp 0 + (v2 i : ZMod p) * kp 1 := by ring
        _ = 0 := hi
    let w : Fin 2 → Int := fun i => (k 0 * v1 i + k 1 * v2 i) / (p : Int)
    have hw_eq : (p : Int) • w = k 0 • v1 + k 1 • v2 := by
      funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, w]
      exact Int.mul_ediv_cancel' (hdiv_p i)
    have hqw_exp : (p : Int) ^ 2 * qform G w =
        k 0 ^ 2 * (aN : Int) + k 1 ^ 2 * (bN : Int) + 2 * k 0 * k 1 * bform G v1 v2 := by
      have h1 : qform G ((p : Int) • w) = (p : Int) ^ 2 * qform G w := by
        rw [qform_eq_bform, bform_smul_left, bform_symm (by ext a b; exact hG.symm b a),
            bform_smul_left, ← qform_eq_bform]; ring
      have h2 := qform_add_smul hG.symm (k 0 • v1) v2 (k 1)
      have hrew : k 0 • v1 + k 1 • v2 = fun i => (k 0 • v1) i + k 1 * v2 i := by funext i; simp
      have hqv1 : qform G (k 0 • v1) = k 0 ^ 2 * qform G v1 := by
        rw [qform_eq_bform, bform_smul_left, bform_symm (by ext a b; exact hG.symm b a),
            bform_smul_left, ← qform_eq_bform]; ring
      rw [← h1, hw_eq, hrew, h2, hqv1, bform_smul_left, hv1_q, hv2_q]; ring
    have hk0_le : 4 * k 0 ^ 2 ≤ (p : Int) ^ 2 := by
      have h0 := hk_bound 0; have hs := sq_abs (k 0); have ha := abs_nonneg (k 0); nlinarith
    have hk1_le : 4 * k 1 ^ 2 ≤ (p : Int) ^ 2 := by
      have h1 := hk_bound 1; have hs := sq_abs (k 1); have ha := abs_nonneg (k 1); nlinarith
    have hcross : 2 * k 0 * k 1 * bform G v1 v2 ≤ |k 0| * |k 1| * (aN : Int) := by
      have h1 : 2 * k 0 * k 1 * bform G v1 v2 = (k 0 * k 1) * (2 * bform G v1 v2) := by ring
      rw [h1]
      calc (k 0 * k 1) * (2 * bform G v1 v2)
          ≤ |k 0 * k 1| * |2 * bform G v1 v2| := by
              rw [← abs_mul]; exact le_abs_self _
        _ ≤ |k 0 * k 1| * (aN : Int) := mul_le_mul_of_nonneg_left hred (abs_nonneg _)
        _ = |k 0| * |k 1| * (aN : Int) := by rw [abs_mul]
    have hprod_le : 4 * (|k 0| * |k 1|) ≤ (p : Int) ^ 2 := by
      have h0 := hk_bound 0; have h1 := hk_bound 1
      nlinarith [abs_nonneg (k 0), abs_nonneg (k 1)]
    by_cases hk1 : k 1 ≠ 0
    · have hw_ind : ∀ t : Int, w ≠ t • v1 := by
        intro t ht
        have heq : ((p : Int) * t) • v1 = k 0 • v1 + k 1 • v2 := by
          rw [← hw_eq, ht, smul_smul]
        have hrel : k 1 • v2 = ((p : Int) * t - k 0) • v1 := by
          funext i; have := congrFun heq i; simp at this ⊢; linarith
        have hdet0 : k 1 * U.det = 0 := by
          have e0 := congrFun hrel 0; have e1 := congrFun hrel 1
          simp at e0 e1
          simp only [U, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide]
          calc k 1 * (v1 0 * v2 1 - v2 0 * v1 1)
              = v1 0 * (k 1 * v2 1) - v1 1 * (k 1 * v2 0) := by ring
            _ = v1 0 * (((p : Int) * t - k 0) * v1 1) - v1 1 * (((p : Int) * t - k 0) * v1 0) := by rw [e0, e1]
            _ = 0 := by ring
        exact hUdet_ne ((mul_eq_zero.mp hdet0).resolve_left hk1)
      have hmin := hv2_min w hw_ind
      have hb_pos : 0 < (bN : Int) := lt_of_lt_of_le ha_pos hab
      have h1 : 4 * (p : Int) ^ 2 * (bN : Int) ≤ 4 * (p : Int) ^ 2 * qform G w :=
        mul_le_mul_of_nonneg_left hmin (by nlinarith [sq_nonneg (p : Int)])
      have h2 : 4 * k 0 ^ 2 * (aN : Int) ≤ (p : Int) ^ 2 * (bN : Int) :=
        mul_le_mul hk0_le hab ha_pos.le (sq_nonneg _)
      have h3 : 4 * k 1 ^ 2 * (bN : Int) ≤ (p : Int) ^ 2 * (bN : Int) :=
        mul_le_mul_of_nonneg_right hk1_le hb_pos.le
      have h4 : 4 * (|k 0| * |k 1|) * (aN : Int) ≤ (p : Int) ^ 2 * (bN : Int) :=
        mul_le_mul hprod_le hab ha_pos.le (sq_nonneg _)
      have hle_b : 4 * (p : Int) ^ 2 * (bN : Int) ≤ 3 * (p : Int) ^ 2 * (bN : Int) := by
        linarith only [h1, hqw_exp, hcross, h2, h3, h4]
      nlinarith only [hle_b, hb_pos, sq_pos_of_pos hp_pos]
    · push Not at hk1
      have hk0 : k 0 ≠ 0 := hk_ne.resolve_right (by simp [hk1])
      have hw_ne : w ≠ 0 := by
        intro hz
        have := hw_eq; simp only [hz, smul_zero, hk1, zero_smul, add_zero] at this
        exact hv1_ne (by funext i; have := congrFun this i; simp at this; exact this.resolve_left hk0)
      have hmin := hv1_min w hw_ne
      have h1 : 4 * (p : Int) ^ 2 * (aN : Int) ≤ 4 * (p : Int) ^ 2 * qform G w :=
        mul_le_mul_of_nonneg_left hmin (by nlinarith [sq_nonneg (p : Int)])
      have h2 : 4 * k 0 ^ 2 * (aN : Int) ≤ (p : Int) ^ 2 * (aN : Int) :=
        mul_le_mul_of_nonneg_right hk0_le ha_pos.le
      simp only [hk1, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at hqw_exp
      nlinarith only [h1, hqw_exp, h2, ha_pos, sq_pos_of_pos hp_pos]
  -- Now compare `det(Uᵀ G U) = U.det^2 * G.det = G.det` with `hermite2_alg`!
  let M := U.transpose * G * U
  have hMdet : M.det = (aN : Int) * (bN : Int) - bform G v1 v2 * bform G v1 v2 := by
    have h00 : M 0 0 = qform G v1 := by
      simp [M, U, qform, bform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h11 : M 1 1 = qform G v2 := by
      simp [M, U, qform, bform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h01 : M 0 1 = bform G v1 v2 := by
      simp [M, U, bform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h10 : M 1 0 = bform G v1 v2 := by
      have hs := hG.symm 0 1
      simp [M, U, bform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hs]; ring
    rw [Matrix.det_fin_two, h00, h11, h01, h10, hv1_q, hv2_q]
  have hMG : M.det = G.det := by
    have hrel := gram_det_mul_eq G U
    change M.det = U.det ^ 2 * G.det at hrel
    rw [hrel, hUdet_sq1, one_mul]
  have halg := hermite2_alg ha_pos hab hred
  refine ⟨v1, hv1_ne, ?_⟩
  rw [hv1_q, ← hMG, hMdet]; simpa only [aN, sq] using halg

set_option maxHeartbeats 400000 in
/-- Correctness of the 3D Hermite inequality `G.det * 2 ≥ (λ₁)²^3` for any positive-definite
3×3 integer Gram matrix `G`, using `span_ℚ`-independent successive minima `(v1, v2, v3)`
and the 4-flip expectation proving `|det(v1, v2, v3)| = 1`. -/
theorem hermite3_gram (G : Matrix (Fin 3) (Fin 3) Int) (hG : PosDefInt 3 G) :
    ∃ x : Fin 3 → Int, x ≠ 0 ∧ qform G x ^ 3 ≤ 2 * G.det := by
  classical
  -- Step 1: v1 minimizes qform over `ℤ³ \ {0}`
  have hex1 : ∃ n : Nat, ∃ x : Fin 3 → Int, x ≠ 0 ∧ qform G x = (n : Int) := by
    have hne : (![1, 0, 0] : Fin 3 → Int) ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    exact ⟨(qform G ![1, 0, 0]).toNat, ![1, 0, 0], hne, by have := hG.pos _ hne; omega⟩
  let aN := Nat.find hex1
  obtain ⟨v1, hv1_ne, hv1_q⟩ := Nat.find_spec hex1
  have hv1_min : ∀ x : Fin 3 → Int, x ≠ 0 → (aN : Int) ≤ qform G x := by
    intro x hx; have hp := hG.pos x hx; have := Nat.find_min' hex1 ⟨x, hx, (Int.toNat_of_nonneg hp.le).symm⟩; omega
  have ha_pos : 0 < (aN : Int) := by rw [← hv1_q]; exact hG.pos v1 hv1_ne

  -- Step 2: v2 minimizes qform over vectors NOT in `span_ℚ(v1)`
  let indep2 (x : Fin 3 → Int) : Prop := ∀ p q : Int, (p ≠ 0 ∨ q ≠ 0) → p • v1 + q • x ≠ 0
  have hex_ind2 : ∃ w : Fin 3 → Int, indep2 w := by
    by_cases h0 : v1 0 ≠ 0
    · refine ⟨![0, 1, 0], fun p q hne h => ?_⟩
      have e0 := congrFun h 0; have e1 := congrFun h 1
      simp at e0 e1
      rcases e0 with hp | hv0
      · rw [hp, zero_mul, zero_add] at e1
        exact hne.elim (fun h' => h' hp) (fun h' => h' e1)
      · exact h0 hv0
    · push Not at h0
      by_cases h1 : v1 1 ≠ 0
      · refine ⟨![1, 0, 0], fun p q hne h => ?_⟩
        have e0 := congrFun h 0; have e1 := congrFun h 1
        simp [h0] at e0 e1
        rcases e1 with hp | hv1
        · exact hne.elim (fun h' => h' hp) (fun h' => h' e0)
        · exact h1 hv1
      · push Not at h1
        have h2 : v1 2 ≠ 0 := fun h2 => hv1_ne (by funext i; fin_cases i <;> assumption)
        refine ⟨![1, 0, 0], fun p q hne h => ?_⟩
        have e0 := congrFun h 0; have e2 := congrFun h 2
        simp [h0, h1] at e0 e2
        rcases e2 with hp | hv2
        · exact hne.elim (fun h' => h' hp) (fun h' => h' e0)
        · exact h2 hv2
  have hex2 : ∃ n : Nat, ∃ x : Fin 3 → Int, indep2 x ∧ qform G x = (n : Int) := by
    obtain ⟨w, hw⟩ := hex_ind2
    have hne : w ≠ 0 := fun h => hw 0 1 (Or.inr one_ne_zero) (by simp [h])
    exact ⟨(qform G w).toNat, w, hw, by have := hG.pos w hne; omega⟩
  let bN := Nat.find hex2
  obtain ⟨v2, hv2_ind, hv2_q⟩ := Nat.find_spec hex2
  have hv2_min : ∀ x : Fin 3 → Int, indep2 x → (bN : Int) ≤ qform G x := by
    intro x hx
    have hne : x ≠ 0 := fun h => hx 0 1 (Or.inr one_ne_zero) (by simp [h])
    have hp := hG.pos x hne; have := Nat.find_min' hex2 ⟨x, hx, (Int.toNat_of_nonneg hp.le).symm⟩; omega
  have hv2_ne : v2 ≠ 0 := fun h => hv2_ind 0 1 (Or.inr one_ne_zero) (by simp [h])
  have hab : (aN : Int) ≤ (bN : Int) := by rw [← hv2_q]; exact hv1_min v2 hv2_ne

  -- Step 3: v3 minimizes qform over vectors NOT in `span_ℚ(v1, v2)`
  let indep3 (x : Fin 3 → Int) : Prop :=
    ∀ p q r : Int, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) → p • v1 + q • v2 + r • x ≠ 0
  have hex_ind3 : ∃ w : Fin 3 → Int, indep3 w := by
    -- Cross product v1 × v2 is nonzero since v1, v2 are linearly independent!
    let cross : Fin 3 → Int :=
      ![v1 1 * v2 2 - v1 2 * v2 1, v1 2 * v2 0 - v1 0 * v2 2, v1 0 * v2 1 - v1 1 * v2 0]
    have hcross_ne : cross ≠ 0 := by
      intro hc
      have c0 := congrFun hc 0; have c1 := congrFun hc 1; have c2 := congrFun hc 2
      simp [cross] at c0 c1 c2
      by_cases h0 : v1 0 ≠ 0
      · exact hv2_ind (-v2 0) (v1 0) (Or.inr h0) (by
          funext i; fin_cases i <;> simp <;> linarith)
      · push Not at h0
        by_cases h1 : v1 1 ≠ 0
        · exact hv2_ind (-v2 1) (v1 1) (Or.inr h1) (by
            funext i; fin_cases i
            · simp [h0] at c2
              have hv20 : v2 0 = 0 := c2.resolve_left h1
              simp [h0, hv20]
            · simp; ring
            · simp; linarith [c0])
        · push Not at h1
          have h2 : v1 2 ≠ 0 := fun h2 => hv1_ne (by funext i; fin_cases i <;> assumption)
          exact hv2_ind (-v2 2) (v1 2) (Or.inr h2) (by
            funext i; fin_cases i
            · simp only [h0, h1, zero_mul, sub_zero] at c1
              have hv20 : v2 0 = 0 := (mul_eq_zero.mp c1).resolve_left h2
              simp [h0, hv20]
            · simp only [h0, h1, zero_mul, zero_sub, neg_eq_zero] at c0
              have hv21 : v2 1 = 0 := (mul_eq_zero.mp c0).resolve_left h2
              simp [h1, hv21]
            · simp; ring)
    refine ⟨cross, fun p q r hne h => ?_⟩
    -- Take dot product with `cross`: `cross · v1 = cross · v2 = 0`, so `r * (cross · cross) = 0`!
    have hdot : (p • v1 + q • v2 + r • cross) 0 * cross 0 +
                (p • v1 + q • v2 + r • cross) 1 * cross 1 +
                (p • v1 + q • v2 + r • cross) 2 * cross 2 = 0 := by
      rw [h]; simp
    have hsum : r * (cross 0 ^ 2 + cross 1 ^ 2 + cross 2 ^ 2) = 0 := by
      have : (p • v1 + q • v2 + r • cross) 0 * cross 0 +
             (p • v1 + q • v2 + r • cross) 1 * cross 1 +
             (p • v1 + q • v2 + r • cross) 2 * cross 2 =
             r * (cross 0 ^ 2 + cross 1 ^ 2 + cross 2 ^ 2) := by
        simp [cross]; ring
      linarith [hdot, this]
    have hpos_c : 0 < cross 0 ^ 2 + cross 1 ^ 2 + cross 2 ^ 2 := by
      have : cross 0 ≠ 0 ∨ cross 1 ≠ 0 ∨ cross 2 ≠ 0 := by
        by_contra hz; push Not at hz; exact hcross_ne (by funext i; fin_cases i <;> simp [hz])
      rcases this with h0 | h1 | h2 <;> nlinarith [sq_pos_of_ne_zero (by assumption)]
    have hr0 : r = 0 := (mul_eq_zero.mp hsum).resolve_right (by omega)
    rw [hr0, zero_smul, add_zero] at h
    exact hv2_ind p q (by tauto) h
  have hex3 : ∃ n : Nat, ∃ x : Fin 3 → Int, indep3 x ∧ qform G x = (n : Int) := by
    obtain ⟨w, hw⟩ := hex_ind3
    have hne : w ≠ 0 := fun h => hw 0 0 1 (Or.inr (Or.inr one_ne_zero)) (by simp [h])
    exact ⟨(qform G w).toNat, w, hw, by have := hG.pos w hne; omega⟩
  let cN := Nat.find hex3
  obtain ⟨v3, hv3_ind, hv3_q⟩ := Nat.find_spec hex3
  have hv3_min : ∀ x : Fin 3 → Int, indep3 x → (cN : Int) ≤ qform G x := by
    intro x hx
    have hne : x ≠ 0 := fun h => hx 0 0 1 (Or.inr (Or.inr one_ne_zero)) (by simp [h])
    have hp := hG.pos x hne; have := Nat.find_min' hex3 ⟨x, hx, (Int.toNat_of_nonneg hp.le).symm⟩; omega
  have hv3_ind2 : indep2 v3 := fun p r hne h => hv3_ind p 0 r (by tauto) (by simpa using h)
  have hbc : (bN : Int) ≤ (cN : Int) := by rw [← hv3_q]; exact hv2_min v3 hv3_ind2

  -- Step 4: Build U = [v1, v2, v3]; show U.det ≠ 0 AND |U.det| = 1 via 4-flip expectation!
  let U : Matrix (Fin 3) (Fin 3) Int := Matrix.of fun i j =>
    if j = 0 then v1 i else if j = 1 then v2 i else v3 i
  have hUdet_ne : U.det ≠ 0 := by
    intro h0
    let UQ : Matrix (Fin 3) (Fin 3) ℚ := U.map Int.cast
    have hUQ : UQ.det = 0 := by
      have : UQ.det = (U.det : ℚ) := by simp [UQ, Matrix.det_fin_three]
      rw [this, h0]; norm_num
    obtain ⟨cQ, hcQ_ne, hcQ_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hUQ
    let den : Nat := (cQ 0).den * (cQ 1).den * (cQ 2).den
    have hden_pos : 0 < den := by positivity
    let c : Fin 3 → Int := fun j => (cQ j * (den : ℚ)).num
    have hQ_eq : ∀ j : Fin 3, (c j : ℚ) = cQ j * (den : ℚ) := by
      intro j
      have hdvd : (cQ j).den ∣ den := by
        fin_cases j <;> dsimp [den]
        · exact ⟨(cQ 1).den * (cQ 2).den, by ring⟩
        · exact ⟨(cQ 0).den * (cQ 2).den, by ring⟩
        · exact ⟨(cQ 0).den * (cQ 1).den, by ring⟩
      obtain ⟨m, hm⟩ := hdvd
      have heq : cQ j * (den : ℚ) = ((cQ j).num * (m : Int) : ℚ) := by
        rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
      have hnum : c j = (cQ j).num * (m : Int) := by
        dsimp [c]; rw [heq]; exact_mod_cast Rat.num_intCast ((cQ j).num * (m : Int))
      rw [hnum, heq]; push_cast; rfl
    have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra hz; push Not at hz; apply hcQ_ne; funext j
      have := hQ_eq j
      have hj : c j = 0 := by fin_cases j <;> simp [hz]
      rw [hj] at this; simp at this
      exact this.resolve_right (by exact_mod_cast hden_pos.ne')
    refine hv3_ind (c 0) (c 1) (c 2) hc_ne ?_
    funext i
    have hiQ := congrFun hcQ_mul i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, UQ, U] at hiQ
    have : ((c 0 * v1 i + c 1 * v2 i + c 2 * v3 i : Int) : ℚ) = 0 := by
      push_cast; rw [hQ_eq 0, hQ_eq 1, hQ_eq 2]
      calc cQ 0 * ↑den * ↑(v1 i) + cQ 1 * ↑den * ↑(v2 i) + cQ 2 * ↑den * ↑(v3 i)
          = (den : ℚ) * (↑(v1 i) * cQ 0 + ↑(v2 i) * cQ 1 + ↑(v3 i) * cQ 2) := by ring
        _ = 0 := by rw [hiQ, mul_zero]
    simpa using (show (c 0 * v1 i + c 1 * v2 i + c 2 * v3 i : Int) = 0 by exact_mod_cast this)

  -- Prove `|U.det| = 1`!
  -- If `|U.det| > 1`, then `U` is not surjective on `ℤ³` (in fact `U.det ℤ³ ⊂≠ ...`).
  -- Specifically, since `U.det ≠ 0` and `|U.det| > 1`, some prime `p ∣ U.det`, so `U mod p` has
  -- a nonzero kernel `k ∈ (ℤ/pℤ)³`, giving `w = (k0 v1 + k1 v2 + k2 v3) / p ∈ ℤ³ \ (ℤ v1 + ℤ v2 + ℤ v3)`!
  -- Shift `k_i` modulo `p` so `|k_i| ≤ p/2` (`θ_i = k_i / p ∈ [-1/2, 1/2]`), not all zero!
  have hUdet_abs1 : U.det ^ 2 = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ U.det.natAbs := by
      have := Int.natAbs_pos.mpr hUdet_ne
      by_contra hlt; push Not at hlt
      have : U.det.natAbs = 1 := by omega
      have : U.det ^ 2 = (U.det.natAbs : Int) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      rw [this, ‹U.det.natAbs = 1›] at hne1; norm_num at hne1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : U.det.natAbs ≠ 1)
    have hp_int_dvd : (p : Int) ∣ U.det := by
      have := Int.natCast_dvd_natCast.mpr hp_dvd
      rwa [Int.natCast_natAbs, dvd_abs] at this
    -- Over ZMod p, det(U) = 0, so there exists nonzero k : Fin 3 → ZMod p with U k = 0.
    letI : Fact p.Prime := ⟨hp_prime⟩
    let Up : Matrix (Fin 3) (Fin 3) (ZMod p) := U.map (Int.cast)
    have hUp_det : Up.det = 0 := by
      have : Up.det = (U.det : ZMod p) := by simp [Up, Matrix.det_fin_three]
      rw [this]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd U.det p).mpr hp_int_dvd
    obtain ⟨kp, hkp_ne, hkp_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hUp_det
    -- Lift kp to centered integer reps `k : Fin 3 → Int` with `2 * |k i| ≤ p`!
    let lift (z : ZMod p) : Int :=
      let u := z.val
      if 2 * u ≤ p then (u : Int) else (u : Int) - (p : Int)
    let k : Fin 3 → Int := fun i => lift (kp i)
    have hk_bound : ∀ i : Fin 3, 2 * |k i| ≤ (p : Int) := by
      intro i
      have hu : (kp i).val < p := ZMod.val_lt _
      dsimp [k, lift]; split_ifs with h
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hk_ne : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra hz; push Not at hz; apply hkp_ne; funext i
      have hki : k i = 0 := by fin_cases i <;> simp [hz]
      have hu : (kp i).val < p := ZMod.val_lt _
      have hv0 : (kp i).val = 0 := by
        dsimp [k, lift] at hki; split_ifs at hki <;> omega
      exact (ZMod.val_eq_zero (kp i)).mp hv0
    have hdiv_p : ∀ i : Fin 3, (p : Int) ∣ k 0 * v1 i + k 1 * v2 i + k 2 * v3 i := by
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have hi := congrFun hkp_mul i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Up, U] at hi
      have hcast : ∀ j : Fin 3, (k j : ZMod p) = kp j := by
        intro j; dsimp [k, lift]; split_ifs <;> simp [ZMod.natCast_zmod_val]
      push_cast; rw [hcast 0, hcast 1, hcast 2]
      calc kp 0 * ↑(v1 i) + kp 1 * ↑(v2 i) + kp 2 * ↑(v3 i)
          = ↑(v1 i) * kp 0 + ↑(v2 i) * kp 1 + ↑(v3 i) * kp 2 := by ring
        _ = 0 := hi
    -- Define `w : Fin 3 → Int := (k 0 v1 + k 1 v2 + k 2 v3) / p`!
    let w : Fin 3 → Int := fun i => (k 0 * v1 i + k 1 * v2 i + k 2 * v3 i) / (p : Int)
    have hw_eq : (p : Int) • w = k 0 • v1 + k 1 • v2 + k 2 • v3 := by
      funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, w]
      exact Int.mul_ediv_cancel' (hdiv_p i)
    -- Helper: for any `(α0, α1, α2)`, `p • (w - α0 v1 - α1 v2 - α2 v3) = ∑ (k_j - p α_j) v_j`.
    -- Let `t_j = |k_j| / p ∈ [0, 1/2]` and flip signs of v1, v2, v3 to match `k_j`!
    have hp_pos : (0 : Int) < p := by exact_mod_cast hp_prime.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
    let evalQ (t0 t1 t2 : ℝ) : ℝ :=
      t0 ^ 2 * qform G v1 + t1 ^ 2 * qform G v2 + t2 ^ 2 * qform G v3 +
      2 * t0 * t1 * bform G v1 v2 + 2 * t0 * t2 * bform G v1 v3 + 2 * t1 * t2 * bform G v2 v3
    have evalQ_eq : ∀ (m0 m1 m2 : Int),
        (p : ℝ) ^ 2 * evalQ ((m0 : ℝ) / p) ((m1 : ℝ) / p) ((m2 : ℝ) / p) =
          (qform G (m0 • v1 + m1 • v2 + m2 • v3) : ℝ) := by
      intro m0 m1 m2
      have hint : qform G (m0 • v1 + m1 • v2 + m2 • v3) =
          m0 ^ 2 * qform G v1 + m1 ^ 2 * qform G v2 + m2 ^ 2 * qform G v3 +
          2 * m0 * m1 * bform G v1 v2 + 2 * m0 * m2 * bform G v1 v3 + 2 * m1 * m2 * bform G v2 v3 := by
        have hs1 := qform_add_smul hG.symm (m0 • v1 + m1 • v2) v3 m2
        have hs2 := qform_add_smul hG.symm (m0 • v1) v2 m1
        have hbf : bform G (m0 • v1 + m1 • v2) v3 = m0 * bform G v1 v3 + m1 * bform G v2 v3 := by
          rw [bform_add_left, bform_smul_left, bform_smul_left]
        have hqv1 : qform G (m0 • v1) = m0 ^ 2 * qform G v1 := by
          rw [qform_eq_bform, bform_smul_left, bform_symm (by ext i j; exact hG.symm j i),
              bform_smul_left, ← qform_eq_bform]; ring
        have hbv12 : bform G (m0 • v1) v2 = m0 * bform G v1 v2 := bform_smul_left G m0 v1 v2
        have hrew : m0 • v1 + m1 • v2 + m2 • v3 = (fun i => (m0 • v1 + m1 • v2) i + m2 * v3 i) := by
          funext i; simp
        have hrew2 : m0 • v1 + m1 • v2 = (fun i => (m0 • v1) i + m1 * v2 i) := by
          funext i; simp
        have hstep1 : qform G (m0 • v1 + m1 • v2 + m2 • v3) =
            qform G (m0 • v1 + m1 • v2) + 2 * m2 * bform G (m0 • v1 + m1 • v2) v3 + m2 ^ 2 * qform G v3 := by
          rw [hrew]; exact hs1
        have hstep2 : qform G (m0 • v1 + m1 • v2) =
            qform G (m0 • v1) + 2 * m1 * bform G (m0 • v1) v2 + m1 ^ 2 * qform G v2 := by
          rw [hrew2]; exact hs2
        rw [hstep1, hstep2, hbf, hqv1, hbv12]; ring
      rw [hint]; dsimp [evalQ]; push_cast; field_simp
    have hq_shift : ∀ (a0 a1 : Int),
        (qform G (w - a0 • v1 - a1 • v2) : ℝ) =
          evalQ (((k 0 - a0 * p : Int) : ℝ) / p) (((k 1 - a1 * p : Int) : ℝ) / p) ((k 2 : ℝ) / p) := by
      intro a0 a1
      have hsc : (p : Int) • (w - a0 • v1 - a1 • v2) = (k 0 - a0 * p) • v1 + (k 1 - a1 * p) • v2 + k 2 • v3 := by
        funext i
        have hi := congrFun hw_eq i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
        linarith
      have hq : qform G ((p : Int) • (w - a0 • v1 - a1 • v2)) =
          (p : Int) ^ 2 * qform G (w - a0 • v1 - a1 • v2) := by
        rw [qform_eq_bform, bform_smul_left, bform_symm (by ext i j; exact hG.symm j i),
            bform_smul_left, ← qform_eq_bform]; ring
      have he := evalQ_eq (k 0 - a0 * p) (k 1 - a1 * p) (k 2)
      rw [← hsc, hq] at he; push_cast at he ⊢
      exact mul_left_cancel₀ (pow_ne_zero 2 hpR.ne') he.symm
    -- Exact 4-flip expectation identity on `evalQ`!
    have h_avg : ∀ (t0 t1 t2 : ℝ) (s0 s1 : ℝ),
        (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
        let u0 := s0 * t0; let u1 := s1 * t1
        (1 - u0) * (1 - u1) * evalQ t0 t1 t2 +
        u0 * (1 - u1) * evalQ (t0 - s0) t1 t2 +
        (1 - u0) * u1 * evalQ t0 (t1 - s1) t2 +
        u0 * u1 * evalQ (t0 - s0) (t1 - s1) t2 =
        u0 * (1 - u0) * qform G v1 + u1 * (1 - u1) * qform G v2 + t2 ^ 2 * qform G v3 := by
      intro t0 t1 t2 s0 s1 hs0 hs1 u0 u1
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> dsimp [evalQ, u0, u1] <;> ring
    -- Helper to pick sign `s ∈ {1, -1}` and integer shift `a ∈ {0, 1, -1}` so `s * t ≥ 0` and `(t - a*s) = t - s`
    let s0 : Int := if 0 ≤ k 0 then 1 else -1
    let s1 : Int := if 0 ≤ k 1 then 1 else -1
    let t0 : ℝ := (k 0 : ℝ) / p
    let t1 : ℝ := (k 1 : ℝ) / p
    let t2 : ℝ := (k 2 : ℝ) / p
    have ht0_abs : |t0| ≤ 1 / 2 := by
      have := hk_bound 0; rw [abs_div, abs_of_pos hpR]
      rw [div_le_div_iff₀ hpR (by norm_num : (0:ℝ) < 2)]
      have : 2 * |(k 0 : ℝ)| ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have ht1_abs : |t1| ≤ 1 / 2 := by
      have := hk_bound 1; rw [abs_div, abs_of_pos hpR]
      rw [div_le_div_iff₀ hpR (by norm_num : (0:ℝ) < 2)]
      have : 2 * |(k 1 : ℝ)| ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have ht2_abs : |t2| ≤ 1 / 2 := by
      have := hk_bound 2; rw [abs_div, abs_of_pos hpR]
      rw [div_le_div_iff₀ hpR (by norm_num : (0:ℝ) < 2)]
      have : 2 * |(k 2 : ℝ)| ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hshift_eq : ∀ (a0 a1 : Int),
        (((k 0 - a0 * p : Int) : ℝ) / p) = t0 - a0 ∧
        (((k 1 - a1 * p : Int) : ℝ) / p) = t1 - a1 := by
      intro a0 a1; constructor <;> (dsimp [t0, t1]; push_cast; field_simp)
    have havg_use := h_avg t0 t1 t2 (s0 : ℝ) (s1 : ℝ)
      (by dsimp [s0]; split_ifs <;> norm_num) (by dsimp [s1]; split_ifs <;> norm_num)
    set u0 : ℝ := (s0 : ℝ) * t0
    set u1 : ℝ := (s1 : ℝ) * t1
    have hu0 : 0 ≤ u0 ∧ u0 ≤ 1 / 2 := by
      have hk := abs_le.mp ht0_abs
      dsimp [u0, s0]; split_ifs with h
      · have ht : 0 ≤ t0 := div_nonneg (by exact_mod_cast h) hpR.le; exact ⟨by simp [ht], by linarith⟩
      · have ht : t0 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (by omega : k 0 < 0)) hpR
        exact ⟨by simp; linarith, by simp; linarith⟩
    have hu1 : 0 ≤ u1 ∧ u1 ≤ 1 / 2 := by
      have hk := abs_le.mp ht1_abs
      dsimp [u1, s1]; split_ifs with h
      · have ht : 0 ≤ t1 := div_nonneg (by exact_mod_cast h) hpR.le; exact ⟨by simp [ht], by linarith⟩
      · have ht : t1 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (by omega : k 1 < 0)) hpR
        exact ⟨by simp; linarith, by simp; linarith⟩
    have hq_all : ∀ a0 a1 : Int, (qform G (w - a0 • v1 - a1 • v2) : ℝ) = evalQ (t0 - a0) (t1 - a1) t2 := by
      intro a0 a1
      rw [hq_shift a0 a1, (hshift_eq a0 a1).1, (hshift_eq a0 a1).2]
    have hRHS_eq : u0 * (1 - u0) * (qform G v1 : ℝ) + u1 * (1 - u1) * (qform G v2 : ℝ) + t2 ^ 2 * (qform G v3 : ℝ) =
        (1 - u0) * (1 - u1) * (qform G (w - (0 : Int) • v1 - (0 : Int) • v2) : ℝ) +
        u0 * (1 - u1) * (qform G (w - s0 • v1 - (0 : Int) • v2) : ℝ) +
        (1 - u0) * u1 * (qform G (w - (0 : Int) • v1 - s1 • v2) : ℝ) +
        u0 * u1 * (qform G (w - s0 • v1 - s1 • v2) : ℝ) := by
      simp only [hq_all, Int.cast_zero, sub_zero]; linarith [havg_use]
    have hw_ind3 : k 2 ≠ 0 → ∀ a0 a1 : Int, indep3 (w - a0 • v1 - a1 • v2) := by
      intro hk2 a0 a1 P Q R hne heq
      have hsc := congrArg (fun v => (p : Int) • v) heq
      simp only [smul_zero] at hsc
      have hrew : (p : Int) • (P • v1 + Q • v2 + R • (w - a0 • v1 - a1 • v2)) =
          (p * P + R * (k 0 - a0 * p)) • v1 + (p * Q + R * (k 1 - a1 * p)) • v2 + (R * k 2) • v3 := by
        funext i
        have hi := congrFun hw_eq i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
        calc (p : Int) * (P * v1 i + Q * v2 i + R * (w i - a0 * v1 i - a1 * v2 i))
            = p * P * v1 i + p * Q * v2 i + R * (p * w i) - R * a0 * p * v1 i - R * a1 * p * v2 i := by ring
          _ = _ := by rw [hi]; ring
      rw [hrew] at hsc
      by_cases hR : R = 0
      · subst hR
        simp only [zero_mul, add_zero, zero_smul] at hsc
        have hPQ : p * P ≠ 0 ∨ p * Q ≠ 0 := by
          rcases hne with hP | hQ | hR'
          · exact Or.inl (mul_ne_zero hp_pos.ne' hP)
          · exact Or.inr (mul_ne_zero hp_pos.ne' hQ)
          · exact absurd rfl hR'
        exact hv2_ind (p * P) (p * Q) hPQ hsc
      · exact hv3_ind _ _ (R * k 2) (Or.inr (Or.inr (mul_ne_zero hR hk2))) hsc
    by_cases hk2 : k 2 ≠ 0
    · have hlow : ∀ a0 a1 : Int, (cN : ℝ) ≤ (qform G (w - a0 • v1 - a1 • v2) : ℝ) := by
        intro a0 a1; exact_mod_cast hv3_min _ (hw_ind3 hk2 a0 a1)
      have hge : (cN : ℝ) ≤ u0 * (1 - u0) * (aN : ℝ) + u1 * (1 - u1) * (bN : ℝ) + t2 ^ 2 * (cN : ℝ) := by
        have h1 := hlow 0 0; have h2 := hlow s0 0; have h3 := hlow 0 s1; have h4 := hlow s0 s1
        have hq1' : qform G v1 = (aN : Int) := hv1_q
        have hq2' : qform G v2 = (bN : Int) := hv2_q
        have hq3' : qform G v3 = (cN : Int) := hv3_q
        rw [hq1', hq2', hq3'] at hRHS_eq
        have hw1 : 0 ≤ (1 - u0) * (1 - u1) := mul_nonneg (by linarith only [hu0.2]) (by linarith only [hu1.2])
        have hw2 : 0 ≤ u0 * (1 - u1) := mul_nonneg hu0.1 (by linarith only [hu1.2])
        have hw3 : 0 ≤ (1 - u0) * u1 := mul_nonneg (by linarith only [hu0.2]) hu1.1
        have hw4 : 0 ≤ u0 * u1 := mul_nonneg hu0.1 hu1.1
        have hs1 := mul_le_mul_of_nonneg_left h1 hw1
        have hs2 := mul_le_mul_of_nonneg_left h2 hw2
        have hs3 := mul_le_mul_of_nonneg_left h3 hw3
        have hs4 := mul_le_mul_of_nonneg_left h4 hw4
        have hsum_w : (cN : ℝ) =
            (1 - u0) * (1 - u1) * (cN : ℝ) +
            u0 * (1 - u1) * (cN : ℝ) +
            (1 - u0) * u1 * (cN : ℝ) +
            u0 * u1 * (cN : ℝ) := by ring
        calc (cN : ℝ)
            = _ := hsum_w
          _ ≤ (1 - u0) * (1 - u1) * (qform G (w - (0 : Int) • v1 - (0 : Int) • v2) : ℝ) +
              u0 * (1 - u1) * (qform G (w - s0 • v1 - (0 : Int) • v2) : ℝ) +
              (1 - u0) * u1 * (qform G (w - (0 : Int) • v1 - s1 • v2) : ℝ) +
              u0 * u1 * (qform G (w - s0 • v1 - s1 • v2) : ℝ) := by linarith only [hs1, hs2, hs3, hs4]
          _ = _ := by simpa only [Int.cast_natCast] using hRHS_eq.symm
      have hcR : (0 : ℝ) < cN := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le ha_pos hab) hbc)
      have h1a : u0 * (1 - u0) ≤ 1 / 4 := by nlinarith only [hu0.1, hu0.2]
      have h1b : u1 * (1 - u1) ≤ 1 / 4 := by nlinarith only [hu1.1, hu1.2]
      have h1c : t2 ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp ht2_abs; nlinarith only [this.1, this.2]
      have habR : (aN : ℝ) ≤ cN := by exact_mod_cast hab.trans hbc
      have hbcR : (bN : ℝ) ≤ cN := by exact_mod_cast hbc
      have ha_nn : (0 : ℝ) ≤ aN := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ bN := Nat.cast_nonneg _
      have hp1 : u0 * (1 - u0) * (aN : ℝ) ≤ (1 / 4) * (cN : ℝ) :=
        mul_le_mul h1a habR ha_nn (by norm_num)
      have hp2 : u1 * (1 - u1) * (bN : ℝ) ≤ (1 / 4) * (cN : ℝ) :=
        mul_le_mul h1b hbcR hb_nn (by norm_num)
      have hp3 : t2 ^ 2 * (cN : ℝ) ≤ (1 / 4) * (cN : ℝ) :=
        mul_le_mul_of_nonneg_right h1c hcR.le
      linarith only [hge, hp1, hp2, hp3, hcR]
    · push Not at hk2
      by_cases hk1 : k 1 ≠ 0
      · -- 2-flip expectation on (v1, v2) with k2 = 0
        have havg2 : (1 - u0) * evalQ t0 t1 0 + u0 * evalQ (t0 - s0) t1 0 =
            u0 * (1 - u0) * (qform G v1 : ℝ) + t1 ^ 2 * (qform G v2 : ℝ) := by
          have hs0v : (s0 : ℝ) = 1 ∨ (s0 : ℝ) = -1 := by dsimp [s0]; split_ifs <;> norm_num
          rcases hs0v with hs | hs <;> (dsimp [evalQ, u0]; rw [hs]; ring)
        have hw_ind2 : ∀ a0 : Int, indep2 (w - a0 • v1) := by
          intro a0 P Q hne heq
          have hsc := congrArg (fun v => (p : Int) • v) heq
          simp only [smul_zero] at hsc
          have hrew : (p : Int) • (P • v1 + Q • (w - a0 • v1)) =
              (p * P + Q * (k 0 - a0 * p)) • v1 + (Q * k 1) • v2 := by
            funext i
            have hi := congrFun hw_eq i
            simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hk2, zero_mul, add_zero] at hi ⊢
            calc (p : Int) * (P * v1 i + Q * (w i - a0 * v1 i))
                = p * P * v1 i + Q * (p * w i) - Q * a0 * p * v1 i := by ring
              _ = _ := by rw [hi]; ring
          rw [hrew] at hsc
          by_cases hQ : Q = 0
          · subst hQ; simp only [zero_mul, add_zero, zero_smul] at hsc
            have hP : P ≠ 0 := hne.resolve_right (by simp)
            exact hv1_ne (by
              funext i; have := congrFun hsc i; simp at this
              rcases this with (hp | hP') | hv
              · exact absurd hp (by exact_mod_cast hp_pos.ne')
              · exact absurd hP' hP
              · exact hv)
          · exact hv2_ind _ (Q * k 1) (Or.inr (mul_ne_zero hQ hk1)) hsc
        have hlow0 : (bN : ℝ) ≤ evalQ t0 t1 0 := by
          have hm := hv2_min _ (hw_ind2 0)
          simp only [zero_smul, sub_zero] at hm
          have hq := hq_all 0 0
          simp only [zero_smul, sub_zero, Int.cast_zero] at hq
          have ht2z : t2 = 0 := by dsimp [t2]; rw [hk2]; simp
          rw [ht2z] at hq
          rw [← hq]; exact_mod_cast hm
        have hlows : (bN : ℝ) ≤ evalQ (t0 - s0) t1 0 := by
          have hm := hv2_min _ (hw_ind2 s0)
          have hq := hq_all s0 0
          simp only [zero_smul, sub_zero, Int.cast_zero] at hq
          have ht2z : t2 = 0 := by dsimp [t2]; rw [hk2]; simp
          rw [ht2z] at hq
          rw [← hq]; exact_mod_cast hm
        have hbR : (0 : ℝ) < bN := by exact_mod_cast (lt_of_lt_of_le ha_pos hab)
        have habR : (aN : ℝ) ≤ bN := by exact_mod_cast hab
        have h1a : u0 * (1 - u0) ≤ 1 / 4 := by nlinarith only [hu0.1, hu0.2]
        have h1b : t1 ^ 2 ≤ 1 / 4 := by have := abs_le.mp ht1_abs; nlinarith only [this.1, this.2]
        have hq1' : (qform G v1 : ℝ) = (aN : ℝ) := by exact_mod_cast hv1_q
        have hq2' : (qform G v2 : ℝ) = (bN : ℝ) := by exact_mod_cast hv2_q
        rw [hq1', hq2'] at havg2
        have hge2 : (bN : ℝ) ≤ (1 - u0) * evalQ t0 t1 0 + u0 * evalQ (t0 - s0) t1 0 := by
          have hw0 : 0 ≤ 1 - u0 := by linarith only [hu0.2]
          have hm1 := mul_le_mul_of_nonneg_left hlow0 hw0
          have hm2 := mul_le_mul_of_nonneg_left hlows hu0.1
          linarith only [hm1, hm2, show (1 - u0) * (bN : ℝ) + u0 * (bN : ℝ) = bN by ring]
        have hp1 := mul_le_mul h1a habR (Nat.cast_nonneg aN) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hp2 := mul_le_mul_of_nonneg_right h1b hbR.le
        linarith only [hge2, havg2, hp1, hp2, hbR]
      · push Not at hk1
        have hk0 : k 0 ≠ 0 := by rcases hk_ne with h0 | h1 | h2 <;> [exact h0; exact absurd hk1 h1; exact absurd hk2 h2]
        have hw_ne : w ≠ 0 := by
          intro hz
          have := hw_eq; simp only [hz, smul_zero, hk1, hk2, zero_smul, add_zero] at this
          exact hv1_ne (by funext i; have := congrFun this i; simp at this; exact this.resolve_left hk0)
        have hlow : (aN : ℝ) ≤ (qform G w : ℝ) := by exact_mod_cast hv1_min w hw_ne
        have hqw : (qform G w : ℝ) = t0 ^ 2 * (aN : ℝ) := by
          have h := hq_all 0 0
          have ht1z : t1 = 0 := by dsimp [t1]; rw [hk1]; simp
          have ht2z : t2 = 0 := by dsimp [t2]; rw [hk2]; simp
          simp only [zero_smul, sub_zero, Int.cast_zero, ht1z, ht2z, evalQ] at h
          have hq1' : (qform G v1 : ℝ) = (aN : ℝ) := by exact_mod_cast hv1_q
          rw [h, hq1']; ring
        have haR : (0 : ℝ) < aN := by exact_mod_cast ha_pos
        have h1a : t0 ^ 2 ≤ 1 / 4 := by have := abs_le.mp ht0_abs; nlinarith only [this.1, this.2]
        have hp1 := mul_le_mul_of_nonneg_right h1a haR.le
        linarith only [hlow, hqw, hp1, haR]

  -- Step 5: Compute Gram matrix `M = Uᵀ G U`, apply `hermite3_alg`, conclude `aN^3 ≤ 2 * G.det`!
  let M : Matrix (Fin 3) (Fin 3) Int := U.transpose * G * U
  have hM_val : ∀ i j : Fin 3, M i j = bform G (fun r => U r i) (fun r => U r j) := by
    intro i j
    simp [M, bform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  set x := M 0 1
  set y := M 0 2
  set z := M 1 2
  have hM00 : M 0 0 = (aN : Int) := by
    have : (fun r => U r 0) = v1 := by funext r; simp [U]
    rw [hM_val 0 0, this, ← qform_eq_bform, hv1_q]
  have hM11 : M 1 1 = (bN : Int) := by
    have : (fun r => U r 1) = v2 := by funext r; simp [U]
    rw [hM_val 1 1, this, ← qform_eq_bform, hv2_q]
  have hM22 : M 2 2 = (cN : Int) := by
    have : (fun r => U r 2) = v3 := by funext r; simp [U]
    rw [hM_val 2 2, this, ← qform_eq_bform, hv3_q]
  have hMsym : ∀ i j, M i j = M j i := by
    intro i j; rw [hM_val, hM_val, bform_symm (by ext a b; exact hG.symm b a)]
  have h_pair : ∀ (u w : Fin 3 → Int) (bound : Int),
      (∀ s : Int, bound ≤ qform G (fun i => w i + s * u i)) →
      qform G w = bound → |2 * bform G u w| ≤ qform G u := by
    intro u w bound hst hqw
    have hp := hst 1; have hm := hst (-1)
    rw [qform_add_smul hG.symm w u 1] at hp
    rw [qform_add_smul hG.symm w u (-1)] at hm
    have hc : bform G w u = bform G u w := bform_symm (by ext a b; exact hG.symm b a) w u
    rw [hc, hqw] at hp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_bd : |2 * x| ≤ (aN : Int) := by
    have hv := h_pair v1 v2 (bN : Int) (fun s => hv2_min _ (fun p q hne heq => by
      have : (p + q * s) • v1 + q • v2 = 0 := by
        funext i; have := congrFun heq i; simp at this ⊢; linarith
      exact hv2_ind (p + q * s) q (by
        by_contra hz; push Not at hz
        exact hne.elim (fun h => h (by simpa [hz.2] using hz.1)) (fun h => h hz.2)) this)) hv2_q
    rw [hv1_q] at hv
    have : x = bform G v1 v2 := by rw [show x = M 0 1 from rfl, hM_val]; simp [U]
    rwa [← this] at hv
  have hy_bd : |2 * y| ≤ (aN : Int) := by
    have hv := h_pair v1 v3 (cN : Int) (fun s => hv3_min _ (fun p q r hne heq => by
      have : (p + r * s) • v1 + q • v2 + r • v3 = 0 := by
        funext i; have := congrFun heq i; simp at this ⊢; linarith
      exact hv3_ind _ q r (by
        by_contra hz; push Not at hz
        exact hne.elim (fun h => h (by simpa [hz.2.2] using hz.1)) (fun h => h.elim (fun h' => h' hz.2.1) (fun h' => h' hz.2.2))) this)) hv3_q
    rw [hv1_q] at hv
    have : y = bform G v1 v3 := by rw [show y = M 0 2 from rfl, hM_val]; simp [U]
    rwa [← this] at hv
  have hz_bd : |2 * z| ≤ (bN : Int) := by
    have hv := h_pair v2 v3 (cN : Int) (fun s => hv3_min _ (fun p q r hne heq => by
      have : p • v1 + (q + r * s) • v2 + r • v3 = 0 := by
        funext i; have := congrFun heq i; simp at this ⊢; linarith
      exact hv3_ind p _ r (by
        by_contra hz; push Not at hz
        exact hne.elim (fun h => h hz.1) (fun h => h.elim (fun h' => h' (by simpa [hz.2.2] using hz.2.1)) (fun h' => h' hz.2.2))) this)) hv3_q
    rw [hv2_q] at hv
    have : z = bform G v2 v3 := by rw [show z = M 1 2 from rfl, hM_val]; simp [U]
    rwa [← this] at hv
  have hsign : ∀ (s1 s2 : Int), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      (cN : Int) ≤ (aN : Int) + (bN : Int) + (cN : Int) + 2 * s1 * s2 * x + 2 * s1 * y + 2 * s2 * z := by
    intro s1 s2 hs1 hs2
    have hind : indep3 (s1 • v1 + s2 • v2 + v3) := fun p q r hne heq => by
      have : (p + r * s1) • v1 + (q + r * s2) • v2 + r • v3 = 0 := by
        funext i; have := congrFun heq i; simp at this ⊢; linarith
      exact hv3_ind _ _ r (by
        by_contra hz; push Not at hz
        exact hne.elim (fun h => h (by simpa [hz.2.2] using hz.1))
          (fun h => h.elim (fun h' => h' (by simpa [hz.2.2] using hz.2.1)) (fun h' => h' hz.2.2))) this
    have hm := hv3_min _ hind
    have hq_exp : qform G (s1 • v1 + s2 • v2 + v3) =
        qform G v1 * s1 ^ 2 + qform G v2 * s2 ^ 2 + qform G v3 +
        2 * s1 * s2 * bform G v1 v2 + 2 * s1 * bform G v1 v3 + 2 * s2 * bform G v2 v3 := by
      have h1 := qform_add_smul hG.symm (s1 • v1 + s2 • v2) v3 1
      have h2 := qform_add_smul hG.symm (s1 • v1) v2 s2
      have hbf : bform G (s1 • v1 + s2 • v2) v3 = s1 * bform G v1 v3 + s2 * bform G v2 v3 := by
        rw [bform_add_left, bform_smul_left, bform_smul_left]
      have hqv1 : qform G (s1 • v1) = s1 ^ 2 * qform G v1 := by
        rw [qform_eq_bform, bform_smul_left, bform_symm (by ext a b; exact hG.symm b a),
            bform_smul_left, ← qform_eq_bform]; ring
      have hstep1 : qform G (s1 • v1 + s2 • v2 + v3) =
          qform G (s1 • v1 + s2 • v2) + 2 * 1 * bform G (s1 • v1 + s2 • v2) v3 + 1 ^ 2 * qform G v3 := by
        rw [show s1 • v1 + s2 • v2 + v3 = fun i => (s1 • v1 + s2 • v2) i + 1 * v3 i by funext i; simp]; exact h1
      have hstep2 : qform G (s1 • v1 + s2 • v2) =
          qform G (s1 • v1) + 2 * s2 * bform G (s1 • v1) v2 + s2 ^ 2 * qform G v2 := by
        rw [show s1 • v1 + s2 • v2 = fun i => (s1 • v1) i + s2 * v2 i by funext i; simp]; exact h2
      rw [hstep1, hstep2, hbf, hqv1, bform_smul_left]
      generalize qform G v1 = q1; generalize qform G v2 = q2; generalize qform G v3 = q3
      generalize bform G v1 v2 = b12; generalize bform G v1 v3 = b13; generalize bform G v2 v3 = b23
      ring
    have hx' : x = bform G v1 v2 := by rw [show x = M 0 1 from rfl, hM_val]; simp [U]
    have hy' : y = bform G v1 v3 := by rw [show y = M 0 2 from rfl, hM_val]; simp [U]
    have hz' : z = bform G v2 v3 := by rw [show z = M 1 2 from rfl, hM_val]; simp [U]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      exact hm.trans_eq (by rw [hq_exp, hv1_q, hv2_q, hv3_q, ← hx', ← hy', ← hz']; ring)
  -- Check signs cleanly via direct specialization
  have h111 := hsign 1 1 (Or.inl rfl) (Or.inl rfl)
  have h1n1 := hsign (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have h11n := hsign (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hn11 := hsign 1 (-1) (Or.inl rfl) (Or.inr rfl)
  -- Note: for s1, s2 ∈ {1, -1}, `a * s1^2 = a` and `b * s2^2 = b`, which `ring_nf` simplified directly!
  have halg := hermite3_alg ha_pos hab hbc hx_bd hy_bd hz_bd
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hMdet : M.det = (aN : Int) * ((bN : Int) * (cN : Int) - z * z) -
      x * (x * (cN : Int) - y * z) + y * (x * z - y * (bN : Int)) := by
    rw [Matrix.det_fin_three, hM00, hM11, hM22, hMsym 1 0, hMsym 2 0, hMsym 2 1,
        show M 0 1 = x from rfl, show M 0 2 = y from rfl, show M 1 2 = z from rfl]
    ring
  have hMG : M.det = G.det := by
    have := gram_det_mul_eq G U
    change M.det = U.det ^ 2 * G.det at this
    rw [this, hUdet_abs1, one_mul]
  refine ⟨v1, hv1_ne, ?_⟩
  rw [hv1_q, ← hMG]
  change (aN : Int) ^ 3 ≤ 2 * M.det
  rw [hMdet]
  have h1 : (aN : Int) * aN ≤ aN * bN := mul_le_mul_of_nonneg_left hab ha_pos.le
  have h2 : (aN : Int) * aN * aN ≤ aN * bN * cN := mul_le_mul h1 (hab.trans hbc) ha_pos.le (by nlinarith [ha_pos, hab])
  have hprod : (aN : Int) ^ 3 ≤ (aN : Int) * (bN : Int) * (cN : Int) := by
    calc (aN : Int) ^ 3 = aN * aN * aN := by ring
      _ ≤ aN * bN * cN := h2
  linarith only [hprod, halg]

set_option maxHeartbeats 400000 in
/-- Helper: given `A, C ∈ ℤ^{4×4}` with `A.det ≠ 0`, `Aᵀ C = d • I₄` (`d ≠ 0`),
and a primitive vector `z ∈ ℤ⁴` with `w = C z`, there exists `U ∈ SL_4(ℤ)` such that
the first 3 columns `M₃` of `A * U` satisfy `M₃ᵀ w = 0`, `M₃` is injective, and
`det(M₃ᵀ M₃) · d² = A.det² · ‖w‖²`. -/
private theorem sublattice3_gram_det {A C : Matrix (Fin 4) (Fin 4) Int} {d : Int}
    (hAdet : A.det ≠ 0) (hd : d ≠ 0) (hAC : A.transpose * C = d • 1)
    (z : Fin 4 → Int) (hprim : ∀ g : Int, (∀ i, g ∣ z i) → g = 1 ∨ g = -1) :
    ∃ (U : Matrix (Fin 4) (Fin 4) Int), U.det = 1 ∧
      let M3 : Matrix (Fin 4) (Fin 3) Int := Matrix.of fun r j => (A * U) r ⟨j.val, by omega⟩
      (∀ x : Fin 3 → Int, (∀ r, ∑ j, M3 r j * x j = 0) → x = 0) ∧
      (M3.transpose * M3).det * d ^ 2 = A.det ^ 2 * (∑ r : Fin 4, (C.mulVec z r) ^ 2) := by
  obtain ⟨W, hWd, hW3⟩ := extend_primitive_row4 z hprim
  let U := W.adjugate
  have hWU : W * U = 1 := by simpa [hWd] using Matrix.mul_adjugate W
  have hUd : U.det = 1 := by
    have := congrArg Matrix.det hWU
    rw [Matrix.det_mul, Matrix.det_one, hWd, one_mul] at this; exact this
  have hU_mul : Matrix.vecMul z U = ![0, 0, 0, 1] := by
    funext k
    have hk := congrFun (congrFun hWU 3) k
    simp only [Matrix.mul_apply, Matrix.one_apply] at hk
    have : (∑ j : Fin 4, z j * U j k) = ∑ j : Fin 4, W 3 j * U j k :=
      Finset.sum_congr rfl fun j _ => by rw [hW3 j]
    change (∑ j : Fin 4, z j * U j k) = _
    rw [this, hk]; fin_cases k <;> simp
  let M := A * U
  let w : Fin 4 → Int := C.mulVec z
  have hMw : M.transpose.mulVec w = d • ![0, 0, 0, 1] := by
    change (A * U).transpose.mulVec (C.mulVec z) = _
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAC,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    congr 1
    funext k
    have := congrFun hU_mul k
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm] using this
  let M3 : Matrix (Fin 4) (Fin 3) Int := Matrix.of fun r j => M r ⟨j.val, by omega⟩
  have hM3_orth : ∀ j : Fin 3, ∑ r : Fin 4, M3 r j * w r = 0 := by
    intro j
    have hj := congrFun hMw ⟨j.val, by omega⟩
    fin_cases j <;> simpa [M3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hj
  have hM3_inj : ∀ x : Fin 3 → Int, (∀ r, ∑ j, M3 r j * x j = 0) → x = 0 := by
    intro x hx
    let x4 : Fin 4 → Int := ![x 0, x 1, x 2, 0]
    have hMx : M.mulVec x4 = 0 := by
      funext r
      have := hx r
      simp [M3, x4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] at this ⊢
      exact this
    have hMdet : M.det = A.det := by simp [M, Matrix.det_mul, hUd]
    have := congrArg (fun v => M.adjugate.mulVec v) hMx
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hMdet,
        Matrix.smul_mulVec, Matrix.one_mulVec] at this
    funext j
    have hj := congrFun this ⟨j.val, by omega⟩
    simp at hj
    have hxj := hj.resolve_left hAdet
    fin_cases j <;> simpa [x4] using hxj
  let Q : Matrix (Fin 4) (Fin 4) Int := Matrix.of fun r j =>
    if hj : j.val < 3 then M3 r ⟨j.val, hj⟩ else w r
  have hQTQ : Q.transpose * Q = Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then (M3.transpose * M3) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < 3 then 0 else ∑ r : Fin 4, w r ^ 2 := by
    have hM3_orth' : ∀ j : Fin 3, ∑ r : Fin 4, w r * M3 r j = 0 := fun j => by
      have := hM3_orth j; simpa [mul_comm] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [Q, Matrix.mul_apply, Matrix.transpose_apply]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · have := hM3_orth 0; simpa [Fin.sum_univ_four] using this
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · have := hM3_orth 1; simpa [Fin.sum_univ_four] using this
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · have := hM3_orth 2; simpa [Fin.sum_univ_four] using this
    · have := hM3_orth' 0; simpa [Fin.sum_univ_four] using this
    · have := hM3_orth' 1; simpa [Fin.sum_univ_four] using this
    · have := hM3_orth' 2; simpa [Fin.sum_univ_four] using this
    · simp [Fin.sum_univ_four, sq]
  have hdetQTQ : (Q.transpose * Q).det = (M3.transpose * M3).det * (∑ r : Fin 4, w r ^ 2) := by
    rw [hQTQ, Matrix.det_succ_row _ 3, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl,
      Nat.lt_irrefl, ↓reduceDIte, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
      show (2 : Nat) < 3 by decide, mul_zero, zero_mul, add_zero, zero_add,
      show (3 : Nat) + 3 = 6 by decide, show ((-1 : Int) ^ 6) = 1 by norm_num, one_mul]
    rw [mul_comm]
    congr 1
  have hQTM_det : (Q.transpose * M).det = (M3.transpose * M3).det * d := by
    let P : Matrix (Fin 4) (Fin 4) Int := Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then (M3.transpose * M3) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else ∑ r : Fin 4, M3 r ⟨i.val, hi⟩ * M r 3
      else if j = 3 then d else 0
    have hblk : Q.transpose * M = P := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]; rfl
      · simp [Q, P, M3, Matrix.mul_apply, Fin.sum_univ_four]
      · have := hM3_orth 0; simpa [Q, P, M3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, mul_comm] using this
      · have := hM3_orth 1; simpa [Q, P, M3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, mul_comm] using this
      · have := hM3_orth 2; simpa [Q, P, M3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, mul_comm] using this
      · have := congrFun hMw 3; simpa [Q, P, M3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using this
    rw [hblk, Matrix.det_succ_row _ 3, Fin.sum_univ_four]
    simp only [P, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl,
      Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      mul_zero, zero_mul, add_zero, zero_add,
      show (3 : Nat) + 3 = 6 by decide, show ((-1 : Int) ^ 6) = 1 by norm_num, one_mul]
    rw [mul_comm]
    have hsub : P.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) = M3.transpose * M3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.submatrix_apply, Fin.succAbove]
    rw [hsub]
  have hQdet_sq : Q.det ^ 2 = (M3.transpose * M3).det * (∑ r : Fin 4, w r ^ 2) := by
    rw [← hdetQTQ, Matrix.det_mul, Matrix.det_transpose]; ring
  have hMdet : M.det = A.det := by simp [M, Matrix.det_mul, hUd]
  have hLHS : ((M3.transpose * M3).det * d) ^ 2 =
      (M3.transpose * M3).det * (∑ r : Fin 4, w r ^ 2) * A.det ^ 2 := by
    calc ((M3.transpose * M3).det * d) ^ 2
        = (Q.transpose * M).det ^ 2 := by rw [hQTM_det]
      _ = Q.det ^ 2 * M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose]; ring
      _ = _ := by rw [hQdet_sq, hMdet]
  have hdet_pos : 0 < (M3.transpose * M3).det := by
    have hG3 := posDefInt_gram M3 hM3_inj
    obtain ⟨x0, hx0_ne, hx0⟩ := hermite3_gram (M3.transpose * M3) hG3
    have hpx := hG3.pos x0 hx0_ne
    have hcube : 0 < qform (M3.transpose * M3) x0 ^ 3 := pow_pos hpx 3
    linarith
  refine ⟨U, hUd, hM3_inj, ?_⟩
  have hstep : (M3.transpose * M3).det * ((M3.transpose * M3).det * d ^ 2 - A.det ^ 2 * ∑ r : Fin 4, w r ^ 2) = 0 := by
    linarith
  have h2 := (mul_eq_zero.mp hstep).resolve_left hdet_pos.ne'
  linarith

/-- Helper: shortest nonzero vector in `A ℤ⁴` has primitive coefficients `z`. -/
private theorem shortest_is_primitive (A : Matrix (Fin 4) (Fin 4) Int) (hAdet : A.det ≠ 0) :
    ∃ z : Fin 4 → Int, z ≠ 0 ∧
      (∀ d : Int, (∀ i, d ∣ z i) → d = 1 ∨ d = -1) ∧
      (∀ y : Fin 4 → Int, y ≠ 0 → ∑ r : Fin 4, (A.mulVec z r) ^ 2 ≤ ∑ r : Fin 4, (A.mulVec y r) ^ 2) := by
  classical
  have hG := posDefInt_gram A (fun x hx => by
    have hm : A.mulVec x = 0 := funext hx
    have := congrArg (fun v => A.adjugate.mulVec v) hm
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec] at this
    funext i; have := congrFun this i; simp at this
    exact this.resolve_left hAdet)
  have hex : ∃ n : Nat, ∃ y : Fin 4 → Int, y ≠ 0 ∧ qform (A.transpose * A) y = (n : Int) := by
    have hne : (![1, 0, 0, 0] : Fin 4 → Int) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
    exact ⟨(qform (A.transpose * A) ![1, 0, 0, 0]).toNat, ![1, 0, 0, 0], hne, by have := hG.pos _ hne; omega⟩
  let mN := Nat.find hex
  obtain ⟨z, hz_ne, hz_q⟩ := Nat.find_spec hex
  have hz_min : ∀ y : Fin 4 → Int, y ≠ 0 → qform (A.transpose * A) z ≤ qform (A.transpose * A) y := by
    intro y hy; have hp := hG.pos y hy; have hle := Nat.find_min' hex ⟨y, hy, (Int.toNat_of_nonneg hp.le).symm⟩; omega
  refine ⟨z, hz_ne, ?_, fun y hy => ?_⟩
  · intro d hdvd
    have hd_ne : d ≠ 0 := by
      rintro rfl
      exact hz_ne (funext fun i => by simpa using hdvd i)
    let z' : Fin 4 → Int := fun i => z i / d
    have hz'_eq : z = d • z' := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, z']
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    have hz'_ne : z' ≠ 0 := fun h => hz_ne (by rw [hz'_eq, h, smul_zero])
    have hq_sc : qform (A.transpose * A) z = d ^ 2 * qform (A.transpose * A) z' := by
      rw [hz'_eq, qform_eq_bform, bform_smul_left,
          bform_symm (by ext i j; exact hG.symm j i), bform_smul_left, ← qform_eq_bform]; ring
    have hpos' := hG.pos z' hz'_ne
    have hle := hz_min z' hz'_ne
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    have habs : d.natAbs ≤ 1 := by
      have : (d.natAbs : Int) ^ 2 = d ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      have : (d.natAbs : Int) ^ 2 ≤ 1 := by linarith
      have : d.natAbs ^ 2 ≤ 1 := by exact_mod_cast this
      nlinarith
    have := Int.natAbs_pos.mpr hd_ne
    omega
  · simpa [qform_gram, Matrix.mulVec, dotProduct] using hz_min y hy

/-- **Exact 4D Hermite constant `γ_4 = √2`**, pure integer form:
for every full-rank `4 × 4` integer matrix `B`, there exists a nonzero `y ∈ ℤ⁴` with
`‖B y‖⁸ ≤ 4 · det(B)²`. -/
theorem hermite4_exact (B : Matrix (Fin 4) (Fin 4) Int) (hBdet : B.det ≠ 0) :
    ∃ y : Fin 4 → Int, y ≠ 0 ∧ (∑ r : Fin 4, (B.mulVec y r) ^ 2) ^ 4 ≤ 4 * B.det ^ 2 := by
  let C := B.adjugate.transpose
  have hBC : B.transpose * C = B.det • 1 := by
    have := congrArg Matrix.transpose (Matrix.adjugate_mul B)
    simpa [C, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using this
  have hCdet : C.det = B.det ^ 3 := by
    have := congrArg Matrix.det hBC
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at this
    have hmul : B.det * C.det = B.det * B.det ^ 3 := by linarith
    exact mul_left_cancel₀ hBdet hmul
  have hCdet_ne : C.det ≠ 0 := by rw [hCdet]; exact pow_ne_zero 3 hBdet
  have hCB : C.transpose * B = B.det • 1 := by
    simpa [C, Matrix.transpose_transpose] using Matrix.adjugate_mul B
  -- Pick shortest primitive vector `v1 = B y0` in `L` and `w1 = C z0` in `det(B) L*`.
  obtain ⟨y0, hy0_ne, hy0_prim, hy0_min⟩ := shortest_is_primitive B hBdet
  obtain ⟨z0, hz0_ne, hz0_prim, hz0_min⟩ := shortest_is_primitive C hCdet_ne
  set L1 : Int := ∑ r : Fin 4, (B.mulVec y0 r) ^ 2
  set D1 : Int := ∑ r : Fin 4, (C.mulVec z0 r) ^ 2
  -- Sublattice 1: `M3 ⊂ L ∩ w1⊥` has `det(M3ᵀ M3) * det(B)² = det(B)² * D1`, hence `det = D1`.
  obtain ⟨U1, hU1d, hM3_inj, hM3_det⟩ := sublattice3_gram_det hBdet hBdet hBC z0 hz0_prim
  let M3 : Matrix (Fin 4) (Fin 3) Int := Matrix.of fun r j => (B * U1) r ⟨j.val, by omega⟩
  have hM3_det' : (M3.transpose * M3).det = D1 :=
    mul_right_cancel₀ (pow_ne_zero 2 hBdet) (by
      calc (M3.transpose * M3).det * B.det ^ 2 = B.det ^ 2 * D1 := hM3_det
        _ = D1 * B.det ^ 2 := by ring)
  obtain ⟨xL, hxL_ne, hxL_bd⟩ := hermite3_gram (M3.transpose * M3) (posDefInt_gram M3 hM3_inj)
  have hL_bd : L1 ^ 3 ≤ 2 * D1 := by
    let y : Fin 4 → Int := U1.mulVec ![xL 0, xL 1, xL 2, 0]
    have hy_ne : y ≠ 0 := by
      intro hy
      have hU1inv : U1.adjugate * U1 = 1 := by simpa [hU1d] using Matrix.adjugate_mul U1
      have := congrArg (fun v => U1.adjugate.mulVec v) hy
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hU1inv, Matrix.one_mulVec] at this
      exact hxL_ne (by
        funext j; fin_cases j
        · exact congrFun this 0
        · exact congrFun this 1
        · exact congrFun this 2)
    have hBy : B.mulVec y = M3.mulVec xL := by
      change B.mulVec (U1.mulVec _) = _
      rw [Matrix.mulVec_mulVec]
      funext r; simp [M3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    have hle : L1 ≤ qform (M3.transpose * M3) xL := by
      have := hy0_min y hy_ne
      rw [qform_gram]
      have hsum : (∑ r : Fin 4, (∑ i : Fin 3, M3 r i * xL i) ^ 2) = ∑ r : Fin 4, (B.mulVec y r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have := congrFun hBy r
        simpa [Matrix.mulVec, dotProduct] using congrArg (fun t : Int => t ^ 2) this.symm
      rw [hsum]; exact this
    have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun r _ => sq_nonneg _
    have hpow : L1 ^ 3 ≤ qform (M3.transpose * M3) xL ^ 3 := pow_le_pow_left₀ hL1_nn hle 3
    rw [hM3_det'] at hxL_bd
    exact hpow.trans hxL_bd
  -- Sublattice 2: `N3 ⊂ C ℤ⁴ ∩ v1⊥` has `det(N3ᵀ N3) * det(B)² = det(B)⁶ * L1`, hence `det = L1 * det(B)⁴`.
  obtain ⟨U2, hU2d, hN3_inj, hN3_det⟩ := sublattice3_gram_det hCdet_ne hBdet hCB y0 hy0_prim
  let N3 : Matrix (Fin 4) (Fin 3) Int := Matrix.of fun r j => (C * U2) r ⟨j.val, by omega⟩
  have hN3_det' : (N3.transpose * N3).det = L1 * B.det ^ 4 := by
    have heq : (N3.transpose * N3).det * B.det ^ 2 = (L1 * B.det ^ 4) * B.det ^ 2 := by
      calc (N3.transpose * N3).det * B.det ^ 2 = C.det ^ 2 * L1 := hN3_det
        _ = (B.det ^ 3) ^ 2 * L1 := by rw [hCdet]
        _ = (L1 * B.det ^ 4) * B.det ^ 2 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hBdet) heq
  obtain ⟨xD, hxD_ne, hxD_bd⟩ := hermite3_gram (N3.transpose * N3) (posDefInt_gram N3 hN3_inj)
  have hD_bd : D1 ^ 3 ≤ 2 * L1 * B.det ^ 4 := by
    let z : Fin 4 → Int := U2.mulVec ![xD 0, xD 1, xD 2, 0]
    have hz_ne : z ≠ 0 := by
      intro hz
      have hU2inv : U2.adjugate * U2 = 1 := by simpa [hU2d] using Matrix.adjugate_mul U2
      have := congrArg (fun v => U2.adjugate.mulVec v) hz
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hU2inv, Matrix.one_mulVec] at this
      exact hxD_ne (by
        funext j; fin_cases j
        · exact congrFun this 0
        · exact congrFun this 1
        · exact congrFun this 2)
    have hCz : C.mulVec z = N3.mulVec xD := by
      change C.mulVec (U2.mulVec _) = _
      rw [Matrix.mulVec_mulVec]
      funext r; simp [N3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    have hle : D1 ≤ qform (N3.transpose * N3) xD := by
      have := hz0_min z hz_ne
      rw [qform_gram]
      have hsum : (∑ r : Fin 4, (∑ i : Fin 3, N3 r i * xD i) ^ 2) = ∑ r : Fin 4, (C.mulVec z r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have := congrFun hCz r
        simpa [Matrix.mulVec, dotProduct] using congrArg (fun t : Int => t ^ 2) this.symm
      rw [hsum]; exact this
    have hD1_nn : 0 ≤ D1 := Finset.sum_nonneg fun r _ => sq_nonneg _
    have hpow : D1 ^ 3 ≤ qform (N3.transpose * N3) xD ^ 3 := pow_le_pow_left₀ hD1_nn hle 3
    rw [hN3_det'] at hxD_bd
    exact hpow.trans (by linarith)
  -- Self-dual Mordell cancellation: `L1^9 ≤ 8 * D1^3 ≤ 16 * L1 * det(B)^4 ⟹ L1^4 ≤ 4 * det(B)^2`!
  have hL1_pos : 0 < L1 := by
    have hB_inj : ∀ x : Fin 4 → Int, (∀ r, ∑ i, B r i * x i = 0) → x = 0 := by
      intro x hx
      have hm : B.mulVec x = 0 := funext hx
      have := congrArg (fun v => B.adjugate.mulVec v) hm
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec] at this
      funext i; have := congrFun this i; simp at this
      exact this.resolve_left hBdet
    have hp := (posDefInt_gram B hB_inj).pos y0 hy0_ne
    rw [qform_gram] at hp
    simpa [L1, Matrix.mulVec, dotProduct] using hp
  have hD1_nn : 0 ≤ D1 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hL9 : L1 ^ 9 ≤ 16 * L1 * B.det ^ 4 := by
    calc L1 ^ 9 = (L1 ^ 3) ^ 3 := by ring
      _ ≤ (2 * D1) ^ 3 := pow_le_pow_left₀ (by positivity) hL_bd 3
      _ = 8 * D1 ^ 3 := by ring
      _ ≤ 8 * (2 * L1 * B.det ^ 4) := by linarith
      _ = 16 * L1 * B.det ^ 4 := by ring
  have hL8 : L1 ^ 8 ≤ (4 * B.det ^ 2) ^ 2 := by
    have hstep : L1 * (L1 ^ 8 - 16 * B.det ^ 4) ≤ 0 := by linarith
    have : L1 ^ 8 ≤ 16 * B.det ^ 4 := by nlinarith
    linarith
  have hL4 : L1 ^ 4 ≤ 4 * B.det ^ 2 := by
    by_contra hgt; push Not at hgt
    have hnn : 0 ≤ 4 * B.det ^ 2 := by positivity
    have : (4 * B.det ^ 2) ^ 2 < (L1 ^ 4) ^ 2 := by nlinarith
    linarith [show (L1 ^ 4) ^ 2 = L1 ^ 8 by ring]
  exact ⟨y0, hy0_ne, hL4⟩

end HermiteSVP.Dim4
