import Submission.LLLMathGen3
import Submission.BKZSymmetric

/-! Connect the order-independent axis bound to the exact Gram-determinant
identities used by the reference RV64 LLL proof. -/
namespace HermiteSVP.FP
open HermiteSVP.Gen HermiteSVP.BKZ
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

/-- A failing Lovasz swap changes exactly two GSO squares. Their product is
unchanged and each lies between the two old squares. -/
theorem bkz_swap_gso_pair {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < delta_den) (hdel_le : delta_num ≤ delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i+1) * bD (gramMat B) (i-1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
      (delta_den : Int) * minorB (gramMat B) (i-1) i (i-1) ^ 2) :
    let B' := rowSwap B ⟨i-1, by omega⟩ ⟨i, hik⟩
    let x := gsSqQ B (i-1) (by omega)
    let y := gsSqQ B i hik
    let u := gsSqQ B' (i-1) (by omega)
    let v := gsSqQ B' i hik
    0 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧
      y ≤ u ∧ u ≤ x ∧ y ≤ v ∧ v ≤ x ∧ u*v = x*y ∧
      (∀ j (hj : j < k), j ≠ i-1 → j ≠ i → gsSqQ B' j hj = gsSqQ B j hj) := by
  dsimp only
  let B' := rowSwap B ⟨i-1, by omega⟩ ⟨i, hik⟩
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  have hprev : (0 : ℚ) < bD (gramMat B) (i-1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hcur : (0 : ℚ) < bD (gramMat B) i := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hnext : (0 : ℚ) < bD (gramMat B) (i+1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hnew : (0 : ℚ) < bD (gramMat B') i := by exact_mod_cast bD_gram_pos B' hdet' (by omega)
  have hstep := lll_swap_decreases_bD B hdet hi hik hden hfail
  have hnewleI : bD (gramMat B') i ≤ bD (gramMat B) i := by
    have hp := bD_gram_pos B hdet (by omega : i ≤ k)
    have hdn : (0 : ℤ) < delta_den := by exact_mod_cast hden
    have hdl : (delta_num : ℤ) ≤ delta_den := by exact_mod_cast hdel_le
    change (delta_den : ℤ) * bD (gramMat B') i < (delta_num : ℤ) * bD (gramMat B) i at hstep
    nlinarith [mul_le_mul_of_nonneg_right hdl hp.le]
  have hnewle : (bD (gramMat B') i : ℚ) ≤ bD (gramMat B) i := by exact_mod_cast hnewleI
  have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun a b => by simp [gramMat, mul_comm]
  have hbare := bareiss_step (gramMat B) (m := i-1) (i := i) (j := i) (by omega) hik hik
    (bD_gram_pos B hdet (by omega)).ne'
  rw [show i-1+1=i by omega, minorB_diag _ hik, minorB_symm _ hsym (i-1) (i-1) i,
    ← bD_rowSwap_adj_eq B hi hik] at hbare
  have hgeI : bD (gramMat B) (i-1) * bD (gramMat B) (i+1) ≤ bD (gramMat B) i * bD (gramMat B') i := by
    nlinarith [sq_nonneg (minorB (gramMat B) (i-1) i (i-1))]
  have hge : (bD (gramMat B) (i-1) : ℚ) * bD (gramMat B) (i+1) ≤
      (bD (gramMat B) i : ℚ) * bD (gramMat B') i := by exact_mod_cast hgeI
  have hprev' : bD (gramMat B') (i-1) = bD (gramMat B) (i-1) :=
    bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
  have hnext' : bD (gramMat B') (i+1) = bD (gramMat B) (i+1) :=
    bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
  have hx : gsSqQ B (i-1) (by omega) = (bD (gramMat B) i : ℚ) / bD (gramMat B) (i-1) := by
    rw [gsSqQ_eq_bD_div B hdet, show i-1+1=i by omega]
  have hy : gsSqQ B i hik = (bD (gramMat B) (i+1) : ℚ) / bD (gramMat B) i :=
    gsSqQ_eq_bD_div B hdet hik
  have hu : gsSqQ B' (i-1) (by omega) = (bD (gramMat B') i : ℚ) / bD (gramMat B) (i-1) := by
    rw [gsSqQ_eq_bD_div B' hdet', show i-1+1=i by omega, hprev']
  have hv : gsSqQ B' i hik = (bD (gramMat B) (i+1) : ℚ) / bD (gramMat B') i := by
    rw [gsSqQ_eq_bD_div B' hdet', hnext']
  change 0 < gsSqQ B (i-1) _ ∧ 0 < gsSqQ B i hik ∧ 0 < gsSqQ B' (i-1) _ ∧ 0 < gsSqQ B' i hik ∧ _
  rw [hx, hy, hu, hv]
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hcur hprev]; simpa [mul_comm] using hge
  · exact div_le_div_of_nonneg_right hnewle hprev.le
  · exact div_le_div_of_nonneg_left hnext.le hnew hnewle
  · rw [div_le_div_iff₀ hnew hprev]; simpa [mul_comm] using hge
  · field_simp
  · intro j hj hj1 hj2
    rw [gsSqQ_eq_bD_div B' hdet', gsSqQ_eq_bD_div B hdet,
      bD_rowSwap_adj_ne B hi hik (by omega) (by omega), bD_rowSwap_adj_ne B hi hik (by omega) hj2]

/-- At fixed radius, swapping is a balancing operation on the reciprocal
GSO axes used by enumeration. Padding and clamping do not invalidate it. -/
theorem bkz_swap_padded_axes {R x y u v f g : ℝ}
    (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hyu : y ≤ u) (hux : u ≤ x) (hp : u*v = x*y)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    let a := f * max 1 (Real.sqrt (R/x)) + g
    let b := f * max 1 (Real.sqrt (R/y)) + g
    let c := f * max 1 (Real.sqrt (R/u)) + g
    let d := f * max 1 (Real.sqrt (R/v)) + g
    c+d ≤ a+b ∧ c*d ≤ a*b := by
  dsimp only
  apply balanced_padded_clamp (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR.le hy (hyu.trans hux))
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR.le hu hux)
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR.le hy hyu)
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ R/u), ← Real.sqrt_mul (by positivity : 0 ≤ R/x)]
    congr 1
    rw [div_mul_div_comm, div_mul_div_comm, hp]
  · exact hf
  · exact hg

#print axioms bkz_swap_gso_pair
#print axioms bkz_swap_padded_axes
end HermiteSVP.FP
