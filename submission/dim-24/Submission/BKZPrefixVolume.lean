import Submission.BKZCompressedPrefix
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Prefix Gram determinant is a multiple of the corresponding determinant
of any integer generating family of the same size containing its rows. -/
theorem prefix_gram_factor {k n : Nat} {B C : Fin k → Fin k → Int}
    (hn : n ≤ k) (h : ∀ i, InRowLat (cutRows B n) (cutRows C n i)) :
    ∃ z : Int, bD (gramMat C) n = z^2 * bD (gramMat B) n := by
  classical
  choose v hv using h
  let A : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => v ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  let E (T : Fin k → Fin k → Int) : Matrix (Fin n) (Fin k) Int :=
    Matrix.of fun i j => T ⟨i.val,by omega⟩ j
  have he : E C = A * E B := by
    ext i j
    have hh := hv ⟨i.val,by omega⟩ j
    simp only [cutRows,show i.val<n from i.isLt,if_true] at hh
    simp only [E,A,Matrix.of_apply,Matrix.mul_apply]
    let f : Nat → Int := fun t => if ht : t < k then v ⟨i.val,by omega⟩ ⟨t,ht⟩ * (if t < n then B ⟨t,ht⟩ j else 0) else 0
    have h1 := Fin.sum_univ_eq_sum_range f n
    have h2 := Fin.sum_univ_eq_sum_range f k
    have hs : ∑ t ∈ Finset.range n, f t = ∑ t ∈ Finset.range k, f t := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro t ht hnt
      simp [f,Finset.mem_range.mp ht,show ¬t<n from by simpa using hnt]
    have h3 : ∑ t : Fin n, f t.val = ∑ t : Fin n, v ⟨i.val,by omega⟩ ⟨t.val,by omega⟩ * B ⟨t.val,by omega⟩ j := by
      apply Finset.sum_congr rfl
      intro t _
      simp [f,t.isLt,show t.val<k by omega]
    have h4 : ∑ t : Fin k, f t.val = ∑ t : Fin k, v ⟨i.val,by omega⟩ t * (if t.val < n then B t j else 0) := by
      simp [f]
    rw [hh]; simp only [ite_apply,Pi.zero_apply]; rw [← h4,h2,← hs,← h1,h3]
  have hg (T : Fin k → Fin k → Int) :
      bD (gramMat T) n = (E T * (E T).transpose).det := by
    unfold bD
    rw [dif_pos hn]
    congr 1
  refine ⟨A.det,?_⟩
  rw [hg C,hg B,he,Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.det_mul,Matrix.mul_assoc,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem prefix_gram_equal {k n : Nat} {B C : Fin k → Fin k → Int}
    (hn : n ≤ k) (h : SameRowLat (cutRows C n) (cutRows B n)) :
    bD (gramMat C) n = bD (gramMat B) n := by
  obtain ⟨u,hu⟩ := prefix_gram_factor hn h.2
  obtain ⟨v,hv⟩ := prefix_gram_factor hn h.1
  by_cases hz : bD (gramMat B) n = 0
  · rw [hu,hz,mul_zero]
  · have hc : bD (gramMat C) n ≠ 0 := by intro he; rw [he,mul_zero] at hv; contradiction
    have hu0 : u ≠ 0 := by intro he; simp [he] at hu; contradiction
    have hv0 : v ≠ 0 := by intro he; simp [he] at hv; contradiction
    have hpB : 0 ≤ bD (gramMat B) n := by
      have hh := dep_bD_eq_prod_gsSqQ_all B hn
      have hp : (0 : ℚ) ≤ ∏ t : Fin n, gsSqQ B t.val (by omega) :=
        Finset.prod_nonneg fun _ _ => gsDot_self_nonneg _
      rw [← hh] at hp
      exact_mod_cast hp
    have hpC : 0 ≤ bD (gramMat C) n := by rw [hu]; positivity
    have h1 : (1 : Int) ≤ u^2 := by rcases lt_or_gt_of_ne hu0 with h|h <;> nlinarith
    have h2 : (1 : Int) ≤ v^2 := by rcases lt_or_gt_of_ne hv0 with h|h <;> nlinarith
    apply le_antisymm
    · calc _ = 1*bD (gramMat C) n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hpC
        _ = _ := hv.symm
    · calc _ = 1*bD (gramMat B) n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpB
        _ = _ := hu.symm

#print axioms prefix_gram_equal
end HermiteSVP.FP
