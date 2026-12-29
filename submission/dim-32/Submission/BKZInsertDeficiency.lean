import Submission.BKZInsertLattice
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- An explicit nonzero integral relation supported on a prefix makes
its Gram determinant zero. -/
theorem bD_zero_of_supported_relation {K : Nat} (C : Fin K → Fin K → Int)
    {n : Nat} (hn : n ≤ K) (z : Fin K → Int)
    (hs : ∀ i, n ≤ i.val → z i = 0)
    (hz : ∃ i : Fin K, i.val < n ∧ z i ≠ 0)
    (hrel : ∀ j, ∑ i, z i * C i j = 0) : bD (gramMat C) n = 0 := by
  let G : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => gramMat C ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  let c : Fin n → Int := fun i => z ⟨i.val,by omega⟩
  have hc : c ≠ 0 := by
    obtain ⟨i,hi,hiz⟩ := hz
    intro he
    exact hiz (congrFun he ⟨i.val,hi⟩)
  have hsum : ∀ j : Fin K, ∑ i : Fin n, c i * C ⟨i.val,by omega⟩ j = 0 := by
    intro j
    let f : Nat → Int := fun i => if h : i < K then z ⟨i,h⟩ * C ⟨i,h⟩ j else 0
    have h1 := Fin.sum_univ_eq_sum_range f n
    have h2 := Fin.sum_univ_eq_sum_range f K
    have h3 : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range K, f i := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro i hik hin
      have hi := Finset.mem_range.mp hik
      simp only [Finset.mem_range,not_lt] at hin
      simp [f,hi,hs ⟨i,hi⟩ hin]
    have h4 : ∑ i : Fin n, f i.val = ∑ i : Fin n, c i * C ⟨i.val,by omega⟩ j := by
      apply Finset.sum_congr rfl
      intro i _
      simp [f,c,show i.val < K by omega]
    have h5 : ∑ i : Fin K, f i.val = ∑ i : Fin K, z i * C i j := by
      simp [f]
    rw [← h4,h1,h3,← h2,h5,hrel]
  have hmul : G.transpose.mulVec c = 0 := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,G,Matrix.of_apply,Pi.zero_apply,gramMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    rw [show (∑ i : Fin n, (C ⟨i.val,by omega⟩ r * C ⟨j.val,by omega⟩ r)*c i) =
      (∑ i : Fin n, c i * C ⟨i.val,by omega⟩ r)*C ⟨j.val,by omega⟩ r by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring,
      hsum r,zero_mul]
  have hadj := congrArg G.transpose.adjugate.mulVec hmul
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero,Matrix.det_transpose] at hadj
  have hd : G.det = 0 := by
    by_contra he
    apply hc
    funext i
    exact (mul_eq_zero.mp (congrFun hadj i)).resolve_left he
  simpa [bD,hn,G] using hd

theorem insertBasis_prefix_dependent {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1))
    (x : Fin k → Int) {l : Nat} (hl : l ≤ k) (ha : a.val < l+1)
    (hx : ∀ i : Fin k, l ≤ i.val → x i = 0) :
    bD (gramMat (padRows (insertBasis B a x))) (l+1) = 0 := by
  let z : Fin (k+1) → Int := Fin.insertNth a 1 (fun i => -x i)
  apply bD_zero_of_supported_relation _ (by omega) z
  · intro j hj
    have hne : j ≠ a := by intro h; subst j; omega
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hne
    have hh : l ≤ i.val := by
      by_cases hi : i.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi] at hj; simp at hj; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)] at hj; simp at hj; omega
    simp [z,hx i hh]
  · exact ⟨a,ha,by simp [z]⟩
  · intro j
    rw [Fin.sum_univ_succAbove _ a,inserted_row]
    simp only [z,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,one_mul,inserted_old_row,neg_mul,Finset.sum_neg_distrib]
    ring

#print axioms insertBasis_prefix_dependent
end HermiteSVP.FP
