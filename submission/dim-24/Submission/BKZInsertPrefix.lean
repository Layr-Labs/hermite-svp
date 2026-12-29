import Submission.BKZPrefixVolume
import Submission.BKZInsertProjection
import Submission.BKZInsertDeficiency
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

theorem bD_pad_prefix {k j : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hj : j ≤ k) (hc : ∀ i : Fin k, C i.castSucc = padBasis B i.castSucc) :
    bD (gramMat C) j = bD (gramMat B) j := by
  apply Int.cast_injective (α := ℚ)
  rw [dep_bD_eq_prod_gsSqQ_all C (by omega),dep_bD_eq_prod_gsSqQ_all B hj]
  apply Finset.prod_congr rfl
  intro t _
  exact gsSqQ_pad_prefix B C hc t.val (by omega)

theorem compressedPrefix_pad_eq {k j : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hj : j ≤ k) (hc : ∀ i : Fin k, C i.castSucc = padBasis B i.castSucc)
    (hdet : (Matrix.of B).det ≠ 0) :
    compressedPrefix C j = (bD (gramMat B) j : ℚ) := by
  rw [compressedPrefix_eq_bD C (by omega) (fun t ht => by
    rw [gsSqQ_pad_prefix B C hc t (by omega)]
    exact (bStar_props B hdet t (by omega)).2.1),bD_pad_prefix B C hj hc]

theorem insertBasis_cut_eq {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int)
    {t : Nat} (ht : t ≤ k) (ha : a.val ≤ t)
    (hx : ∀ i : Fin k, t ≤ i.val → x i = 0) :
    SameRowLat (cutRows (padRows (insertBasis B a x)) (t+1)) (cutRows (padBasis B) t) := by
  classical
  constructor
  · intro j
    by_cases hj : j.val < t
    · let i : Fin k := ⟨j.val,by omega⟩
      have he : i.castSucc = j := Fin.ext rfl
      have hi : (a.succAbove i).val < t+1 := by
        by_cases h : i.castSucc < a
        · rw [Fin.succAbove_of_castSucc_lt _ _ h]; simpa [i] using show j.val<t+1 by omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]; simp [i]; omega
      refine ⟨fun r => if r=a.succAbove i then 1 else 0,fun r => ?_⟩
      rw [Finset.sum_eq_single (a.succAbove i)]
      · simp [cutRows,hi,hj,inserted_old_row,he]
      · intro u _ hu; simp [hu]
      · simp
    · exact ⟨0,fun r => by simp [cutRows,hj]⟩
  · intro j
    by_cases hj : j.val < t+1
    · by_cases hja : j=a
      · subst j
        refine ⟨Fin.insertNth (Fin.last k) 0 x,fun r => ?_⟩
        simp only [cutRows,if_pos hj,inserted_row,Fin.sum_univ_castSucc,Fin.insertNth_apply_same,
          zero_mul,add_zero]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val<t
        · simp [hi]
        · simp [hi,hx i (by omega)]
      · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hja
        have hi : i.val<t := by
          by_cases h : i.castSucc < a
          · have hh : i.val < a.val := h; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)] at hj
            simp at hj; omega
        refine ⟨fun r => if r=i.castSucc then 1 else 0,fun r => ?_⟩
        rw [Finset.sum_eq_single i.castSucc]
        · simp [cutRows,hj,hi,inserted_old_row]
        · intro u _ hu; simp [hu]
        · simp
    · exact ⟨0,fun r => by simp [cutRows,hj]⟩

theorem inserted_earlier_gso {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int)
    {r : Nat} (hr : r < a.val) :
    gsSqQ (padRows (insertBasis B a x)) r (by omega) = gsSqQ B r (by omega) := by
  let C := padRows (insertBasis B a x)
  let P := padBasis B
  have hc : ∀ t : Fin (k+1), t.val<a.val → C t = P t := by
    intro t ht
    simp [C,P,pad_insert_eq,depInsertRow,ht]
  have hs := depPrefixSpan_eq_of_prefix_eq (n := r) (fun t ht => hc t (by omega))
  have he := dep_bStar_same_prefix (by omega : r<k+1) hs (hc ⟨r,by omega⟩ hr)
  change gsSqQ C r _ = _
  unfold gsSqQ at *
  rw [he]
  exact gsSqQ_pad_prefix B P (fun _ => rfl) r (by omega)

theorem inserted_prefix_early {k j : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int)
    (hj : j ≤ a.val) (hdet : (Matrix.of B).det ≠ 0) :
    compressedPrefix (padRows (insertBasis B a x)) j = (bD (gramMat B) j : ℚ) := by
  rw [compressedPrefix_eq_prod _ (by omega) (fun t ht => by
    rw [inserted_earlier_gso B a x (by omega : t<a.val)]
    exact (bStar_props B hdet t (by omega)).2.1),dep_bD_eq_prod_gsSqQ_all B (by omega)]
  apply Finset.prod_congr rfl
  intro t _
  exact inserted_earlier_gso B a x (by omega : t.val<a.val)

theorem inserted_prefix_new {k a q : Nat} (B : Fin k → Fin k → Int) (x : Nat → Int)
    (haq : a+q ≤ k) (hq : 1 ≤ q) (hdet : (Matrix.of B).det ≠ 0)
    (hx : 0 < fpProjQForm B a q haq x) :
    compressedPrefix (padRows (insertBasis B ⟨a,by omega⟩ (blockCoeff a q x))) (a+1) =
      (bD (gramMat B) a : ℚ) * fpProjQForm B a q haq x := by
  let C := padRows (insertBasis B ⟨a,by omega⟩ (blockCoeff a q x))
  have he : gsSqQ C a (by omega) = fpProjQForm B a q haq x := insertBasis_projected_norm B x haq (by omega)
  rw [compressedPrefix_eq_prod _ (by omega) (fun t ht => by
    by_cases h : t < a
    · rw [inserted_earlier_gso B _ _ h]; exact (bStar_props B hdet t (by omega)).2.1
    · have h' : t=a := by omega
      subst t; exact he.symm ▸ hx),Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  rw [he,dep_bD_eq_prod_gsSqQ_all B (by omega)]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  exact inserted_earlier_gso B _ _ t.isLt

#print axioms inserted_prefix_new
#print axioms insertBasis_cut_eq
end HermiteSVP.FP
