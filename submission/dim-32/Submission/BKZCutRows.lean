import Submission.BKZDepDeleteGSO
import Submission.BKZDepGSO
import Submission.BKZDependentRank
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0

/-- Keep only the first n generators, padding the remaining rows with
zeros. This allows tracking an *integer* active row lattice while a
stale duplicate remains in the physical allocation. -/
def cutRows {k : Nat} (B : Fin k → Fin k → Int) (n : Nat) : Fin k → Fin k → Int :=
  fun i => if i.val < n then B i else 0

theorem cutRows_update {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Fin k} (hji : j.val < i.val) (q : Int) (n : Nat) :
    SameRowLat (cutRows (rowUpdate B i j q) n) (cutRows B n) := by
  by_cases hi : i.val < n
  · have hj : j.val < n := by omega
    have he : cutRows (rowUpdate B i j q) n = rowUpdate (cutRows B n) i j q := by
      funext a r
      by_cases ha : a = i
      · subst a; simp [cutRows,rowUpdate,hi,hj]
      · by_cases hn : a.val < n <;> simp [cutRows,rowUpdate,ha,hn]
    rw [he]
    exact (sameRowLat_rowUpdate (cutRows B n) (Fin.ne_of_val_ne (by omega)) q).symm
  · have he : cutRows (rowUpdate B i j q) n = cutRows B n := by
      funext a r
      by_cases ha : a.val < n
      · have hne : a ≠ i := by intro h; rw [h] at ha; contradiction
        simp [cutRows,rowUpdate,ha,hne]
      · simp [cutRows,ha]
    rw [he]; exact sameRowLat_refl _

theorem cutRows_swap {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Fin k} {n : Nat} (hi : i.val < n) (hj : j.val < n) :
    SameRowLat (cutRows (rowSwap B i j) n) (cutRows B n) := by
  have he : cutRows (rowSwap B i j) n = rowSwap (cutRows B n) i j := by
    funext a r
    by_cases hai : a = i
    · subst a; simp [cutRows,rowSwap,hi,hj]
    · by_cases haj : a = j
      · subst a; simp [cutRows,rowSwap,hi,hj]
      · by_cases hn : a.val < n <;> simp [cutRows,rowSwap,Equiv.swap_apply_of_ne_of_ne hai haj,hn]
  rw [he]; exact (sameRowLat_rowSwap (cutRows B n) i j).symm

/-- Removing the identified zero row and cutting away the stale final
duplicate gives exactly the lattice of the enlarged matrix. -/
theorem cutRows_delete_full {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    {i : Nat} (hi : i < k+1) (hz : B ⟨i,hi⟩ = 0) :
    SameRowLat (cutRows (depDeleteRow B i) k) B := by
  constructor
  · intro j
    by_cases hji : j.val = i
    · have he : j = ⟨i,hi⟩ := Fin.ext hji
      refine ⟨fun _ => 0, fun r => ?_⟩
      simp [he,hz]
    · by_cases hjlt : j.val < i
      · have hjk : j.val < k := by omega
        have hno : ¬(i ≤ j.val ∧ j.val+1 < k+1) := by omega
        refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
        simp [cutRows,depDeleteRow,hjk,hno,show ¬i ≤ j.val by omega]
      · let j' : Fin (k+1) := ⟨j.val-1,by omega⟩
        have hyes : i ≤ j'.val ∧ j'.val+1 < k+1 := by dsimp [j']; omega
        have hjk : j'.val < k := by dsimp [j']; omega
        have he : (⟨j'.val+1,hyes.2⟩ : Fin (k+1)) = j := by apply Fin.ext; dsimp [j']; omega
        refine ⟨fun t => if t=j' then 1 else 0, fun r => ?_⟩
        have hs : ∑ t : Fin (k+1), (if t=j' then 1 else 0) * cutRows (depDeleteRow B i) k t r = cutRows (depDeleteRow B i) k j' r := by simp
        rw [hs]
        simp only [cutRows,if_pos hjk,depDeleteRow,dif_pos hyes,he]
  · intro j
    by_cases hjk : j.val < k
    · by_cases hj : i ≤ j.val ∧ j.val+1 < k+1
      · refine ⟨fun t => if t=⟨j.val+1,hj.2⟩ then 1 else 0, fun r => ?_⟩
        simp [cutRows,depDeleteRow,hjk,hj.1]
      · refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
        have hn : ¬i ≤ j.val := by omega
        simp [cutRows,depDeleteRow,hjk,hn]
    · exact ⟨fun _ => 0,fun r => by simp [cutRows,hjk]⟩

#print axioms cutRows_update
#print axioms cutRows_swap
#print axioms cutRows_delete_full
end HermiteSVP.FP
