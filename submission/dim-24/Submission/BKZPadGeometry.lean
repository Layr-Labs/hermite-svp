import Submission.BKZRectRoutine
import Submission.BKZDepInsertGSO
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

def extendRows {k : Nat} (B : Fin k → Fin k → Int) : Fin (k+1) → Fin k → Int :=
  fun i j => if h : i.val < k then B ⟨i.val,h⟩ j else 0

def padBasis {k : Nat} (B : Fin k → Fin k → Int) : Fin (k+1) → Fin (k+1) → Int :=
  padRows (extendRows B)

def padQ {k : Nat} (v : Fin k → ℚ) : Fin (k+1) → ℚ :=
  fun i => if h : i.val < k then v ⟨i.val,h⟩ else 0

theorem padQ_dot {k : Nat} (v w : Fin k → ℚ) : gsDot (padQ v) (padQ w) = gsDot v w := by
  simp [gsDot,Fin.sum_univ_castSucc,padQ]

/-- Restricting the first k rows and columns does not change any GSO
calculation on them, even if the padded matrix is singular. -/
theorem bStar_pad_prefix {k : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hC : ∀ i : Fin k, C i.castSucc = padRows (extendRows B) i.castSucc)
    (j : Nat) (hj : j < k) : bStar C j (by omega) = padQ (bStar B j hj) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hrow : (fun r => (C ⟨j,by omega⟩ r : ℚ)) = padQ (fun r => (B ⟨j,hj⟩ r : ℚ)) := by
      funext r
      rw [show (⟨j,by omega⟩ : Fin (k+1)) = (⟨j,hj⟩ : Fin k).castSucc from rfl, hC]
      by_cases h : r.val < k <;> simp [padRows,extendRows,padQ,hj,h]
    funext r
    rw [bStar]
    simp only
    simp_rw [show ∀ l : Fin j, bStar C l.val (by omega) = padQ (bStar B l.val (by omega)) from fun l => ih l.val l.isLt (by omega)]
    rw [congrFun hrow r,hrow]
    simp only [padQ_dot]
    by_cases hr : r.val < k
    · simp only [padQ,hr,dite_true]
      rw [bStar]
    · simp [padQ,hr]

theorem gsSqQ_pad_prefix {k : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hC : ∀ i : Fin k, C i.castSucc = padBasis B i.castSucc)
    (j : Nat) (hj : j < k) : gsSqQ C j (by omega) = gsSqQ B j hj := by
  unfold gsSqQ
  rw [bStar_pad_prefix B C hC j hj,padQ_dot]

theorem gsMuQ_pad_prefix {k : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hC : ∀ i : Fin k, C i.castSucc = padBasis B i.castSucc)
    (i j : Nat) (hi : i < k) (hj : j < k) :
    gsMuQ C i j (by omega) (by omega) = gsMuQ B i j hi hj := by
  have hrow : (fun r => (C ⟨i,by omega⟩ r : ℚ)) = padQ (fun r => (B ⟨i,hi⟩ r : ℚ)) := by
    funext r
    rw [show (⟨i,by omega⟩ : Fin (k+1)) = (⟨i,hi⟩ : Fin k).castSucc from rfl,hC]
    by_cases h : r.val < k <;> simp [padBasis,padRows,extendRows,padQ,hi,h]
  unfold gsMuQ
  rw [hrow,bStar_pad_prefix B C hC j hj,padQ_dot,padQ_dot]

theorem rowSqQ_pad_prefix {k : Nat} (B : Fin k → Fin k → Int) (C : Fin (k+1) → Fin (k+1) → Int)
    (hC : ∀ i : Fin k, C i.castSucc = padBasis B i.castSucc)
    (i : Nat) (hi : i < k) : rowSqQ C i (by omega) = rowSqQ B i hi := by
  rw [rowSqQ_eq_sum,rowSqQ_eq_sum,Fin.sum_univ_castSucc]
  rw [show (⟨i,by omega⟩ : Fin (k+1)) = (⟨i,hi⟩ : Fin k).castSucc from rfl,hC]
  simp [padBasis,padRows,extendRows,hi]

/-- The last padded row contributes no GSO square. -/
theorem padBasis_last_gso {k : Nat} (B : Fin k → Fin k → Int) : gsSqQ (padBasis B) k (by omega) = 0 := by
  have hrow : padBasis B ⟨k,by omega⟩ = 0 := by
    funext r
    simp [padBasis,padRows,extendRows]
  have hstar : bStar (padBasis B) k (by omega) = 0 := by
    funext r
    rw [bStar]
    simp [hrow,gsDot]
  simp [gsSqQ,hstar,gsDot]

#print axioms gsSqQ_pad_prefix
#print axioms gsMuQ_pad_prefix
#print axioms rowSqQ_pad_prefix
#print axioms padBasis_last_gso
end HermiteSVP.FP
