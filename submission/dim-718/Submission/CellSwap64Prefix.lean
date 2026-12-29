import Submission.CellSwap64Prepare
import Submission.CellSwap64Coordinates

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

def beforeTails (heap : Heap) (n k : Nat) : Heap :=
  coordinates (coordinates (prepare heap k) .basis k n) .nu k (k-1)

theorem beforeTails_saved (heap : Heap) (n k i : Nat) (inside : i<4) :
    beforeTails heap n k (saved i)=oldOperand heap k i := by
  rw [beforeTails,coordinates_frame _ .nu k (k-1) (saved i) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),
    coordinates_frame _ .basis k n (saved i) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),prepare_saved heap k i inside]

theorem beforeTails_newDeterminant (heap : Heap) (n k : Nat) :
    beforeTails heap n k (saved 4)=newDeterminant heap k := by
  rw [beforeTails,coordinates_frame _ .nu k (k-1) (saved 4) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),
    coordinates_frame _ .basis k n (saved 4) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),prepare_determinant]

theorem beforeTails_determinant (heap : Heap) (n k i : Nat) :
    beforeTails heap n k (determinant i)=heap (determinant i) := by
  rw [beforeTails,coordinates_frame _ .nu k (k-1) (determinant i) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),
    coordinates_frame _ .basis k n (determinant i) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),
    prepare_frame heap k (determinant i) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate])]

theorem beforeTails_basis (heap : Heap) (n k i j : Nat) (positive : 0<k) (small : n≤1024) (inside : j<n) :
    beforeTails heap n k (basis i j)=
      if i=k-1 then heap (basis k j) else if i=k then heap (basis (k-1) j) else heap (basis i j) := by
  rw [beforeTails,coordinates_frame _ .nu k (k-1) (basis i j) (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate])]
  change coordinates (prepare heap k) .basis k n (coordinate .basis i j)=_
  rw [coordinates_value _ .basis k n i j positive (by simp [saved, determinant, basis, coordinate]) small (by omega)]
  simp only [inside,true_and]
  have prepared (r c : Nat) : prepare heap k (coordinate .basis r c)=heap (coordinate .basis r c) :=
    prepare_frame heap k _ (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate])
  simp only [prepared]
  rfl

theorem beforeTails_nu (heap : Heap) (n k i j : Nat) (positive : 0<k) (small : k≤1024) (column : j<1024) :
    beforeTails heap n k (nu i j)=
      if j<k-1 ∧ i=k-1 then heap (nu k j)
      else if j<k-1 ∧ i=k then heap (nu (k-1) j) else heap (nu i j) := by
  unfold beforeTails
  change coordinates _ .nu k (k-1) (coordinate .nu i j)=_
  rw [coordinates_value _ .nu k (k-1) i j positive (by simp [saved, determinant, basis, coordinate]) (by omega) column]
  have earlier (r c : Nat) :
      coordinates (prepare heap k) .basis k n (coordinate .nu r c)=heap (coordinate .nu r c) := by
    rw [coordinates_frame _ .basis k n _ (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate]),
      prepare_frame heap k _ (by simp [saved, determinant, basis, coordinate]) (by simp [saved, determinant, basis, coordinate])]
  simp only [earlier]
  rfl

theorem beforeTails_nu_above (heap : Heap) (n k i j : Nat)
    (positive : 0<k) (small : k≤1024) (column : j<1024) (above : k < i) :
    beforeTails heap n k (nu i j)=heap (nu i j) := by
  rw [beforeTails_nu heap n k i j positive small column]
  simp only [show i≠k-1 by omega,show i≠k by omega,and_false,ite_false]

end HermiteSVP.Lll.CellSwap64
