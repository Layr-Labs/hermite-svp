import Submission.CellSwap64Plan

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

def oldOperand (heap : Heap) (k : Nat) : Nat → Int
  | 0 => heap (determinant (k-1))
  | 1 => heap (determinant k)
  | 2 => heap (determinant (k+1))
  | 3 => heap (nu k (k-1))
  | _ => 0
def newDeterminant (heap : Heap) (k : Nat) : Int :=
  (heap (determinant (k+1))*heap (determinant (k-1))+heap (nu k (k-1))^2)/heap (determinant k)

theorem prepare_saved (heap : Heap) (k i : Nat) (inside : i<4) :
    prepare heap k (saved i)=oldOperand heap k i := by
  interval_cases i <;>
    simp [prepare,prepareCalls,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
      oldOperand,saved,wide,determinant,nu]

theorem prepare_determinant (heap : Heap) (k : Nat) : prepare heap k (saved 4)=newDeterminant heap k := by
  simp [prepare,prepareCalls,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
    newDeterminant,saved,wide,determinant,nu,pow_two]

theorem prepare_frame (heap : Heap) (k : Nat) (cell : Cell)
    (notSaved : cell.kind≠.saved) (notWide : cell.kind≠.wide) : prepare heap k cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [prepareCalls,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals intro equal
  all_goals have kinds := congrArg Cell.kind equal
  all_goals first | exact notSaved kinds | exact notWide kinds

end HermiteSVP.Lll.CellSwap64
