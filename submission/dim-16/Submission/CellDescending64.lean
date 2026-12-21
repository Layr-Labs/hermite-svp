import Submission.CellPhaseSafety64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellDescending64
open CellHeap64 CellPlan64 CellInitializerSafety64 CellReduction64 CellReductionSafety64 CellPhaseSafety64

/-- Forward machine counter u visits columns k-1 down to zero. -/
def firstColumns (values : Heap) (n k : Nat) : Nat → Heap
  | 0 => values
  | u+1 => reducedColumn (firstColumns values n k u) n (k-u-1)

theorem shift (values : Heap) (n k u : Nat) :
    firstColumns values n (k+1) (u+1)=firstColumns (reducedColumn values n k) n k u := by
  induction u with
  | zero => simp [firstColumns]
  | succ u ih =>
    rw [firstColumns,ih,firstColumns]
    congr 1
    omega

theorem complete (values : Heap) (n k : Nat) : firstColumns values n k k=CellReductionRow64.columns values n k := by
  induction k generalizing values with
  | zero => rfl
  | succ k ih => rw [shift,ih,CellReductionRow64.columns_succ]

theorem remaining_safe (values : Heap) (n k u : Nat) (inside : u ≤ k)
    (safe : AllSafeEff (columnsCalls values n k) values) :
    AllSafeEff (columnsCalls (firstColumns values n k u) n (k-u)) (firstColumns values n k u) := by
  induction u with
  | zero => simpa only [firstColumns,Nat.sub_zero] using safe
  | succ u ih =>
    have before := ih (by omega)
    have count : k-u=(k-u-1)+1 := by omega
    rw [count,columnsCalls,allSafeEff_append,selectedCalls_state] at before
    have next : k-(u+1)=k-u-1 := by omega
    simpa only [firstColumns,next] using before.2

theorem current_safe (values : Heap) (n k u : Nat) (inside : u < k)
    (safe : AllSafeEff (columnsCalls values n k) values) :
    AllSafeEff (selectedCalls (firstColumns values n k u) n (k-u-1)) (firstColumns values n k u) := by
  have before := remaining_safe values n k u (by omega) safe
  have count : k-u=(k-u-1)+1 := by omega
  rw [count,columnsCalls,allSafeEff_append] at before
  exact before.1

end HermiteSVP.Lll.CellDescending64
