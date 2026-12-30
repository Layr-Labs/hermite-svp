import Submission.CellPersistent64
import Submission.Controller64Loop

/-! Finite-fuel correspondence of the physical integer-cell controller with
the pinned native LLL loop. Actual RV instruction execution is connected separately. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellController64
open Hex Hex.Internal Hex.Internal.LLLState CellHeap64 CellPlan64 CellStaging64 LLLBounds

def run (heap : Heap) (n k : Nat) : Nat → Heap × Nat
  | 0 => (heap,k)
  | fuel+1 =>
    if k<n then
      let reduced := CellReductionRow64.phase heap n k
      let measured := CellLovasz64.state reduced k
      if measured (CellReduction64.wide 3)<0 then
        run (CellSwap64.state measured n k) n (max (k-1) 1) fuel
      else run measured n (k+1) fuel
    else (heap,k)

local instance lovaszDecidable {n : Nat} (state : LLLState n n) (k : Fin n) (positive : 0<k.val) :
    Decidable (LLLBounds.Lovasz state k positive) := by
  unfold LLLBounds.Lovasz
  infer_instance

end HermiteSVP.Lll.CellController64
