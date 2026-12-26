import Submission.CellReduction64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellReductionRow64
open CellHeap64 CellPlan64 CellStaging64

def columns (heap : Heap) (n count : Nat) : Heap :=
  Fin.foldr count (fun j current => CellReduction64.reducedColumn current n j.val) heap
def phase (heap : Heap) (n k : Nat) : Heap := commit (columns (stage heap k n) n k) k n

theorem columns_zero (heap : Heap) (n : Nat) : columns heap n 0=heap := rfl
theorem columns_succ (heap : Heap) (n count : Nat) :
    columns heap n (count+1)=columns (CellReduction64.reducedColumn heap n count) n count := by
  unfold columns
  rw [Fin.foldr_succ_last]
  rfl

theorem columns_native {n : Nat} (heap : Heap) (state : Core.State n n) (k : Fin n) (count : Nat)
    (view : Controller64.NativeView (activeProject heap k.val) state) (inside : count≤k.val) :
    Controller64.NativeView (activeProject (columns heap n count) k.val)
      (Fin.foldr count (fun j current => current.sizeReduceColumn
        ⟨j.val,by omega⟩ k (by change j.val<k.val;omega)) state) := by
  induction count generalizing heap state with
  | zero => exact view
  | succ count ih =>
    rw [columns_succ,Fin.foldr_succ_last]
    apply ih _ _
    · exact CellReduction64.reducedColumn_native heap state ⟨count,by omega⟩ k view (by change count<k.val;omega)
    · omega

theorem phase_native {n : Nat} (heap : Heap) (state : Core.State n n) (k : Fin n) (small : n≤1024)
    (view : Controller64.NativeView (project heap) state) :
    Controller64.NativeView (project (phase heap n k.val)) (state.sizeReduce k.val) := by
  have staged := stage_native heap k.val state view
  have reduced := columns_native (stage heap k.val n) state k k.val staged (Nat.le_refl _)
  have committed := commit_native (columns (stage heap k.val n) n k.val) k.val small _ reduced
  simpa only [phase,Hex.Internal.LLLState.sizeReduce,dite_eq_left k.isLt] using committed

end HermiteSVP.Lll.CellReductionRow64
