import Submission.CellReductionSafetyNative64
import Submission.CellStageSafety64
import Submission.CellReductionRow64
import Submission.CellRealizedDigits64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellPhaseSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellReductionSafety64 CellOperationSafety64 CellReductionRow64 LLLBounds
open CellSafety64 (Digits)

def columnsCalls (values : Heap) (n : Nat) : Nat → List Call
  | 0 => []
  | count+1 => selectedCalls values n count ++ columnsCalls (reducedColumn values n count) n count

theorem columnsCalls_state (values : Heap) (n count : Nat) :
    executeCalls (columnsCalls values n count) values=columns values n count := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih => rw [columnsCalls,executeCalls_append,selectedCalls_state,ih,columns_succ]

theorem column_gram {n : Nat} (state : Core.State n n) (j k : Fin n) (before : j.val < k.val)
    (gram : TargetBounds.GramGrowth n (dAt state)) :
    TargetBounds.GramGrowth n (dAt (state.sizeReduceColumn j k before)) := by
  have same : dAt (state.sizeReduceColumn j k before)=dAt state := by
    funext i
    simp only [dAt]
    split <;> simp only [column_D]
  rw [same];exact gram

theorem column_phase {n steps : Nat} (state : Core.State n n) (j k : Fin n) (before : j.val < k.val)
    (phase : TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 steps) state) :
    TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 (steps+1)) (state.sizeReduceColumn j k before) := by
  have next := phase.column (TargetOperandBounds.stageLimit16_positive steps) j before
  have limit : TargetOperandBounds.stageLimit16 (steps+1)=2*TargetOperandBounds.stageLimit16 steps := by
    simp only [TargetOperandBounds.stageLimit16,pow_succ];ring
  rw [limit];exact next

theorem columns_safe {n : Nat} (values : Heap) (state : Core.State n n) (k : Fin n)
    (count steps : Nat) (small : n ≤ 16) (inside : count ≤ k.val) (budget : steps+count ≤ 15)
    (view : Controller64.NativeView (activeProject values k.val) state)
    (phase : TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 steps) state)
    (gram : TargetBounds.GramGrowth n (dAt state)) : AllSafeEff (columnsCalls values n count) values := by
  induction count generalizing values state steps with
  | zero => trivial
  | succ count ih =>
    let j : Fin n := ⟨count,by omega⟩
    have before : j.val < k.val := by change count < k.val;omega
    rw [columnsCalls,allSafeEff_append,selectedCalls_state]
    refine ⟨CellReductionSafetyNative64.column_safe small (by omega) view phase gram j before,?_⟩
    exact ih _ _ (steps+1) (by omega) (by omega)
      (reducedColumn_native values state j k view before) (column_phase state j k before phase)
      (column_gram state j k before gram)

theorem column_upper (values : Heap) (n j l : Nat) (above : j < l) :
    reducedColumn values n j (activeNu l)=values (activeNu l) := by
  unfold reducedColumn
  split_ifs
  · rw [takenPlan,executeCalls_append,update_nu]
    simp only [show ¬l<j by omega,show l≠j by omega,ite_false]
    exact prepared_frame values j (activeNu l) (by simp [activeNu]) (by simp [activeNu,quotient])
  · exact guard_frame values j (activeNu l) (by simp [activeNu])

theorem columns_upper (values : Heap) (n count l : Nat) (above : count ≤ l) :
    columns values n count (activeNu l)=values (activeNu l) := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih => rw [columns_succ,ih _ (by omega),column_upper values n count l (by omega)]

def phaseCalls (values : Heap) (n k : Nat) : List Call :=
  stageCalls k n ++ columnsCalls (stage values k n) n k ++ commitCalls k n

theorem phaseCalls_state (values : Heap) (n k : Nat) :
    executeCalls (phaseCalls values n k) values=phase values n k := by
  simp only [phaseCalls,executeCalls_append,columnsCalls_state,phase,stage,commit]

end HermiteSVP.Lll.CellPhaseSafety64
