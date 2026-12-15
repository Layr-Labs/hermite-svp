import Submission.ControllerPlan

/-! Algebraic closed forms of the finite LLL machine-call schedules.
These statements retain an arbitrary integer heap; no sampled inputs occur. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.ControllerPlan

def Relevant (n : Nat) : Cell → Prop
  | .basis i j => i < n ∧ j < n
  | .nu i j => i < n ∧ j < i
  | .determinant i => i ≤ n
  | _ => False

def reduceGuard (heap : Heap) (k j : Nat) : Bool :=
  decide (|heap (.determinant (j+1))| < |heap (.nu k j)+heap (.nu k j)|)

def quotient (heap : Heap) (k j : Nat) : Int :=
  Int.fdiv (heap (.nu k j)+heap (.nu k j)+heap (.determinant (j+1)))
    (heap (.determinant (j+1))+heap (.determinant (j+1)))

def reducedHeap (heap : Heap) (n k j : Nat) : Heap := fun cell =>
  let r := quotient heap k j
  match cell with
  | .basis i l => if i=k ∧ l < n then heap cell-r*heap (.basis j l) else heap cell
  | .nu i l => if i=k then
      if l < j then heap cell-r*heap (.nu j l)
      else if l=j then heap cell-r*heap (.determinant (j+1)) else heap cell
    else heap cell
  | _ => heap cell

def reducedColumn (heap : Heap) (n k j : Nat) : Heap :=
  if reduceGuard heap k j then reducedHeap heap n k j else heap

def column210 : Column := row21.columns[0]
theorem column210_value (heap : Heap) (cell : Cell) (relevant : Relevant 2 cell) :
    (column210.run heap) cell=reducedColumn heap 2 1 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column210,row21,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column210,row21,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column210,row21,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column310 : Column := row31.columns[0]
theorem column310_value (heap : Heap) (cell : Cell) (relevant : Relevant 3 cell) :
    (column310.run heap) cell=reducedColumn heap 3 1 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column310,row31,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column310,row31,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column310,row31,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column321 : Column := row32.columns[0]
theorem column321_value (heap : Heap) (cell : Cell) (relevant : Relevant 3 cell) :
    (column321.run heap) cell=reducedColumn heap 3 2 1 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column321,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column321,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column321,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column320 : Column := row32.columns[1]
theorem column320_value (heap : Heap) (cell : Cell) (relevant : Relevant 3 cell) :
    (column320.run heap) cell=reducedColumn heap 3 2 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column320,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column320,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column320,row32,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column410 : Column := row41.columns[0]
theorem column410_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column410.run heap) cell=reducedColumn heap 4 1 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column410,row41,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column410,row41,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column410,row41,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column421 : Column := row42.columns[0]
theorem column421_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column421.run heap) cell=reducedColumn heap 4 2 1 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column421,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column421,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column421,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column420 : Column := row42.columns[1]
theorem column420_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column420.run heap) cell=reducedColumn heap 4 2 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column420,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column420,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column420,row42,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column432 : Column := row43.columns[0]
theorem column432_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column432.run heap) cell=reducedColumn heap 4 3 2 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column432,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column432,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column432,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column431 : Column := row43.columns[1]
theorem column431_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column431.run heap) cell=reducedColumn heap 4 3 1 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column431,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column431,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column431,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

def column430 : Column := row43.columns[2]
theorem column430_value (heap : Heap) (cell : Cell) (relevant : Relevant 4 cell) :
    (column430.run heap) cell=reducedColumn heap 4 3 0 cell := by
  simp only [reducedColumn,ite_apply]
  cases cell with
  | basis i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column430,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | nu i l =>
    simp only [Relevant] at relevant
    obtain ⟨hi,hl⟩ := relevant
    interval_cases i <;> interval_cases l <;>
      simp [column430,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | determinant i =>
    simp only [Relevant] at relevant
    interval_cases i <;> simp [column430,row43,Column.run, Condition.eval, executeCalls, executeCall, Call.result, Function.update_apply, ite_apply, reducedColumn, reducedHeap, reduceGuard, quotient]
  | wide i | small i | scalar i => simp [Relevant] at relevant

end HermiteSVP.Lll.ControllerPlan
