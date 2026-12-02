import RiscvCandidate.MainSwapPivot

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Section | basis | coefficients deriving DecidableEq
inductive Stage | save | first | second deriving DecidableEq

def offset : Section → Nat | .basis => 0 | .coefficients => 64
def startIndex : Section → Nat | .basis => 361 | .coefficients => 390
def blockOffset : Stage → Nat | .save => 0 | .first => 7 | .second => 18
def callIndex (region : Section) (stage : Stage) : Nat :=
  startIndex region + blockOffset stage
def baseImmediate : Section → BitVec 20 | .basis => 256 | .coefficients => 320
def jumpImmediate : Section → Stage → BitVec 21
  | .basis, .save => 612 | .basis, .first => 568 | .basis, .second => 540
  | .coefficients, .save => 496 | .coefficients, .first => 452
  | .coefficients, .second => 424

def instructions (region : Section) (stage : Stage) : List Instr :=
  match stage with
  | .save =>
    [.LUI .x10 521, .SLLI .x11 .x19 3, .ADD .x11 .x11 .x21, .SLLI .x11 .x11 12,
     .LUI .x15 (baseImmediate region), .ADD .x11 .x11 .x15,
     .JAL .x1 (jumpImmediate region stage)]
  | .first =>
    [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x21, .SLLI .x10 .x10 12,
     .LUI .x15 (baseImmediate region), .ADD .x10 .x10 .x15,
     .SLLI .x11 .x20 3, .ADD .x11 .x11 .x21, .SLLI .x11 .x11 12,
     .LUI .x15 (baseImmediate region), .ADD .x11 .x11 .x15,
     .JAL .x1 (jumpImmediate region stage)]
  | .second =>
    [.SLLI .x10 .x20 3, .ADD .x10 .x10 .x21, .SLLI .x10 .x10 12,
     .LUI .x15 (baseImmediate region), .ADD .x10 .x10 .x15, .LUI .x11 521,
     .JAL .x1 (jumpImmediate region stage)]

def callEnd (region : Section) (stage : Stage) (state : State) : State :=
  (instructions region stage).foldl execInstrBr state
def returnIndex (region : Section) (stage : Stage) : Nat :=
  callIndex region stage + (instructions region stage).length
def rowSlot (region : Section) (row column : Nat) : Nat := offset region + 8*row+column
def destination (region : Section) (stage : Stage) (k j : Nat) : Nat :=
  match stage with
  | .save => 265 | .first => rowSlot region k j | .second => rowSlot region (k-1) j
def source (region : Section) (stage : Stage) (k j : Nat) : Nat :=
  match stage with
  | .save => rowSlot region k j | .first => rowSlot region (k-1) j | .second => 265

/-- Magnitude exponent of every coordinate moved by the row exchange. -/
def cellBits : Section → Nat | .basis => 19 | .coefficients => 210

theorem run_setup (region : Section) (stage : Stage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4*callIndex region stage)) :
    Runs Program.image state (callEnd region stage state)
      (instructions region stage).length (instructions region stage).length := by
  apply run_path (instructions region stage)
    ((List.range (instructions region stage).length).map (callIndex region stage + ·))
    state (by simp)
  · intro i; cases region <;> cases stage <;> fin_cases i <;> rfl
  · intro i; cases region <;> cases stage <;> fin_cases i <;>
      simp [instructions,callIndex,startIndex,blockOffset,execInstrBr,pc_set,pc]
  · intro i; cases region <;> cases stage <;> fin_cases i <;>
      simp [instructions,callIndex,startIndex,blockOffset]
  · intro i; cases region <;> cases stage <;> fin_cases i <;> rfl
  · intro i; cases region <;> cases stage <;> fin_cases i <;> rfl

theorem callEnd_control (region : Section) (stage : Stage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4*callIndex region stage)) :
    (callEnd region stage state).pc = BitVec.ofNat 64 (4096+4*520) ∧
    (callEnd region stage state).getReg .x1 =
      BitVec.ofNat 64 (4096+4*returnIndex region stage) := by
  cases region <;> cases stage <;>
    simp [callEnd,instructions,callIndex,startIndex,blockOffset,baseImmediate,jumpImmediate,
      returnIndex,execInstrBr,reg_pc,reg_set,pc_set,signExtend21,pc]

theorem callEnd_effect (region : Section) (stage : Stage) (state : State) :
    WorkEffect state (callEnd region stage state) [] := by
  apply WorkEffect.of_memory
  · intro reg saved
    cases region <;> cases stage <;>
      simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil,
        execInstrBr,reg_pc,reg_set]
    all_goals rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro address; cases region <;> cases stage <;> rfl

theorem basis_calc (k j : Nat) :
    (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 j) <<< 12) + 1048576#64 =
      workSlot (8*k+j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 k * BitVec.ofNat 64 8 + BitVec.ofNat 64 j) *
    BitVec.ofNat 64 4096 + BitVec.ofNat 64 1048576 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  ring

theorem basis_calc_flat (k j : Nat) :
    (BitVec.ofNat 64 k <<< 15) + (BitVec.ofNat 64 j <<< 12) + 1048576#64 =
      workSlot (8*k+j) := by simpa using basis_calc k j

theorem callEnd_arguments (region : Section) (stage : Stage) (state : State) (k j : Nat)
    (index : state.getReg .x19 = BitVec.ofNat 64 k)
    (previous : state.getReg .x20 = BitVec.ofNat 64 (k-1))
    (column : state.getReg .x21 = BitVec.ofNat 64 j) :
    (callEnd region stage state).getReg .x10 = workSlot (destination region stage k j) ∧
    (callEnd region stage state).getReg .x11 = workSlot (source region stage k j) := by
  cases region <;> cases stage <;>
    simp [callEnd,instructions,baseImmediate,destination,source,rowSlot,offset,execInstrBr,
      reg_pc,reg_set,index,previous,column,basis_calc,MainLovasz.coefficient_calc]
  all_goals simp [basis_calc_flat,MainLovasz.coefficient_calc_flat,workSlot,indexedSlot,Program.basisBase]

theorem return_aligned (region : Section) (stage : Stage) :
    BitVec.ofNat 64 (4096+4*returnIndex region stage) &&& ~~~(1 : Word) =
      BitVec.ofNat 64 (4096+4*returnIndex region stage) := by
  cases region <;> cases stage <;> rfl

structure Control (state : State) (n k j : Nat) : Prop extends MainLovasz.Control state k where
  dimension : state.getReg .x18 = BitVec.ofNat 64 n
  column : state.getReg .x21 = BitVec.ofNat 64 j

theorem Control.after {start finish : State} {n k j : Nat} (control : Control start n k j)
    (main : MainPreserved start finish) : Control finish n k j := by
  refine ⟨control.toControl.after main,?_,?_⟩
  · rw [main .x18 (by simp [MainRegister]),control.dimension]
  · rw [main .x21 (by simp [MainRegister]),control.column]

structure CallResult (start finish : State) (region : Section) (stage : Stage)
    (k j : Nat) (value : Int) : Prop where
  stored : StoresInt finish (workSlot (destination region stage k j)) value
  pc : finish.pc = BitVec.ofNat 64 (4096+4*returnIndex region stage)
  effect : WorkEffect start finish [destination region stage k j]

theorem run_copyCall (region : Section) (stage : Stage) (state : State) (n k j : Nat)
    (value : Int) (positive : 0<k) (bound : k<8) (columnBound : j<8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*callIndex region stage))
    (control : Control state n k j)
    (stored : StoresInt state (workSlot (source region stage k j)) value)
    (valueBound : value.natAbs ≤ 2^cellBits region) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ (instructions region stage).length + copyCallBudget (cellBits region) ∧
      CallResult state finish region stage k j value := by
  have indices : destination region stage k j < 288 ∧ source region stage k j < 288 ∧
      source region stage k j ≠ destination region stage k j ∧
      (instructions region stage).length ≤ 11 := by
    cases region <;> cases stage <;> simp [destination,source,rowSlot,offset,instructions] <;> omega
  have fields := callEnd_control region stage state pc
  have args := callEnd_arguments region stage state k j control.index control.previous control.column
  have prepare := callEnd_effect region stage state
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workCopyBounded (callEnd region stage state) (destination region stage k j)
      (source region stage k j) value (cellBits region) fields.1 args.1 args.2
      (prepare.frame _ indices.2.1 (by simp) stored) indices.1 indices.2.1 indices.2.2.1
      valueBound (control.after prepare.main).stack
  refine ⟨finish,(instructions region stage).length+steps,(run_setup region stage state pc).thenDo run,
    by omega,⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2]
    exact return_aligned region stage
  · simpa using prepare.trans result.effect

end HermiteSVP.RiscvCandidate.MainSwapRows
