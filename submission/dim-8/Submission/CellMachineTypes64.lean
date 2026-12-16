import Submission.CellMachineSetup64
import Submission.CellPlan64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellIndex64

inductive Call where
  | small (target : Operand) (value : Nat)
  | copy (target source : Operand)
  | mul (target left right : Operand)
  | add (target left right : Operand)
  | sub (target left right : Operand)
  | floor (target left right : Operand)
  | abs (target : Operand)

def Call.target : Call → Operand
  | .small target _ | .copy target _ | .mul target _ _ | .add target _ _
  | .sub target _ _ | .floor target _ _ | .abs target => target

def Call.setups : Call → List Setup
  | .small target value => [.pointer target .destination,.small value]
  | .copy target source => [.pointer source .left,.pointer target .destination]
  | .mul target left right | .add target left right | .sub target left right =>
      [.pointer left .left,.pointer right .right,.pointer target .destination]
  | .floor target left right =>
      [.pointer left .left,.pointer right .right,.pointer target .destination,.workspace]
  | .abs target => [.pointer target .destination]

def Call.block (call : Call) : List Instr := setupBlock call.setups
def Call.prepared (call : Call) (s : State) : State := setupState call.setups s
def Call.steps (call : Call) : Nat := call.block.length
def Call.cycles (call : Call) : Nat := setupCycles call.setups

def Call.concrete (call : Call) (s : State) : CellPlan64.Call := match call with
  | .small target value => .small (target.cell s) value
  | .copy target source => .copy (target.cell s) (source.cell s)
  | .mul target left right => .mul (target.cell s) (left.cell s) (right.cell s)
  | .add target left right => .add (target.cell s) (left.cell s) (right.cell s)
  | .sub target left right => .sub (target.cell s) (left.cell s) (right.cell s)
  | .floor target left right => .floor (target.cell s) (left.cell s) (right.cell s)
  | .abs target => .abs (target.cell s)

end HermiteSVP.Lll.CellMachineCall64
