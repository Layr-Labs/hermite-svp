import RiscvCandidate.MainReducePivotBlocks

/-! The concrete final coefficient update of one size-reduction column. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem pivotReturn (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) &&& ~~~(1#64) =
      BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) := by
  cases stage <;> decide

structure PivotResult (start finish : State) (k j : Nat) (value : Int) : Prop where
  stored : StoresInt finish (coefficientSlot k j) value
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  effect : WorkEffect start finish [259,260,reduceRowWork true k j]

end HermiteSVP.RiscvCandidate.MainExecution
