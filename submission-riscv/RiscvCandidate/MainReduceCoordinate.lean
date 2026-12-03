import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainWorkCalls
import RiscvCandidate.MainReduceBasisFast
import RiscvCandidate.AxpyRun

/-! The actual multiply/subtract/copy update of one row coordinate during
LLL size reduction, for either the basis or the scaled coefficients. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem reduceRowSetup_effect (coefficients : Bool) (stage : ReduceRowStage) (state : State) :
    WorkEffect state (reduceRowSetup coefficients stage state) [] :=
  WorkEffect.of_memory (reduceRowSetup_main coefficients stage state)
    (reduceRowSetup_memory coefficients stage state)

private theorem setupReturn (coefficients : Bool) (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) &&&
      ~~~(1#64) =
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) := by
  cases coefficients <;> cases stage <;> decide

end HermiteSVP.RiscvCandidate.MainExecution
