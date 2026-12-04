import RiscvCandidate.MainSwapRowsLoop

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def entryIndex : Section → Nat | .basis => 360 | .coefficients => 388
def entryInstructions : Section → List Instr
  | .basis => [.ADDI .x21 .x0 0]
  | .coefficients => [.ADDI .x21 .x0 0,.BEQ .x20 .x0 112]
def entryEnd (region : Section) (state : State) : State :=
  (entryInstructions region).foldl execInstrBr state

-- The row exchange now runs through `SwapFast.run_swap` (word 360 jumps to image index 2273).

end HermiteSVP.RiscvCandidate.MainSwapRows
