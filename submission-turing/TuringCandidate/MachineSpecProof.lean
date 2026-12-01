import TuringCandidate.MachineProof
import TuringCandidate.StepArith

/-!
# `MachineSpec`

The microprogram simulates every halting run of the delivered register
program within cubic time.
-/

namespace HermiteSVP.Candidate

theorem machineSpec : MachineSpec :=
  machineSpec_of_arith (stepSpec_add vmProgram argsOK_vmProgram)
    (stepSpec_sub vmProgram argsOK_vmProgram)

end HermiteSVP.Candidate
