import TuringCandidate.Final
import TuringCandidate.MainLoop

/-!
# `MachineSpec` for the delivered program

The instance of `machine_runs` at `vmProgram`: the three microprogram
statements give the `MachineSpec` that `certificate_of` asks for.
-/

namespace HermiteSVP.Candidate

open MainLoop

open HermiteSVP

theorem machineSpec_of (I : VState → Prop) (hI0 : ∀ inp, I (vinit inp))
    (hIstep : ∀ s s', I s → vstep vmProgram s = some s' → I s')
    (hinit : InitSpec vmProgram) (hcycle : CycleSpecI vmProgram I)
    (hhalt : HaltSpec vmProgram) : MachineSpec :=
  machine_runs vmProgram I hI0 hIstep hinit hcycle hhalt

-- #print axioms machineSpec_of

end HermiteSVP.Candidate
