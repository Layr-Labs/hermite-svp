import TuringCandidate.StepMem
import TuringCandidate.StepInsym
import TuringCandidate.StepJump
import TuringCandidate.Init
import TuringCandidate.Cycle
import TuringCandidate.MainLoopProg

/-!
# The interpreter simulates the register machine

The per-opcode results are combined into one cycle statement, for states
satisfying the two invariants every real run has (`RetOK`: an active call's
return address points just after a `call`; `LogOK`: logged region numbers are
below 81), and then into `MachineSpec` for the delivered program.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- The invariant of register-machine states carried along a run. -/
def RunInv (prog : List Instr) (s : VState) : Prop := RetOK prog s ∧ LogOK s

theorem runInv_vinit (prog : List Instr) (inp : List Bool) : RunInv prog (vinit inp) :=
  ⟨retOK_vinit prog inp, logOK_vinit inp⟩

theorem RunInv.step {prog : List Instr} (hargs : ArgsOK prog) {s s' : VState}
    (h : RunInv prog s) (hs : vstep prog s = some s') : RunInv prog s' :=
  ⟨h.1.step hs, h.2.step hargs hs⟩

/-- One cycle simulates one instruction, for every opcode. The two arithmetic
opcodes are taken as hypotheses here and supplied in `MachineSpecProof`. -/
theorem cycleSpecI_of (prog : List Instr) (hargs : ArgsOK prog)
    (hadd : StepSpecOK prog .add) (hsub : StepSpecOK prog .sub) :
    CycleSpecI prog (RunInv prog) := by
  intro s s' τ P c hinv hr hs
  obtain ⟨hok, hlog⟩ := hinv
  obtain ⟨op, a, hi, hop⟩ := vstep_instr hs
  have hr3 := hr.past_opcode
  have key : ∃ (τ' : Tapes) (t c' : ℕ), MExec (Mc.opCode op.index) (τ.moveBy 0 3) τ' t ∧
      RepAt prog s' τ' P c' 0 ∧ c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c') := by
    cases op
    case load => exact stepSpec_load prog hargs s s' _ P c a hlog hr3 hi hs
    case store => exact stepSpec_store prog hargs s s' _ P c a hr3 hi hs
    case add => exact hadd s s' _ P c a hlog hr3 hi hs
    case sub => exact hsub s s' _ P c a hlog hr3 hi hs
    case get => exact stepSpec_get prog hargs s s' _ P c a hlog hr3 hi hs
    case put => exact stepSpec_put prog hargs s s' _ P c a hlog hr3 hi hs
    case half => exact stepSpec_half prog s s' _ P c a hr3 hi hs
    case one => exact stepSpec_one prog s s' _ P c a hr3 hi hs
    case jz => exact stepSpec_jz prog hargs s s' _ P c a hok hr3 hi hs
    case jneg => exact stepSpec_jneg prog hargs s s' _ P c a hok hr3 hi hs
    case jmpf => exact stepSpec_jmpf prog hargs s s' _ P c a hok hr3 hi hs
    case jmpb => exact stepSpec_jmpb prog hargs s s' _ P c a hok hr3 hi hs
    case label => exact stepSpec_label prog s s' _ P c a hr3 hi hs
    case insym => exact stepSpec_insym prog s s' _ P c a hr3 hi hs
    case outsym => exact stepSpec_outsym prog s s' _ P c a hr3 hi hs
    case halt => exact absurd rfl hop
    case call => exact stepSpec_call prog hargs s s' _ P c a hok hr3 hi hs
    case ret => exact stepSpec_ret prog hargs s s' _ P c a hok hr3 hi hs
  obtain ⟨τ', t, c', he, hr', hc, ht⟩ := key
  obtain ⟨t', he', ht'⟩ := hr.exec_cycle hi
    (fun q hq hpc => absurd hpc (hok.unmarked hs q hq)) he
  exact ⟨τ', t', c', he', hr', hc, by omega⟩

theorem argsOK_vmProgram : ArgsOK vmProgram := by
  unfold ArgsOK
  decide +kernel

theorem three_le_vmProgram : 3 ≤ vmProgram.length := by decide +kernel

/-- `MachineSpec`, given the two arithmetic opcodes. -/
theorem machineSpec_of_arith (hadd : StepSpecOK vmProgram .add)
    (hsub : StepSpecOK vmProgram .sub) : MachineSpec :=
  machineSpec_of (RunInv vmProgram) (runInv_vinit vmProgram)
    (fun _ _ h hs => h.step argsOK_vmProgram hs)
    (initSpec vmProgram three_le_vmProgram)
    (cycleSpecI_of vmProgram argsOK_vmProgram hadd hsub)
    (haltSpec_of vmProgram (haltStepSpec vmProgram))

end HermiteSVP.Candidate
