import Submission.NormalizedCorrectionExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedPrefix
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic
open NormalizedEstimate

def estimated (s : State) : State := remainderState (capState (prepareState s))
def single (s : State) : Bool := (estimated s).getReg .x22==(estimated s).getReg .x2
def branched (s : State) : State := execInstrBr (estimated s) (.BEQ .x22 .x2 68)
def firstCorrection (s : State) : State := NormalizedCorrection.state (branched s) 64
def secondCorrection (s : State) : State := NormalizedCorrection.state (firstCorrection s) 32
def state (s : State) : State :=
  if single s then branched s
  else if NormalizedCorrection.needsCorrection (branched s) then secondCorrection s
  else firstCorrection s
def correctionSteps (s : State) : Nat :=
  if single s then 0 else NormalizedCorrection.steps (branched s)+
    if NormalizedCorrection.needsCorrection (branched s) then NormalizedCorrection.steps (firstCorrection s) else 0
def correctionCycles (s : State) : Nat :=
  if single s then 0 else NormalizedCorrection.cycles (branched s)+
    if NormalizedCorrection.needsCorrection (branched s) then NormalizedCorrection.cycles (firstCorrection s) else 0
def steps (s : State) : Nat := 7+capSteps (prepareState s)+3+1+correctionSteps s
def cycles (s : State) : Nat := 10+capSteps (prepareState s)+4+1+correctionCycles s

theorem estimated_memory (s : State) : (estimated s).mem=s.mem := by
  rw [estimated,remainder_memory,cap_memory,prepare_memory]
theorem estimated_reserved (s : State) (r : Reg)
    (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4 ∧ r≠.x10 ∧ r≠.x26 ∧ r≠.x31) :
    (estimated s).getReg r=s.getReg r := by
  rw [estimated,remainder_reserved _ _ ⟨apart.1,apart.2.2.2.2.1⟩,
    cap_reserved _ _ apart.2.2.2.1,
    prepare_reserved _ _ ⟨apart.1,apart.2.1,apart.2.2.1,apart.2.2.2.1,apart.2.2.2.2.2⟩]
theorem estimated_one (s : State) : (estimated s).getReg .x2=1 := by rfl
theorem single_iff (s : State) : single s=true ↔ s.getReg .x22=1 := by
  simp only [single,estimated_one,estimated_reserved s .x22 (by decide),beq_iff_eq]

theorem branched_regs (s : State) : (branched s).regs=(estimated s).regs := by
  simp [branched,execInstrBr,MachineState.setPC,apply_ite]
theorem branched_getReg (s : State) (r : Reg) : (branched s).getReg r=(estimated s).getReg r := by
  cases r <;> simp [MachineState.getReg,branched_regs]
theorem branched_memory (s : State) : (branched s).mem=s.mem := by
  simp [branched,execInstrBr,MachineState.setPC,apply_ite,estimated_memory]

theorem state_memory (s : State) : (state s).mem=s.mem := by
  unfold state
  split
  · exact branched_memory s
  · split
    · rw [secondCorrection,NormalizedCorrection.state_memory,
        firstCorrection,NormalizedCorrection.state_memory,branched_memory]
    · rw [firstCorrection,NormalizedCorrection.state_memory,branched_memory]

theorem state_reserved (s : State) (r : Reg)
    (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4 ∧ r≠.x10 ∧ r≠.x26 ∧ r≠.x31) :
    (state s).getReg r=s.getReg r := by
  have correctionApart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4 ∧ r≠.x10 ∧ r≠.x26 :=
    ⟨apart.1,apart.2.1,apart.2.2.1,apart.2.2.2.1,apart.2.2.2.2.1⟩
  have atBranch : (branched s).getReg r=s.getReg r :=
    (branched_getReg s r).trans (estimated_reserved s r apart)
  unfold state
  split
  · exact atBranch
  · split
    · rw [secondCorrection,NormalizedCorrection.state_reserved _ _ _ correctionApart,
        firstCorrection,NormalizedCorrection.state_reserved _ _ _ correctionApart,atBranch]
    · rw [firstCorrection,NormalizedCorrection.state_reserved _ _ _ correctionApart,atBranch]

theorem cycles_bound (s : State) : cycles s≤35 := by
  have first := NormalizedCorrection.cycles_bound (branched s)
  have second := NormalizedCorrection.cycles_bound (firstCorrection s)
  unfold cycles capSteps correctionCycles
  split <;> split <;> (try split) <;> omega

theorem steps_bound (s : State) : steps s≤29 := by
  have first := NormalizedCorrection.steps_bound (branched s)
  have second := NormalizedCorrection.steps_bound (firstCorrection s)
  unfold steps capSteps correctionSteps
  split <;> split <;> (try split) <;> omega

end HermiteSVP.Lll.NormalizedPrefix

#print axioms HermiteSVP.Lll.NormalizedPrefix.state_memory
#print axioms HermiteSVP.Lll.NormalizedPrefix.state_reserved
#print axioms HermiteSVP.Lll.NormalizedPrefix.cycles_bound
