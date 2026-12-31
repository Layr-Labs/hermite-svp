import Submission.NormalizedEstimateMath
import Submission.NormalizedEstimateExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedCorrection
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32

def testBlock : List Instr := [
  .MUL .x2 .x10 .x28,.SLLI .x3 .x26 32,
  .LD .x4 .x31 (-16),.OR .x3 .x3 .x4]
def decrementBlock : List Instr := [.ADDI .x10 .x10 (-1),.ADD .x26 .x26 .x27]
def testState (s : State) : State := runBlock testBlock s
def decrementState (s : State) : State := runBlock decrementBlock s
def testRhs (s : State) : Word :=
  (s.getReg .x26 <<< 32)|||s.getMem (s.getReg .x31+signExtend12 (-16 : BitVec 12))
def needsCorrection (s : State) : Bool :=
  !(s.getReg .x25).ult (s.getReg .x26) &&
    (testRhs s).ult (s.getReg .x10*s.getReg .x28)

def firstState (s : State) (offset : BitVec 13) : State :=
  execInstrBr s (.BLTU .x25 .x26 offset)
def secondState (s : State) (offset : BitVec 13) : State :=
  execInstrBr (testState (firstState s offset)) (.BGEU .x3 .x2 (offset-20))
def state (s : State) (offset : BitVec 13) : State :=
  if (s.getReg .x25).ult (s.getReg .x26) then firstState s offset
  else if (testRhs s).ult (s.getReg .x10*s.getReg .x28) then
    decrementState (secondState s offset)
  else secondState s offset
def steps (s : State) : Nat :=
  if (s.getReg .x25).ult (s.getReg .x26) then 1
  else if (testRhs s).ult (s.getReg .x10*s.getReg .x28) then 8 else 6
def cycles (s : State) : Nat :=
  if (s.getReg .x25).ult (s.getReg .x26) then 1
  else if (testRhs s).ult (s.getReg .x10*s.getReg .x28) then 9 else 7

theorem test_rhs (s : State) : (testState s).getReg .x3=testRhs s := by
  simp [testState,testBlock,testRhs,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.getMem]
theorem test_product (s : State) :
    (testState s).getReg .x2=s.getReg .x10*s.getReg .x28 := by rfl
theorem test_memory (s : State) : (testState s).mem=s.mem := by rfl
theorem test_reserved (s : State) (r : Reg) (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4) :
    (testState s).getReg r=s.getReg r := by
  cases r <;> simp_all [testState,testBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC]

theorem branch_regs (s : State) (offset : BitVec 13) :
    (firstState s offset).regs=s.regs := by
  simp [firstState,execInstrBr,MachineState.setPC,apply_ite]
theorem branch_memory (s : State) (offset : BitVec 13) :
    (firstState s offset).mem=s.mem := by
  simp [firstState,execInstrBr,MachineState.setPC,apply_ite]
theorem branch_getReg (s : State) (offset : BitVec 13) (r : Reg) :
    (firstState s offset).getReg r=s.getReg r := by
  cases r <;> simp [MachineState.getReg,branch_regs]

theorem second_regs (s : State) (offset : BitVec 13) :
    (secondState s offset).regs=(testState (firstState s offset)).regs := by
  simp [secondState,execInstrBr,MachineState.setPC,apply_ite]
theorem second_memory (s : State) (offset : BitVec 13) :
    (secondState s offset).mem=s.mem := by
  simp [secondState,execInstrBr,MachineState.setPC,apply_ite,test_memory,branch_memory]
theorem second_getReg (s : State) (offset : BitVec 13) (r : Reg)
    (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4) :
    (secondState s offset).getReg r=s.getReg r := by
  have h : (secondState s offset).getReg r=(testState (firstState s offset)).getReg r := by
    cases r <;> simp [MachineState.getReg,second_regs]
  rw [h,test_reserved _ _ apart,branch_getReg]

theorem decrement_q (s : State) : (decrementState s).getReg .x10=s.getReg .x10-1 := by
  change s.getReg .x10+signExtend12 (-1 : BitVec 12)=_
  simp [signExtend12]
  bv_omega
theorem decrement_rhat (s : State) :
    (decrementState s).getReg .x26=s.getReg .x26+s.getReg .x27 := by rfl
theorem decrement_memory (s : State) : (decrementState s).mem=s.mem := by rfl
theorem decrement_reserved (s : State) (r : Reg) (apart : r≠.x10 ∧ r≠.x26) :
    (decrementState s).getReg r=s.getReg r := by
  cases r <;> simp_all [decrementState,decrementBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC]

theorem state_q (s : State) (offset : BitVec 13) :
    (state s offset).getReg .x10=
      if needsCorrection s then s.getReg .x10-1 else s.getReg .x10 := by
  unfold state needsCorrection
  split
  · rename_i skip
    simp [skip,branch_getReg]
  · rename_i inspect
    split <;> rename_i comparison
    · simp [inspect,comparison,decrement_q,second_getReg _ _ .x10 (by decide)]
    · simp [inspect,comparison,second_getReg _ _ .x10 (by decide)]

theorem state_rhat (s : State) (offset : BitVec 13) :
    (state s offset).getReg .x26=
      if needsCorrection s then s.getReg .x26+s.getReg .x27 else s.getReg .x26 := by
  unfold state needsCorrection
  split
  · rename_i skip
    simp [skip,branch_getReg]
  · rename_i inspect
    split <;> rename_i comparison
    · simp [inspect,comparison,decrement_rhat,
        second_getReg _ _ .x26 (by decide),second_getReg _ _ .x27 (by decide)]
    · simp [inspect,comparison,second_getReg _ _ .x26 (by decide)]

theorem state_memory (s : State) (offset : BitVec 13) : (state s offset).mem=s.mem := by
  unfold state
  split
  · exact branch_memory s offset
  · split
    · rw [decrement_memory,second_memory]
    · exact second_memory s offset

theorem state_reserved (s : State) (offset : BitVec 13) (r : Reg)
    (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4 ∧ r≠.x10 ∧ r≠.x26) :
    (state s offset).getReg r=s.getReg r := by
  unfold state
  split
  · exact branch_getReg s offset r
  · split
    · rw [decrement_reserved _ _ ⟨apart.2.2.2.1,apart.2.2.2.2⟩]
      exact second_getReg s offset r ⟨apart.1,apart.2.1,apart.2.2.1⟩
    · exact second_getReg s offset r ⟨apart.1,apart.2.1,apart.2.2.1⟩

theorem steps_bound (s : State) : steps s≤8 := by unfold steps;split <;> (try split) <;> omega
theorem cycles_bound (s : State) : cycles s≤9 := by unfold cycles;split <;> (try split) <;> omega

end HermiteSVP.Lll.NormalizedCorrection

#print axioms HermiteSVP.Lll.NormalizedCorrection.state_q
#print axioms HermiteSVP.Lll.NormalizedCorrection.state_rhat
#print axioms HermiteSVP.Lll.NormalizedCorrection.state_memory
#print axioms HermiteSVP.Lll.NormalizedCorrection.state_reserved
