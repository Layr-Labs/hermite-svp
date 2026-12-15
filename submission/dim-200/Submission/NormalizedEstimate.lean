import Submission.NormalizedDivide32
import Submission.StraightExecution

/-! Actual register/memory semantics of the quotient estimate before Knuth's
two bounded corrections. The outer loop supplies the digit invariants. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedEstimate
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic

def pairAddress (s : State) : Word := (s.getReg .x22 <<< 3)+s.getReg .x24
def pairWord (s : State) : Word :=
  (s.getMem (pairAddress s) <<< 32) |||
    s.getMem (pairAddress s+signExtend12 (-8 : BitVec 12))

def prepareBlock : List Instr := [
  .SLLI .x31 .x22 3,.ADD .x31 .x31 .x24,
  .LD .x2 .x31 0,.SLLI .x2 .x2 32,.LD .x3 .x31 (-8),
  .OR .x4 .x2 .x3,.DIVU .x10 .x4 .x27]

def prepareState (s : State) : State := runBlock prepareBlock s

theorem prepare_address (s : State) : (prepareState s).getReg .x31=pairAddress s := by rfl
theorem prepare_pair (s : State) : (prepareState s).getReg .x4=pairWord s := by
  simp [prepareState,prepareBlock,pairWord,pairAddress,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setPC,
    signExtend12]
theorem prepare_quotient (s : State) :
    (prepareState s).getReg .x10=rv64_divu (pairWord s) (s.getReg .x27) := by
  simp [prepareState,prepareBlock,pairWord,pairAddress,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setPC,
    signExtend12]
theorem prepare_memory (s : State) : (prepareState s).mem=s.mem := by rfl
theorem prepare_reserved (s : State) (r : Reg)
    (apart : r≠.x2 ∧ r≠.x3 ∧ r≠.x4 ∧ r≠.x10 ∧ r≠.x31) :
    (prepareState s).getReg r=s.getReg r := by
  cases r <;> simp_all [prepareState,prepareBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC]

def capState (s : State) : State :=
  let branch := execInstrBr s (.BGEU .x25 .x10 8)
  if (s.getReg .x25).ult (s.getReg .x10) then execInstrBr branch (.ADDI .x10 .x25 0)
  else branch
def capSteps (s : State) : Nat := if (s.getReg .x25).ult (s.getReg .x10) then 2 else 1
def capWord (s : State) : Word :=
  if (s.getReg .x25).ult (s.getReg .x10) then s.getReg .x25 else s.getReg .x10

theorem cap_word (s : State) : (capState s).getReg .x10=capWord s := by
  unfold capState capWord
  split <;> simp_all [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,apply_ite,signExtend12]
theorem cap_memory (s : State) : (capState s).mem=s.mem := by
  unfold capState
  split <;> simp [execInstrBr,MachineState.setPC,MachineState.setReg,apply_ite]
theorem cap_reserved (s : State) (r : Reg) (apart : r≠.x10) :
    (capState s).getReg r=s.getReg r := by
  unfold capState
  split <;> cases r <;> simp_all [execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC]

def remainderBlock : List Instr := [.MUL .x2 .x10 .x27,.SUB .x26 .x4 .x2,.ADDI .x2 .x0 1]
def remainderState (s : State) : State := runBlock remainderBlock s

theorem remainder_value (s : State) :
    (remainderState s).getReg .x26=s.getReg .x4-s.getReg .x10*s.getReg .x27 := by rfl
theorem remainder_memory (s : State) : (remainderState s).mem=s.mem := by rfl
theorem remainder_reserved (s : State) (r : Reg) (apart : r≠.x2 ∧ r≠.x26) :
    (remainderState s).getReg r=s.getReg r := by
  cases r <;> simp_all [remainderState,remainderBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC]

theorem prepare_decoded :
    ((NormalizedDivide32.image.code.drop 13).take 7).map decodeInstruction=
      prepareBlock.map (fun i => some (.base i)) := by rfl
theorem remainder_decoded :
    ((NormalizedDivide32.image.code.drop 22).take 3).map decodeInstruction=
      remainderBlock.map (fun i => some (.base i)) := by rfl

end HermiteSVP.Lll.NormalizedEstimate
