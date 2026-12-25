import Submission.NormalizedRoundExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def block : List Instr := [
  .SUB .x23 .x21 .x22,.SLLI .x24 .x23 3,.ADD .x24 .x24 .x18,
  .ADDI .x21 .x20 0,.ADDI .x25 .x0 (-1),.SRLI .x25 .x25 32,
  .SLLI .x31 .x22 3,.ADD .x31 .x31 .x19,.LD .x27 .x31 (-8),
  .ADDI .x28 .x0 0,.ADDI .x2 .x0 1]
def prepared (s : State) : State := runBlock block s
def branched (s : State) : State := execInstrBr (prepared s) (.BEQ .x22 .x2 8)
def single (s : State) : Bool := s.getReg .x22==1
def state (s : State) : State :=
  if single s then branched s else execInstrBr (branched s) (.LD .x28 .x31 (-16))
def steps (s : State) : Nat := if single s then 12 else 13
def highAddress (s : State) : Word := (s.getReg .x22 <<< 3)+s.getReg .x19

theorem prepared_memory (s : State) : (prepared s).mem=s.mem := by rfl
theorem prepared_count (s : State) : (prepared s).getReg .x23=s.getReg .x21-s.getReg .x22 := by
  simp [prepared,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
theorem prepared_window (s : State) :
    (prepared s).getReg .x24=((s.getReg .x21-s.getReg .x22) <<< 3)+s.getReg .x18 := by
  simp [prepared,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
theorem prepared_qbase (s : State) : (prepared s).getReg .x21=s.getReg .x20 := by
  simp [prepared,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
theorem prepared_mask (s : State) : (prepared s).getReg .x25=4294967295#64 := by
  simp [prepared,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
theorem prepared_address (s : State) : (prepared s).getReg .x31=highAddress s := by
  simp [prepared,block,highAddress,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
theorem prepared_top (s : State) :
    (prepared s).getReg .x27=s.getMem (highAddress s+signExtend12 (-8 : BitVec 12)) := by
  simp [prepared,block,highAddress,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]
theorem prepared_next (s : State) : (prepared s).getReg .x28=0 := by rfl
theorem prepared_one (s : State) : (prepared s).getReg .x2=1 := by rfl
theorem prepared_reserved (s : State) (r : Reg) (apart : r∉[.x2,.x21,.x23,.x24,.x25,.x27,.x28,.x31]) :
    (prepared s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;>
    simp [prepared,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,signExtend12]

private theorem beq_regs (s : State) : (execInstrBr s (.BEQ .x22 .x2 8)).regs=s.regs := by
  simp [execInstrBr,MachineState.setPC,apply_ite]
private theorem beq_memory (s : State) : (execInstrBr s (.BEQ .x22 .x2 8)).mem=s.mem := by
  simp [execInstrBr,MachineState.setPC,apply_ite]
theorem branch_getReg (s : State) (r : Reg) : (branched s).getReg r=(prepared s).getReg r := by
  have general (t : State) : (execInstrBr t (.BEQ .x22 .x2 8)).getReg r=t.getReg r := by
    have h := congrArg (fun registers => registers r) (beq_regs t)
    cases r <;> first | rfl | exact h
  exact general (prepared s)
theorem branch_memory (s : State) : (branched s).mem=s.mem :=
  (beq_memory _).trans (prepared_memory s)

private theorem load_memory (s : State) : (execInstrBr s (.LD .x28 .x31 (-16))).mem=s.mem := by rfl
private theorem load_other (s : State) (r : Reg) (apart : r≠.x28) :
    (execInstrBr s (.LD .x28 .x31 (-16))).getReg r=s.getReg r := by
  cases r <;> simp_all [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
private theorem load_next (s : State) :
    (execInstrBr s (.LD .x28 .x31 (-16))).getReg .x28=s.getMem (s.getReg .x31+signExtend12 (-16 : BitVec 12)) := by rfl

theorem state_memory (s : State) : (state s).mem=s.mem := by
  unfold state
  split
  · exact branch_memory s
  · rw [load_memory,branch_memory]
theorem state_other (s : State) (r : Reg) (apart : r≠.x28) :
    (state s).getReg r=(prepared s).getReg r := by
  unfold state
  split
  · exact branch_getReg s r
  · rw [load_other _ r apart,branch_getReg]
theorem state_next (s : State) : (state s).getReg .x28=
    if single s then 0 else s.getMem (highAddress s+signExtend12 (-16 : BitVec 12)) := by
  unfold state
  split
  · exact (branch_getReg s .x28).trans (prepared_next s)
  · rw [load_next,branch_getReg,prepared_address]
    exact congrArg (fun mem => mem (highAddress s+signExtend12 (-16 : BitVec 12))) (branch_memory s)
theorem state_count (s : State) : (state s).getReg .x23=s.getReg .x21-s.getReg .x22 :=
  (state_other s .x23 (by decide)).trans (prepared_count s)
theorem state_window (s : State) :
    (state s).getReg .x24=((s.getReg .x21-s.getReg .x22) <<< 3)+s.getReg .x18 :=
  (state_other s .x24 (by decide)).trans (prepared_window s)
theorem state_qbase (s : State) : (state s).getReg .x21=s.getReg .x20 :=
  (state_other s .x21 (by decide)).trans (prepared_qbase s)
theorem state_mask (s : State) : (state s).getReg .x25=4294967295#64 :=
  (state_other s .x25 (by decide)).trans (prepared_mask s)
theorem state_top (s : State) :
    (state s).getReg .x27=s.getMem (highAddress s+signExtend12 (-8 : BitVec 12)) :=
  (state_other s .x27 (by decide)).trans (prepared_top s)
theorem state_reserved (s : State) (r : Reg) (apart : r∉[.x2,.x21,.x23,.x24,.x25,.x27,.x28,.x31]) :
    (state s).getReg r=s.getReg r :=
  (state_other s r (by simp_all)).trans (prepared_reserved s r apart)
theorem steps_bound (s : State) : steps s≤13 := by unfold steps;split <;> omega

end HermiteSVP.Lll.NormalizedEntry

#print axioms HermiteSVP.Lll.NormalizedEntry.state_memory
#print axioms HermiteSVP.Lll.NormalizedEntry.state_count
#print axioms HermiteSVP.Lll.NormalizedEntry.state_next
#print axioms HermiteSVP.Lll.NormalizedEntry.state_reserved
