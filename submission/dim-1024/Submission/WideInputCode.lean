import Submission.ControlLoop64Execution
import Submission.Digit32FloorEntryBase
import Submission.FixedMemorySafety
import Submission.SignedControl
import Submission.MachineData
import Submission.WideInputLength

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution ControlLoop64

def prepare : List Instr := [
  .LD .x2 .x29 0,.ADDI .x2 .x2 8,.LD .x3 .x29 8,.SUB .x3 .x3 .x2,
  .MUL .x4 .x30 .x30,.DIVU .x3 .x3 .x4,.SUB .x4 .x18 .x2,.SRLI .x4 .x4 3,
  .MUL .x4 .x4 .x3,.ADD .x4 .x4 .x2,.ADD .x5 .x4 .x3,.LD .x6 .x5 (-8),
  .SRLI .x7 .x6 63,.SD .x20 .x7 (-8),.SUB .x8 .x0 .x7,.ADDI .x9 .x20 0,
  .ADDI .x10 .x0 1,.ADDI .x11 .x0 1]
def body : List Instr := [
  .LD .x12 .x4 0,.XOR .x12 .x12 .x8,.ADD .x13 .x12 .x7,.SLTU .x7 .x13 .x12,
  .SLLI .x14 .x13 32,.SRLI .x14 .x14 32,.SD .x9 .x14 0,.SLTU .x14 .x0 .x13,
  .SRLI .x13 .x13 32,.SD .x9 .x13 8,.SLTU .x13 .x0 .x13,.ADD .x13 .x10 .x13,
  .SUB .x13 .x13 .x11,.MUL .x13 .x13 .x14,.ADD .x11 .x11 .x13,
  .ADDI .x10 .x10 2,.ADDI .x9 .x9 16,.ADDI .x4 .x4 8]
def branch := Instr.BNE .x4 .x5 (-72)
def store := Instr.SD .x20 .x11 (-16)

structure Placed (whole : Image) (start : Nat) : Prop where
  front : ∀j (hj : j<prepare.length),(whole.code[start+j]?).bind decodeInstruction=some (.base prepare[j])
  loop : ∀j (hj : j<body.length),(whole.code[start+18+j]?).bind decodeInstruction=some (.base body[j])
  test : (whole.code[start+36]?).bind decodeInstruction=some (.base branch)
  finish : (whole.code[start+37]?).bind decodeInstruction=some (.base store)

def ready (s : State) := runBlock prepare s
def executed (s : State) := runBlock body s
def advance (s : State) := execInstrBr (executed s) branch
def loop (n : Nat) (s : State) := advance^[n] s
def finish (s : State) := execInstrBr s store
def run (n : Nat) (s : State) := finish (loop n (ready s))

theorem advance_prepare : ∀i∈prepare,Advances i := by
  intro i member s
  simp only [prepare,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem data (s : State) : MachineData.DataEq (advance s) (executed s) :=
  MachineData.branch_data (executed s) .x4 .x5 (-72)

theorem step_mem (s : State) (word : Word) (neg : Bool) (c ptr : Word)
    (source : s.getMem (s.getReg .x4)=word)
    (maskEq : s.getReg .x8=mask neg) (carryEq : s.getReg .x7=c) (target : s.getReg .x9=ptr) :
    (advance s).mem=((s.setMem ptr (low (part neg word c))).setMem (ptr+8) (high (part neg word c))).mem := by
  rw [(data s).mem,←source,←carryEq,←target]
  unfold part flip
  rw [←maskEq]
  simp [executed,body,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,
    MachineState.getMem,MachineState.setPC,signExtend12,low,high]

theorem step_regs (s : State) (word : Word) (neg : Bool) (c : Word)
    (source : s.getMem (s.getReg .x4)=word)
    (maskEq : s.getReg .x8=mask neg) (carryEq : s.getReg .x7=c) :
    (advance s).getReg .x7=next neg word c ∧
    (advance s).getReg .x11=update (s.getReg .x11) (s.getReg .x10) (part neg word c) := by
  rw [(data s).getReg,(data s).getReg,←source,←carryEq]
  unfold next part flip
  rw [←maskEq]
  have sourceAddress : s.getMem (s.getReg .x4+signExtend12 0)=s.getMem (s.getReg .x4) := by
    rw [show signExtend12 0=0#64 from rfl,BitVec.add_zero]
  rw [←sourceAddress]
  exact ⟨rfl,rfl⟩

theorem step_inc (s : State) :
    (advance s).getReg .x4=s.getReg .x4+8 ∧
    (advance s).getReg .x9=s.getReg .x9+16 ∧
    (advance s).getReg .x10=s.getReg .x10+2 :=
  ⟨(data s).getReg .x4,(data s).getReg .x9,(data s).getReg .x10⟩

def Kept (r : Reg) := r=.x1 ∨ r=.x29 ∨ r=.x30 ∨ r=.x20
theorem step_keep (s : State) (r : Reg) (keep : Kept r ∨ r=.x5 ∨ r=.x8) :
    (advance s).getReg r=s.getReg r := by
  rw [(data s).getReg]
  rcases keep with (rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl
theorem ready_keep (s : State) (r : Reg) (keep : Kept r) :
    (ready s).getReg r=s.getReg r := by
  rcases keep with rfl|rfl|rfl|rfl <;> rfl
theorem finish_keep (s : State) (r : Reg) :
    (finish s).getReg r=s.getReg r := rfl
theorem loop_keep (n : Nat) (s : State) (r : Reg) (keep : Kept r) :
    (loop n s).getReg r=s.getReg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (advance s)).trans (step_keep s r (.inl keep))
theorem run_keep (n : Nat) (s : State) (r : Reg) (keep : Kept r) :
    (run n s).getReg r=s.getReg r :=
  (finish_keep _ _).trans ((loop_keep n _ r keep).trans (ready_keep s r keep))

end HermiteSVP.Lll.WideInput
