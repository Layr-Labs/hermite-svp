import Submission.Digit32OutputWordImage
import Submission.Digit32Cell
import Submission.FixedMemorySafety

namespace HermiteSVP.Lll.Digit32OutputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def Placed (whole : Image) (start : Nat) : Prop := ∀i<11,whole.code[start+i]?=image.code[i]?
def beginBlock : List Instr := [.LD .x2 .x18 (-16),.ADDI .x3 .x0 1,.LD .x4 .x18 0]
def wideBlock : List Instr := [.LD .x2 .x18 8,.SLLI .x2 .x2 32,.ADD .x4 .x4 .x2]
def begun (s : State) : State := runBlock beginBlock s
def widened (s : State) : State := runBlock wideBlock s
def lengthTest (s : State) : State := execInstrBr s (.BEQ .x2 .x3 16)
def magnitude (wide : Bool) (s : State) : State := if wide then widened (lengthTest (begun s)) else lengthTest (begun s)
def signLoaded (s : State) : State := execInstrBr s (.LD .x2 .x18 (-8))
def signTest (s : State) : State := execInstrBr s (.BEQ .x2 .x0 8)
def negated (s : State) : State := execInstrBr s (.SUB .x4 .x0 .x4)
def signed (negative : Bool) (s : State) : State := if negative then negated (signTest (signLoaded s)) else signTest (signLoaded s)
def stored (s : State) : State := execInstrBr s (.SD .x20 .x4 0)
def run (wide negative : Bool) (s : State) : State := stored (signed negative (magnitude wide s))
def steps (wide negative : Bool) : Nat := 7+(if wide then 3 else 0)+(if negative then 1 else 0)
def count (wide : Bool) : Nat := if wide then 2 else 1

theorem beq_memory (s : State) (a b : Reg) (offset : BitVec 13) : (execInstrBr s (.BEQ a b offset)).mem=s.mem := by
  simp only [execInstrBr];split <;> rfl
theorem beq_register (s : State) (a b r : Reg) (offset : BitVec 13) : (execInstrBr s (.BEQ a b offset)).getReg r=s.getReg r := by
  simp only [execInstrBr];split <;> rfl
theorem beq_pc (s : State) (a b : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BEQ a b offset)).pc=if s.getReg a == s.getReg b then s.pc+signExtend13 offset else s.pc+4 := by
  simp only [execInstrBr];split <;> rfl

theorem begun_memory (s : State) : (begun s).mem=s.mem := rfl
theorem widened_memory (s : State) : (widened s).mem=s.mem := rfl
theorem begun_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) : (begun s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem widened_register (s : State) (r : Reg) (apart : r∉[.x2,.x4]) : (widened s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem begun_fields (s : State) : (begun s).getReg .x2=s.getMem (s.getReg .x18-16) ∧
    (begun s).getReg .x3=1 ∧ (begun s).getReg .x4=s.getMem (s.getReg .x18) := by
  simp [begun,beginBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.getMem,MachineState.setReg,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]
theorem widened_field (s : State) : (widened s).getReg .x4=s.getReg .x4+(s.getMem (s.getReg .x18+8) <<< 32) := by
  simp [widened,wideBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem magnitude_memory (wide : Bool) (s : State) : (magnitude wide s).mem=s.mem := by
  cases wide <;> simp only [magnitude,ite_true,Bool.false_eq_true,ite_false,widened_memory,lengthTest,beq_memory,begun_memory]
theorem magnitude_register (wide : Bool) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) :
    (magnitude wide s).getReg r=s.getReg r := by
  have a : r∉[.x2,.x4] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  cases wide <;> simp only [magnitude,ite_true,Bool.false_eq_true,ite_false,widened_register _ r a,lengthTest,beq_register,begun_register s r apart]
theorem magnitude_word (wide : Bool) (s : State) : (magnitude wide s).getReg .x4=
    s.getMem (s.getReg .x18)+(if wide then s.getMem (s.getReg .x18+8) <<< 32 else 0#64) := by
  cases wide
  · simpa only [magnitude,Bool.false_eq_true,ite_false,lengthTest,beq_register,BitVec.add_zero] using (begun_fields s).2.2
  · change (widened (lengthTest (begun s))).getReg .x4=_
    rw [widened_field,lengthTest,beq_register,beq_register,(begun_fields s).2.2,begun_register s .x18 (by decide)]
    have mem : (execInstrBr (begun s) (.BEQ .x2 .x3 16)).getMem (s.getReg .x18+8)=s.getMem (s.getReg .x18+8) :=
      (congrFun (beq_memory (begun s) .x2 .x3 16) _).trans rfl
    rw [mem];rfl

theorem signed_memory (negative : Bool) (s : State) : (signed negative s).mem=s.mem := by
  cases negative
  · exact (beq_memory (signLoaded s) _ _ _).trans rfl
  · change (signTest (signLoaded s)).mem=s.mem
    exact (beq_memory (signLoaded s) _ _ _).trans rfl

theorem signed_register (negative : Bool) (s : State) (r : Reg) (apart : r∉[.x2,.x4]) : (signed negative s).getReg r=s.getReg r := by
  have a : r≠.x4 := by intro h;subst r;simp at apart
  have b : r≠.x2 := by intro h;subst r;simp at apart
  have negreg (t : State) : (negated t).getReg r=t.getReg r := by cases r <;> simp at a <;> rfl
  have loadreg : (signLoaded s).getReg r=s.getReg r := by cases r <;> simp at b <;> rfl
  cases negative <;> simp only [signed,ite_true,Bool.false_eq_true,ite_false,negreg,signTest,beq_register,loadreg]

theorem signed_word (negative : Bool) (s : State) : (signed negative s).getReg .x4=if negative then -s.getReg .x4 else s.getReg .x4 := by
  have loadreg : (signLoaded s).getReg .x4=s.getReg .x4 := rfl
  cases negative
  · exact (beq_register (signLoaded s) _ _ _ _).trans loadreg
  · change (0#64-(signTest (signLoaded s)).getReg .x4) = -s.getReg .x4
    rw [signTest,beq_register,loadreg,BitVec.zero_sub]

theorem stored_memory (s : State) : (stored s).mem=(s.setMem (s.getReg .x20) (s.getReg .x4)).mem := by
  simp [stored,execInstrBr,MachineState.setPC,signExtend12]

theorem run_memory (wide negative : Bool) (s : State) : (run wide negative s).mem=
    (s.setMem (s.getReg .x20) (if negative then -(magnitude wide s).getReg .x4 else (magnitude wide s).getReg .x4)).mem := by
  rw [run,stored_memory]
  rw [signed_register _ _ .x20 (by decide),magnitude_register _ _ .x20 (by decide),signed_word]
  funext address
  simp only [MachineState.setMem,signed_memory,magnitude_memory]

theorem run_register (wide negative : Bool) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) :
    (run wide negative s).getReg r=s.getReg r := by
  have a : r∉[.x2,.x4] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  change (signed negative (magnitude wide s)).getReg r=_
  rw [signed_register _ _ r a,magnitude_register _ _ r apart]

theorem magnitude_value (wide : Bool) (s : State) : (magnitude wide s).getReg .x4=BitVec.ofNat 64 (Digit32.value (s.readWords (s.getReg .x18) (count wide))) := by
  rw [magnitude_word]
  cases wide <;> simp only [count,ite_true,Bool.false_eq_true,ite_false,MachineState.readWords_succ,MachineState.readWords_zero,
    Digit32.value,Nat.mul_zero,Nat.add_zero,BitVec.add_zero]
  · simpa only [BitVec.setWidth_eq] using (BitVec.ofNat_toNat 64 (s.getMem (s.getReg .x18))).symm
  · rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,
      BitVec.shiftLeft_eq_mul_twoPow,BitVec.mul_comm]
    rfl

theorem run_value (wide negative : Bool) (s : State) : (run wide negative s).getMem (s.getReg .x20)=
    BitVec.ofInt 64 (Digit32Cell.signedValue negative (s.readWords (s.getReg .x18) (count wide))) := by
  change (run wide negative s).mem _=_
  rw [run_memory,magnitude_value]
  simp only [MachineState.setMem,beq_self_eq_true,ite_true]
  cases negative <;> simp only [Digit32Cell.signedValue,ite_true,Bool.false_eq_true,ite_false,BitVec.ofInt_neg,BitVec.ofInt_natCast]

theorem run_frame (wide negative : Bool) (s : State) (address : Word) (outside : address≠s.getReg .x20) :
    (run wide negative s).getMem address=s.getMem address := by
  change (run wide negative s).mem address=s.mem address
  rw [run_memory];simp_all [MachineState.setMem]

theorem steps_bound (wide negative : Bool) : steps wide negative≤11 := by cases wide <;> cases negative <;> decide
end HermiteSVP.Lll.Digit32OutputWord
