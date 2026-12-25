import Submission.Digit32Cell
import Submission.Digit32FullMultiply
import Submission.MachineData

namespace HermiteSVP.Lll.Digit32Trim
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic SignedMemory SignedMultiply MachineData LimbArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- Shared13-word suffix. Entry: x19=base,x20=last initialized digit,x31=length,x28=sign. -/
def image : Image := {code := Digit32FullMultiply.image.code.drop 40,data := []}
def load (s : State) : State := execInstrBr s (.LD .x2 .x20 0)
def nonzero (s : State) : State := execInstrBr (load s) (.BNE .x2 .x0 24)
def one (s : State) : State := execInstrBr s (.ADDI .x3 .x0 1)
def zero (s : State) : State := execInstrBr (one (nonzero s)) (.BEQ .x31 .x3 16)
def moveBlock : List Instr := [.ADDI .x31 .x31 (-1),.ADDI .x20 .x20 (-8)]
def discard (s : State) : State := execInstrBr (runBlock moveBlock (zero s)) (.JAL .x0 (-24))
def discards (count : Nat) (s : State) : State := discard^[count] s

def headerBlock : List Instr := [.SD .x19 .x31 (-16),.SLTU .x3 .x0 .x2,.SUB .x3 .x0 .x3,
  .AND .x28 .x28 .x3,.SD .x19 .x28 (-8),.ADDI .x20 .x19 0]
def header (s : State) : State := runBlock headerBlock s

theorem image_length : image.code.length=13 := rfl

theorem discards_zero (s : State) : discards 0 s=s := rfl
theorem discards_succ (count : Nat) (s : State) : discards (count+1) s=discards count (discard s) :=
  Function.iterate_succ_apply discard count s

private theorem beq_data (s : State) (r1 r2 : Reg) (offset : BitVec 13) :
    DataEq (execInstrBr s (.BEQ r1 r2 offset)) s := by
  change DataEq (if s.getReg r1 == s.getReg r2 then s.setPC (s.pc+signExtend13 offset)
    else s.setPC (s.pc+4)) s
  split <;> exact ⟨rfl,rfl⟩

theorem nonzero_data (s : State) : DataEq (nonzero s) (load s) := branch_data (load s) .x2 .x0 24

theorem zero_data (s : State) : DataEq (zero s) (one (load s)) :=
  (beq_data (one (nonzero s)) .x31 .x3 16).trans
    (instruction_data (.ADDI .x3 .x0 1) rfl (nonzero s) (load s) (nonzero_data s))

theorem discard_data (s : State) : DataEq (discard s) (runBlock moveBlock (one (load s))) :=
  (jump_data (runBlock moveBlock (zero s)) (-24)).trans
    (block_data moveBlock (by intro i h;simp [moveBlock] at h;rcases h with rfl|rfl <;> rfl)
      (zero s) (one (load s)) (zero_data s))

theorem load_value (s : State) : (load s).getReg .x2=s.getMem (s.getReg .x20) := by
  simp [load,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem load_register (s : State) (r : Reg) (apart : r≠.x2) : (load s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem nonzero_memory (s : State) : (nonzero s).mem=s.mem := (nonzero_data s).mem

theorem nonzero_value (s : State) : (nonzero s).getReg .x2=s.getMem (s.getReg .x20) :=
  (nonzero_data s).getReg .x2 |>.trans (load_value s)

theorem nonzero_register (s : State) (r : Reg) (apart : r≠.x2) : (nonzero s).getReg r=s.getReg r :=
  (nonzero_data s).getReg r |>.trans (load_register s r apart)

theorem zero_memory (s : State) : (zero s).mem=s.mem := (zero_data s).mem

theorem zero_value (s : State) : (zero s).getReg .x2=s.getMem (s.getReg .x20) := by
  have h := (zero_data s).getReg .x2
  change (zero s).getReg .x2=(load s).getReg .x2 at h
  exact h.trans (load_value s)

theorem zero_one (s : State) : (zero s).getReg .x3=1 := (zero_data s).getReg .x3

theorem zero_register (s : State) (r : Reg) (apart : r∉[.x2,.x3]) : (zero s).getReg r=s.getReg r := by
  have h := (zero_data s).getReg r
  rw [h]
  cases r <;> simp at apart <;> rfl

theorem discard_memory (s : State) : (discard s).mem=s.mem := (discard_data s).mem

theorem discard_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x20,.x31]) :
    (discard s).getReg r=s.getReg r := by
  have h := (discard_data s).getReg r
  rw [h]
  cases r <;> simp at apart <;> rfl

theorem discard_pointers (s : State) :
    (discard s).getReg .x20=s.getReg .x20-8 ∧ (discard s).getReg .x31=s.getReg .x31-1 := by
  constructor
  · rw [(discard_data s).getReg .x20]
    change s.getReg .x20+signExtend12 (-8)=s.getReg .x20-8
    rw [BitVec.sub_eq_add_neg]
    rfl
  · rw [(discard_data s).getReg .x31]
    change s.getReg .x31+signExtend12 (-1)=s.getReg .x31-1
    rw [BitVec.sub_eq_add_neg]
    rfl

theorem discards_memory (count : Nat) (s : State) : (discards count s).mem=s.mem := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [discards_succ,ih,discard_memory]

theorem discards_register (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x20,.x31]) :
    (discards count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [discards_succ,ih,discard_register s r apart]

theorem discards_pointer (count : Nat) (s : State) :
    (discards count s).getReg .x20=s.getReg .x20-BitVec.ofNat 64 (8*count) := by
  induction count generalizing s with
  | zero => simp only [discards_zero,Nat.mul_zero,BitVec.sub_zero]
  | succ count ih =>
    rw [discards_succ,ih,(discard_pointers s).1,BitVec.sub_sub]
    have eq : 8+8*count=8*(count+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (fun n => s.getReg .x20-BitVec.ofNat 64 n) eq

theorem discard_counter (s : State) (n : Nat) (counter : s.getReg .x31=BitVec.ofNat 64 (n+1)) :
    (discard s).getReg .x31=BitVec.ofNat 64 n := by
  rw [(discard_pointers s).2,counter,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem discards_counter (count n : Nat) (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count)) :
    (discards count s).getReg .x31=BitVec.ofNat 64 n := by
  induction count generalizing s with
  | zero => exact counter
  | succ count ih =>
    rw [discards_succ]
    apply ih
    exact discard_counter s (n+count) (by simpa only [Nat.add_assoc] using counter)

def signWord (top desired : Word) : Word := if top=0 then 0 else desired

theorem signWord_eq (top desired : Word) :
    desired &&& (0-bitWord (wordSign top))=signWord top desired := by
  by_cases zero : top=0
  · subst top
    simp [wordSign,bitWord,signWord]
  · have flag : wordSign top=true := by simpa only [wordSign,bne_iff_ne] using zero
    rw [flag]
    change desired &&& (0-1 : Word)=signWord top desired
    rw [show (0-1 : Word)=BitVec.allOnes 64 by rfl,BitVec.and_allOnes,signWord,if_neg zero]

theorem header_memory (s : State) :
    (header s).mem=((s.setMem (s.getReg .x19-16) (s.getReg .x31)).setMem (s.getReg .x19-8)
      (signWord (s.getReg .x2) (s.getReg .x28))).mem := by
  have raw : (header s).mem=((s.setMem (s.getReg .x19-16) (s.getReg .x31)).setMem (s.getReg .x19-8)
      (s.getReg .x28 &&& (0-(if (0 : Word).ult (s.getReg .x2) then 1 else 0)))).mem := by
    simp [header,headerBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setMem,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]
    rfl
  rw [normalized_sign,signWord_eq] at raw
  exact raw

theorem header_register (s : State) (r : Reg) (apart : r∉[.x3,.x20,.x28]) :
    (header s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem header_pointer (s : State) : (header s).getReg .x20=s.getReg .x19 := by
  simp [header,headerBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12]

theorem header_pc (s : State) : (header s).pc=s.pc+24 := by
  simp [header,headerBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

end HermiteSVP.Lll.Digit32Trim
