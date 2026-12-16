import Submission.NativeInput
import Submission.Digit32Cell
import Submission.FixedMemorySafety
import Submission.SignedControl

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32InputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

/-- Decode an input coordinate of magnitude less than 2^32 into one used digit. -/
def block : List Instr := [
  .LD .x10 .x18 0,.SRLI .x11 .x10 63,.SUB .x12 .x0 .x11,
  .XOR .x13 .x10 .x12,.SUB .x13 .x13 .x12,.SD .x20 .x13 0,
  .SD .x20 .x11 (-8),.ADDI .x14 .x0 1,.SD .x20 .x14 (-16)]
def image : Image := {code := [0x93503,0x3f55593,0x40b00633,0xc546b3,0x40c686b3,0xda3023,0xfeba3c23,0x100713,0xfeea3823],data := []}
def state (s : State) : State := runBlock block s
def word (s : State) : Word := s.getMem (s.getReg .x18)
def memoryState (s : State) : State :=
  ((s.setMem (s.getReg .x20) (word s).abs).setMem
    (s.getReg .x20-8) (BitVec.ofNat 64 (word s).msb.toNat)).setMem (s.getReg .x20-16) 1

theorem decode : image.code.map decodeInstruction=block.map (some ∘ Instruction.base) := by rfl
theorem state_register (s : State) (r : Reg) (apart : r∉[.x10,.x11,.x12,.x13,.x14]) :
    (state s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem state_pc (s : State) : (state s).pc=s.pc+36 :=
  block_pc block (SignedControl.advances_of_all _ (by rfl)) s
theorem state_memory (s : State) : (state s).mem=(memoryState s).mem := by
  have mag := NativeInput.magnitude_eq (word s)
  have sign := NativeInput.signBit_eq (word s)
  simp [NativeInput.magnitude,NativeInput.signBit,word,MachineState.getReg,MachineState.getMem] at mag sign
  rw [sign] at mag
  have minus8 : s.getReg .x20+signExtend12 (-8 : BitVec 12)=s.getReg .x20-8 := by
    rw [BitVec.sub_eq_add_neg];rfl
  have minus16 : s.getReg .x20+signExtend12 (-16 : BitVec 12)=s.getReg .x20-16 := by
    rw [BitVec.sub_eq_add_neg];rfl
  unfold memoryState
  rw [← minus8,← minus16]
  simp [state,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.setMem,MachineState.getMem,word,signExtend12,BitVec.add_assoc,mag,sign]

theorem header_separate (pointer : Word) : pointer≠pointer-8 ∧ pointer≠pointer-16 ∧ pointer-8≠pointer-16 := by
  constructor
  · bv_omega
  constructor <;> bv_omega
theorem state_length (s : State) : (state s).getMem (s.getReg .x20-16)=1 := by
  change (state s).mem _=_
  rw [state_memory]
  simp [memoryState,MachineState.setMem]
theorem state_sign (s : State) : (state s).getMem (s.getReg .x20-8)=BitVec.ofNat 64 (word s).msb.toNat := by
  change (state s).mem _=_
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (s.getReg .x20-8==s.getReg .x20-16)=false from beq_eq_false_iff_ne.mpr (header_separate _).2.2]
  simp
theorem state_digit (s : State) : (state s).getMem (s.getReg .x20)=(word s).abs := by
  change (state s).mem _=_
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (s.getReg .x20==s.getReg .x20-16)=false from beq_eq_false_iff_ne.mpr (header_separate _).2.1,
    show (s.getReg .x20==s.getReg .x20-8)=false from beq_eq_false_iff_ne.mpr (header_separate _).1]
  simp
theorem state_words (s : State) : Digit32Cell.words (state s) (s.getReg .x20)=[(word s).abs] := by
  unfold Digit32Cell.words Digit32Cell.usedLength
  rw [state_length]
  change [(state s).getMem (s.getReg .x20)]=_
  rw [state_digit]
theorem state_value (s : State) : Digit32Cell.value (state s) (s.getReg .x20)=(word s).toInt := by
  unfold Digit32Cell.value Digit32Cell.sign
  rw [state_words,state_sign]
  have exactWord := NativeInput.decoded_exact (word s)
  cases negative : (word s).msb <;>
    simp [Digit32Cell.signedValue,Digit32.value,NativeInput.decoded,LimbArithmetic.signedValue,
      LimbArithmetic.value,negative] at exactWord ⊢ <;> exact exactWord
theorem state_valid (s : State) (capacity : Nat) (room : 0<capacity)
    (small : (word s).abs.toNat<Digit32.base) : Digit32Cell.Valid (state s) (s.getReg .x20) capacity := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Digit32Cell.usedLength;rw [state_length];decide
  · unfold Digit32Cell.usedLength;rw [state_length];change 1≤capacity;omega
  · rw [state_words]
    intro w member
    have same : w=(word s).abs := by simpa using member
    exact same ▸ small
  · rw [state_words]
    by_cases zero : (word s).abs=0
    · exact Or.inl (congrArg (fun w : Word => [w]) zero)
    · exact Or.inr ⟨by simp,by simpa using zero⟩
  · rw [state_sign]
    cases (word s).msb <;> simp
theorem state_frame (s : State) (address : Word) (digit : address≠s.getReg .x20)
    (sign : address≠s.getReg .x20-8) (len : address≠s.getReg .x20-16) :
    (state s).getMem address=s.getMem address := by
  change (state s).mem address=s.mem address
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (address==s.getReg .x20-16)=false from beq_eq_false_iff_ne.mpr len,
    show (address==s.getReg .x20-8)=false from beq_eq_false_iff_ne.mpr sign,
    show (address==s.getReg .x20)=false from beq_eq_false_iff_ne.mpr digit]
  rfl

theorem run_at (whole : Image) (start : Nat) (bounded : start+9<2^40)
    (placed : ∀ i<9,whole.code[start+i]?=image.code[i]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (safe : Safe whole regions block s) :
    execute whole (9+fuel) s regions=(execute whole fuel (state s) regions).charge 9 := by
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded
    (by intro i hi;have small : i<9 := hi;rw [placed i small];interval_cases i <;> rfl) s pc fuel regions safe

end HermiteSVP.Lll.Digit32InputWord
