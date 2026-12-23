import Submission.NativeInput
import Submission.Digit32Cell
import Submission.FixedMemorySafety
import Submission.SignedControl

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32InputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32

theorem header_separate (pointer : Word) : pointer≠pointer-8 ∧ pointer≠pointer-16 ∧ pointer-8≠pointer-16 := by
  constructor
  · bv_omega
  constructor <;> bv_omega

/-- Decode a signed64 into two physical digits and a canonical 1/2 length. -/
def block : List Instr := [
  .LD .x10 .x18 0,.SRLI .x11 .x10 63,.SUB .x12 .x0 .x11,
  .XOR .x13 .x10 .x12,.SUB .x13 .x13 .x12,
  .SLLI .x14 .x13 32,.SRLI .x14 .x14 32,.SD .x20 .x14 0,
  .SRLI .x13 .x13 32,.SD .x20 .x13 8,.SLTU .x14 .x0 .x13,
  .ADDI .x14 .x14 1,.SD .x20 .x11 (-8),.SD .x20 .x14 (-16)]
def image : Image := {code := [0x93503,0x3f55593,0x40b00633,0xc546b3,0x40c686b3,0x2069713,0x2075713,0xea3023,0x206d693,0xda3423,0xd03733,0x170713,0xfeba3c23,0xfeea3823],data := []}
def state (s : State) : State := runBlock block s
def word (s : State) : Word := s.getMem (s.getReg .x18)
def lengthWord (w : Word) : Word := (if (0 : Word).ult (high w) then 1 else 0)+1
def packed (w : Word) : List Word := if high w=0 then [low w] else [low w,high w]
def memoryState (s : State) : State :=
  (((s.setMem (s.getReg .x20) (low (word s).abs)).setMem
    (s.getReg .x20+8) (high (word s).abs)).setMem
    (s.getReg .x20-8) (BitVec.ofNat 64 (word s).msb.toNat)).setMem (s.getReg .x20-16) (lengthWord (word s).abs)

theorem decode : image.code.map decodeInstruction=block.map (some ∘ Instruction.base) := by rfl
theorem state_register (s : State) (r : Reg) (apart : r∉[.x10,.x11,.x12,.x13,.x14]) :
    (state s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem state_pc (s : State) : (state s).pc=s.pc+56 :=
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
    MachineState.setPC,MachineState.setMem,MachineState.getMem,word,signExtend12,BitVec.add_assoc,mag,sign,
    low,high,lengthWord] <;> rfl

theorem state_header (s : State) :
    (state s).getMem (s.getReg .x20-16)=lengthWord (word s).abs ∧
    (state s).getMem (s.getReg .x20-8)=BitVec.ofNat 64 (word s).msb.toNat ∧
    (state s).getMem (s.getReg .x20)=low (word s).abs ∧
    (state s).getMem (s.getReg .x20+8)=high (word s).abs := by
  simp only [MachineState.getMem,state_memory,memoryState,MachineState.setMem,beq_iff_eq]
  have a : s.getReg .x20-8≠s.getReg .x20-16 := by bv_omega
  have b : s.getReg .x20≠s.getReg .x20-16 := by bv_omega
  have c : s.getReg .x20≠s.getReg .x20-8 := by bv_omega
  have d : s.getReg .x20≠s.getReg .x20+8 := by bv_omega
  have e : s.getReg .x20+8≠s.getReg .x20-16 := by bv_omega
  have f : s.getReg .x20+8≠s.getReg .x20-8 := by bv_omega
  simp only [a,b,c,d,e,f,ite_true,ite_false,true_and]

theorem length_eq (w : Word) : (lengthWord w).toNat=if high w=0 then 1 else 2 := by
  by_cases z : high w=0
  · rw [ite_eq_left z,lengthWord,z];rfl
  · have nz : (high w).toNat≠0 := by intro h;apply z;exact BitVec.eq_of_toNat_eq h
    have lit : (0:Word).ult (high w)=true := by
      rw [BitVec.ult_eq_decide,decide_eq_true_eq,show (0:Word).toNat=0 from rfl];omega
    rw [ite_eq_right z,lengthWord,lit];rfl

theorem state_words (s : State) : Digit32Cell.words (state s) (s.getReg .x20)=packed (word s).abs := by
  obtain ⟨len,_,lo,hi⟩ := state_header s
  unfold Digit32Cell.words Digit32Cell.usedLength
  rw [len,length_eq,packed]
  split
  · change [(state s).getMem (s.getReg .x20)]=_
    rw [lo]
  · change [(state s).getMem (s.getReg .x20),(state s).getMem (s.getReg .x20+8)]=_
    rw [lo,hi]

theorem packed_value (w : Word) : Digit32.value (packed w)=w.toNat := by
  have val : (low w).toNat+base*(high w).toNat=w.toNat := by
    rw [low_toNat,high_toNat,Nat.mod_add_div]
  unfold packed
  split
  · rename_i z
    simpa only [Digit32.value,z,show (0:Word).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero] using val
  · simpa only [Digit32.value,Nat.mul_zero,Nat.add_zero] using val

theorem state_value (s : State) : Digit32Cell.value (state s) (s.getReg .x20)=(word s).toInt := by
  unfold Digit32Cell.value Digit32Cell.sign
  rw [state_words,(state_header s).2.1]
  have exactWord := NativeInput.decoded_exact (word s)
  cases negative : (word s).msb <;>
    simp [Digit32Cell.signedValue,packed_value,NativeInput.decoded,LimbArithmetic.signedValue,
      LimbArithmetic.value,negative] at exactWord ⊢ <;> exact exactWord

theorem packed_valid (w : Word) : Digits (packed w) ∧ Digit32Cell.Canonical (packed w) := by
  have lo := low_digit w
  have hi := high_digit w
  unfold packed
  split
  · constructor
    · simpa [Digits] using lo
    · by_cases zero : low w=0
      · exact Or.inl (congrArg (fun a : Word => [a]) zero)
      · exact Or.inr ⟨by simp,by simpa using zero⟩
  · rename_i nz
    constructor
    · simpa [Digits] using And.intro lo hi
    · exact Or.inr ⟨by simp,by simpa using nz⟩

theorem state_valid (s : State) (capacity : Nat) (room : 2≤capacity) :
    Digit32Cell.Valid (state s) (s.getReg .x20) capacity := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Digit32Cell.usedLength,(state_header s).1,length_eq];split <;> decide
  · rw [Digit32Cell.usedLength,(state_header s).1,length_eq];split <;> omega
  · rw [state_words];exact (packed_valid _).1
  · rw [state_words];exact (packed_valid _).2
  · rw [(state_header s).2.1];cases (word s).msb <;> simp

theorem state_frame (s : State) (address : Word) (digit : address≠s.getReg .x20)
    (upper : address≠s.getReg .x20+8) (sign : address≠s.getReg .x20-8) (len : address≠s.getReg .x20-16) :
    (state s).getMem address=s.getMem address := by
  change (state s).mem address=s.mem address
  rw [state_memory]
  simp only [memoryState,MachineState.setMem,beq_iff_eq,digit,upper,sign,len,ite_false]

theorem run_at (whole : Image) (start : Nat) (bounded : start+14<2^40)
    (placed : ∀ i<14,whole.code[start+i]?=image.code[i]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (safe : Safe whole regions block s) :
    execute whole (14+fuel) s regions=(execute whole fuel (state s) regions).charge 14 := by
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded
    (by intro i hi;have small : i<14 := hi;rw [placed i small];interval_cases i <;> rfl) s pc fuel regions safe

end HermiteSVP.Lll.Digit32InputWord
