import Submission.Digit32InputWord

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
namespace HermiteSVP.Lll.CellSetSmall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def block : List Instr := [.ADDI .x2 .x0 1,.SD .x20 .x2 (-16),.SD .x20 .x0 (-8),.SD .x20 .x10 0]
def image : Image := {code := [0x100113,0xfe2a3823,0xfe0a3c23,0xaa3023],data := []}
def state (s : State) : State := runBlock block s
def memoryState (s : State) : State :=
  ((s.setMem (s.getReg .x20-16) 1).setMem (s.getReg .x20-8) 0).setMem (s.getReg .x20) (s.getReg .x10)
theorem decode : image.code.map decodeInstruction=block.map (some ∘ Instruction.base) := rfl
theorem state_register (s : State) (r : Reg) (apart : r≠.x2) : (state s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem state_pc (s : State) : (state s).pc=s.pc+16 :=
  block_pc block (SignedControl.advances_of_all _ (by rfl)) s
theorem state_memory (s : State) : (state s).mem=(memoryState s).mem := by
  simp [state,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.setMem,memoryState,signExtend12,BitVec.sub_eq_add_neg]
theorem state_digit (s : State) : (state s).getMem (s.getReg .x20)=s.getReg .x10 := by
  change (state s).mem _=_
  rw [state_memory]
  simp [memoryState,MachineState.setMem]
theorem state_sign (s : State) : (state s).getMem (s.getReg .x20-8)=0 := by
  change (state s).mem _=_
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (s.getReg .x20-8==s.getReg .x20)=false from
    beq_eq_false_iff_ne.mpr (Digit32InputWord.header_separate _).1.symm]
  simp
theorem state_length (s : State) : (state s).getMem (s.getReg .x20-16)=1 := by
  change (state s).mem _=_
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (s.getReg .x20-16==s.getReg .x20)=false from
      beq_eq_false_iff_ne.mpr (Digit32InputWord.header_separate _).2.1.symm,
    show (s.getReg .x20-16==s.getReg .x20-8)=false from
      beq_eq_false_iff_ne.mpr (Digit32InputWord.header_separate _).2.2.symm]
  simp
theorem state_words (s : State) : Digit32Cell.words (state s) (s.getReg .x20)=[s.getReg .x10] := by
  unfold Digit32Cell.words Digit32Cell.usedLength
  rw [state_length]
  change [(state s).getMem (s.getReg .x20)]=_
  rw [state_digit]
theorem state_value (s : State) : Digit32Cell.value (state s) (s.getReg .x20)=(s.getReg .x10).toNat := by
  unfold Digit32Cell.value Digit32Cell.sign
  rw [state_words,state_sign]
  simp [Digit32Cell.signedValue,Digit32.value]
theorem state_valid (s : State) (capacity : Nat) (positive : 0<capacity)
    (small : Digit32.Digit (s.getReg .x10)) : Digit32Cell.Valid (state s) (s.getReg .x20) capacity := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Digit32Cell.usedLength;rw [state_length];decide
  · unfold Digit32Cell.usedLength;rw [state_length];change 1≤capacity;omega
  · rw [state_words]
    intro w member
    have same : w=s.getReg .x10 := by simpa using member
    exact same ▸ small
  · rw [state_words]
    by_cases zero : s.getReg .x10=0
    · exact Or.inl (congrArg (fun w : Word => [w]) zero)
    · exact Or.inr ⟨by simp,by simpa using zero⟩
  · rw [state_sign];exact Or.inl rfl
theorem state_frame (s : State) (address : Word) (digit : address≠s.getReg .x20)
    (sign : address≠s.getReg .x20-8) (len : address≠s.getReg .x20-16) :
    (state s).getMem address=s.getMem address := by
  change (state s).mem address=s.mem address
  rw [state_memory]
  simp only [memoryState,MachineState.setMem]
  rw [show (address==s.getReg .x20)=false from beq_eq_false_iff_ne.mpr digit,
    show (address==s.getReg .x20-8)=false from beq_eq_false_iff_ne.mpr sign,
    show (address==s.getReg .x20-16)=false from beq_eq_false_iff_ne.mpr len]
  rfl
theorem run_at (whole : Image) (start : Nat) (bounded : start+4<2^40)
    (placed : ∀ i<4,whole.code[start+i]?=image.code[i]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (safe : Safe whole regions block s) :
    execute whole (4+fuel) s regions=(execute whole fuel (state s) regions).charge 4 := by
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded
    (by intro i hi;have small : i<4 := hi;rw [placed i small];interval_cases i <;> rfl) s pc fuel regions safe

end HermiteSVP.Lll.CellSetSmall64
