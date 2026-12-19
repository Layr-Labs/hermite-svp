import Submission.CellPorts64
import Submission.CellControl64
import Submission.Digit32TrimBinding

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellAbs64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice SignedMemory

/-- The controller clears the sign after copying a guard operand. -/
def block : List Instr := [.SD .x20 .x0 (-8)]
def image : Image := {code := [0xfe0a3c23],data := []}
def state (s : State) : State := execInstrBr s (.SD .x20 .x0 (-8))

theorem decode : image.code.map decodeInstruction=block.map (some ∘ Instruction.base) := rfl
theorem state_register (s : State) (r : Reg) : (state s).getReg r=s.getReg r := rfl
theorem state_pc (s : State) : (state s).pc=s.pc+4 := rfl
theorem state_memory (s : State) : (state s).mem=(s.setMem (s.getReg .x20-8) 0).mem := by
  simp [state,execInstrBr,MachineState.getReg,MachineState.setPC,MachineState.setMem,
    signExtend12,BitVec.sub_eq_add_neg]
theorem state_sign (s : State) : (state s).getMem (s.getReg .x20-8)=0 := by
  change (state s).mem _=_
  rw [state_memory]
  simp [MachineState.setMem]
theorem state_frame (s : State) (address : Word) (apart : address≠s.getReg .x20-8) :
    (state s).getMem address=s.getMem address := by
  change (state s).mem address=s.mem address
  rw [state_memory]
  simp only [MachineState.setMem]
  rw [show (address==s.getReg .x20-8)=false from beq_eq_false_iff_ne.mpr apart]
  rfl
theorem state_length (s : State) :
    Digit32Cell.usedLength (state s) (s.getReg .x20)=Digit32Cell.usedLength s (s.getReg .x20) := by
  unfold Digit32Cell.usedLength
  rw [state_frame s _ (Digit32InputWord.header_separate _).2.2.symm]

theorem state_words (s : State) (capacity : Nat)
    (valid : Digit32Cell.Valid s (s.getReg .x20) capacity)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*capacity≤2^64) :
    Digit32Cell.words (state s) (s.getReg .x20)=Digit32Cell.words s (s.getReg .x20) := by
  unfold Digit32Cell.words
  rw [state_length]
  apply readWords_of_frame
  intro i inside
  apply state_frame
  exact (Digit32TrimBinding.header_apart _ capacity i (inside.trans_le valid.fits) room space).2

theorem state_valid (s : State) (capacity : Nat)
    (valid : Digit32Cell.Valid s (s.getReg .x20) capacity)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*capacity≤2^64) :
    Digit32Cell.Valid (state s) (s.getReg .x20) capacity := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [state_length];exact valid.positive
  · rw [state_length];exact valid.fits
  · rw [state_words s capacity valid room space];exact valid.digits
  · rw [state_words s capacity valid room space];exact valid.canonical
  · rw [state_sign];exact Or.inl rfl

theorem state_value (s : State) (capacity : Nat)
    (valid : Digit32Cell.Valid s (s.getReg .x20) capacity)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*capacity≤2^64) :
    Digit32Cell.value (state s) (s.getReg .x20)=|Digit32Cell.value s (s.getReg .x20)| := by
  unfold Digit32Cell.value
  rw [state_words s capacity valid room space]
  have positive : Digit32Cell.sign (state s) (s.getReg .x20)=false := by
    unfold Digit32Cell.sign
    rw [state_sign]
    rfl
  rw [positive]
  cases sign : Digit32Cell.sign s (s.getReg .x20) <;> simp [Digit32Cell.signedValue]

theorem run_at (whole : Image) (start : Nat) (bounded : start+1<2^40)
    (placed : whole.code[start]?=image.code[0]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (access : CellSetSmall64Safety.Write whole regions (s.getReg .x20-8)) :
    execute whole (1+fuel) s regions=(execute whole fuel (state s) regions).charge 1 := by
  have store := CellSetSmall64Safety.store_ok whole regions s .x20 .x0 (-8)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using access)
  have safe : Safe whole regions block s := ⟨store.1,store.2,True.intro⟩
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded
    (by intro i hi;have index : i=0 := by change i<1 at hi;omega
        subst i;rw [Nat.add_zero,placed];rfl) s pc fuel regions safe

structure Result (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (s : State) (values : Heap) (target : Cell) : Prop where
  execution : ∀fuel,execute whole (1+fuel) s regions=(execute whole fuel (state s) regions).charge 1
  pc : (state s).pc=BitVec.ofNat 64 (4096+4*(start+1))
  realizes : Realizes (state s) heap (CellHeap64.assign values target |values target|)
  controls : ControlFrame s (state s) heap
  registers : ∀r,(state s).getReg r=s.getReg r
  frame : ∀address,address≠target.pointer heap-8 → (state s).getMem address=s.getMem address

theorem complete_at (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+1<2^40) (placed : whole.code[start]?=image.code[0]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (target : Cell) (targetPlaced : target.placed) (output : s.getReg .x20=target.pointer heap) :
    Result whole regions start heap s values target := by
  have prior := realizes target targetPlaced
  have room := CellPorts64.room_space target targetPlaced space target.kind.capacity (Nat.le_refl _)
  have valid := state_valid s target.kind.capacity (by rw [output];exact prior.1) (by rw [output];exact room.1) (by rw [output];exact room.2)
  have value := state_value s target.kind.capacity (by rw [output];exact prior.1) (by rw [output];exact room.1) (by rw [output];exact room.2)
  rw [output] at valid value
  have exactValue : CellHeap64.value (state s) heap target=|values target| := by
    rw [CellHeap64.value,value]
    exact congrArg abs prior.2
  have frame : ∀address,(∀i<target.kind.capacity,address≠atOffset (target.pointer heap) i) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 →
      (state s).getMem address=s.getMem address := by
    intro address _ _ apart
    apply state_frame
    rw [output]
    exact apart
  refine ⟨?_,?_,realizes.assign target _ valid exactValue
    (fun cell allocated different => frame_of_output space targetPlaced allocated different frame),
    of_output space targetPlaced frame,state_register s,?_⟩
  · intro fuel
    apply run_at whole start bounded placed s pc fuel regions
    rw [output]
    exact (ports.sign target targetPlaced).2
  · rw [state_pc,pc]
    change BitVec.ofNat 64 (4096+4*start)+BitVec.ofNat 64 4=_
    rw [← BitVec.ofNat_add]
    congr 1
  · intro address apart
    apply state_frame
    rw [output]
    exact apart

end HermiteSVP.Lll.CellAbs64
