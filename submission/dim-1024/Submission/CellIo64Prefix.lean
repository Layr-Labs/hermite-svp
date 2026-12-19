import Submission.CellIo64Address
import Submission.CellStaging64

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellLayout64 CellControl64 CellIndex64

def inputIndex : Index := .matrix (.control ⟨6,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)
def outputIndex : Index := .matrix (.literal 0) (.control ⟨7,by decide⟩ 0)
def inputPrefixBlock : List Instr := Address.inputBlock++pointerBlock inputIndex .basis .destination
def outputPrefixBlock : List Instr := pointerBlock outputIndex .basis .left++Address.outputBlock
def inputPrepared (s : State) : State := pointerState inputIndex .basis .destination (Address.inputState s)
def outputPrepared (s : State) : State := Address.outputState (pointerState outputIndex .basis .left s)

theorem inputPrefix_runBlock (s : State) : runBlock inputPrefixBlock s=inputPrepared s := by
  rw [inputPrefixBlock,append_state,pointer_runBlock]
  rfl
theorem outputPrefix_runBlock (s : State) : runBlock outputPrefixBlock s=outputPrepared s := by
  rw [outputPrefixBlock,append_state,pointer_runBlock]
  rfl
theorem inputPrepared_memory (s : State) : (inputPrepared s).mem=s.mem :=
  (pointer_memory inputIndex .basis .destination _).trans (Address.input_memory s)
theorem outputPrepared_memory (s : State) : (outputPrepared s).mem=s.mem :=
  (Address.output_memory _).trans (pointer_memory outputIndex .basis .left s)
theorem inputPrepared_register (s : State) (r : Reg) (apart : r∉[.x18,.x20,.x21,.x31]) :
    (inputPrepared s).getReg r=s.getReg r := by
  apply (pointer_register inputIndex .basis .destination _ r (by simp_all [CellAddress64.Argument.reg])).trans
  exact Address.input_register s r (by simp_all)
theorem outputPrepared_register (s : State) (r : Reg) (apart : r∉[.x18,.x20,.x21,.x31]) :
    (outputPrepared s).getReg r=s.getReg r := by
  apply (Address.output_register _ r (by simp_all)).trans
  exact pointer_register outputIndex .basis .left s r (by simp_all [CellAddress64.Argument.reg])

theorem inputPrepared_pc (s : State) : (inputPrepared s).pc=s.pc+92 := by
  rw [inputPrepared,pointer_pc,Address.input_pc,BitVec.add_assoc]
  rfl
theorem outputPrepared_pc (s : State) : (outputPrepared s).pc=s.pc+76 := by
  rw [outputPrepared,Address.output_pc,pointer_pc,BitVec.add_assoc]
  rfl

theorem inputIndex_value (s : State) (i j : Nat)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) : inputIndex.evalWord s=BitVec.ofNat 64 (1024*i+j) := by
  apply Index.matrix_nat
  · change s.getMem (s.getReg .x29+48)+0#64=BitVec.ofNat 64 i
    simpa only [BitVec.add_zero] using row
  · change s.getMem (s.getReg .x29+56)+0#64=BitVec.ofNat 64 j
    simpa only [BitVec.add_zero] using column
theorem outputIndex_value (s : State) (j : Nat)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) : outputIndex.evalWord s=BitVec.ofNat 64 j := by
  have value := Index.matrix_nat (.literal 0) (.control ⟨7,by decide⟩ 0) s 0 j rfl
    (by change s.getMem (s.getReg .x29+56)+0#64=BitVec.ofNat 64 j
        simpa only [BitVec.add_zero] using column)
  simpa only [outputIndex,Nat.mul_zero,Nat.zero_add] using value

theorem inputPrepared_pointers (s : State) (heap base n i j : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) :
    (inputPrepared s).getReg .x18=inputAddress base n i j ∧
    (inputPrepared s).getReg .x20=(CellStaging64.basis i j).pointer heap := by
  constructor
  · rw [inputPrepared,pointer_register inputIndex .basis .destination _ .x18 (by decide)]
    exact Address.input_exact s base n i j source dimension row column
  · apply pointer_exact inputIndex .basis .destination (Address.inputState s) heap (1024*i+j)
    · exact (Address.input_register s .x29 (by decide)).trans global
    · apply inputIndex_value
      · rw [Address.input_register s .x29 (by decide)]
        exact row
      · rw [Address.input_register s .x29 (by decide)]
        exact column

theorem outputPrepared_pointers (s : State) (heap base j : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) :
    (outputPrepared s).getReg .x18=(CellStaging64.basis 0 j).pointer heap ∧
    (outputPrepared s).getReg .x20=outputAddress base j := by
  constructor
  · rw [outputPrepared,Address.output_register _ .x18 (by decide)]
    have pointer := pointer_exact outputIndex .basis .left s heap j global (outputIndex_value s j column)
    change (pointerState outputIndex .basis .left s).getReg .x18=(Cell.mk .basis j).pointer heap at pointer
    simpa only [CellStaging64.basis,Nat.mul_zero,Nat.zero_add] using pointer
  · apply Address.output_exact
    · rw [pointer_register outputIndex .basis .left s .x29 (by decide)]
      exact congrArg (fun mem => mem (s.getReg .x29+8)) (pointer_memory outputIndex .basis .left s) |>.trans destination
    · rw [pointer_register outputIndex .basis .left s .x29 (by decide)]
      exact congrArg (fun mem => mem (s.getReg .x29+56)) (pointer_memory outputIndex .basis .left s) |>.trans column

private theorem index_reads (index : Index) {whole : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access whole regions heap) : index.Reads whole regions heap := by
  have atom (scalar : Scalar) : scalar.Reads whole regions heap := by
    cases scalar with
    | literal value => trivial
    | control slot delta => exact control_read ports slot.val slot.isLt
  cases index with
  | scalar scalar => exact atom scalar
  | matrix row col => exact ⟨atom row,atom col⟩

theorem inputPrefix_at (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+23<2^40) (placed : ∀i (inside : i<23),
      (whole.code[start+i]?).bind decodeInstruction=some (.base inputPrefixBlock[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) :
    ControlLoop64.Cps whole regions s (inputPrepared s) 23 25 := by
  have advances : ∀instr∈inputPrefixBlock,Advances instr := by
    intro instr member
    simp only [inputPrefixBlock,pointerBlock,List.mem_append] at member
    rcases member with first|(index|address)
    · exact SignedControl.advances_of_all Address.inputBlock (by rfl) instr first
    · exact inputIndex.advances instr index
    · exact pureRegister_pc instr (CellAddress64.pure .basis .destination instr address)
  have safe : Safe whole regions inputPrefixBlock s := by
    apply FixedMemorySafety.safe_append
    · exact Address.input_safe whole regions heap s global ports
    · apply FixedMemorySafety.safe_append
      · exact inputIndex.safe whole regions heap _ ((Address.input_register s .x29 (by decide)).trans global) (index_reads inputIndex ports)
      · exact FixedMemorySafety.pure_safe whole regions _ _ (List.all_eq_true.mpr (CellAddress64.pure .basis .destination))
  intro fuel
  have run := block_at inputPrefixBlock advances whole start bounded placed s pc fuel regions safe
  rw [inputPrefix_runBlock] at run
  exact run

theorem outputPrefix_at (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+19<2^40) (placed : ∀i (inside : i<19),
      (whole.code[start+i]?).bind decodeInstruction=some (.base outputPrefixBlock[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) :
    ControlLoop64.Cps whole regions s (outputPrepared s) 19 20 := by
  have advances : ∀instr∈outputPrefixBlock,Advances instr := by
    intro instr member
    simp only [outputPrefixBlock,pointerBlock,List.mem_append] at member
    rcases member with (index|address)|last
    · exact outputIndex.advances instr index
    · exact pureRegister_pc instr (CellAddress64.pure .basis .left instr address)
    · exact SignedControl.advances_of_all Address.outputBlock (by rfl) instr last
  have safe : Safe whole regions outputPrefixBlock s := by
    apply FixedMemorySafety.safe_append
    · apply FixedMemorySafety.safe_append
      · exact outputIndex.safe whole regions heap s global (index_reads outputIndex ports)
      · exact FixedMemorySafety.pure_safe whole regions _ _ (List.all_eq_true.mpr (CellAddress64.pure .basis .left))
    · rw [pointer_runBlock]
      exact Address.output_safe whole regions heap _ ((pointer_register outputIndex .basis .left s .x29 (by decide)).trans global) ports
  intro fuel
  have run := block_at outputPrefixBlock advances whole start bounded placed s pc fuel regions safe
  rw [outputPrefix_runBlock] at run
  exact run

end HermiteSVP.Lll.CellIo64
