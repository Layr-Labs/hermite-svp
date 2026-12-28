import Submission.CellMachineSetup64
import Submission.CellNegative64

/-! Address a physical cell and test its integer sign, preserving the heap. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellTest64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellIndex64 CellMachineCall64 ControlLoop64

def prepared (operand : Operand) (s : State) : State := pointerState operand.index operand.kind .destination s
def state (operand : Operand) (s : State) : State := CellNegative64.state (prepared operand s)

structure Code (whole : Image) (start : Nat) (operand : Operand) : Prop where
  small : start+operand.index.block.length+18<2^40
  pointer : ∀i (hi : i < (pointerBlock operand.index operand.kind .destination).length),
    (whole.code[start+i]?).bind decodeInstruction=some (.base (pointerBlock operand.index operand.kind .destination)[i])
  negative : ∀i<7,whole.code[start+operand.index.block.length+11+i]?=CellNegative64.image.code[i]?

theorem prepared_pointer (operand : Operand) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    (prepared operand s).getReg .x20=(operand.cell s).pointer heap := by
  have result := Setup.pointer_value operand .destination s heap base
  simpa only [Setup.pointer_state,CellAddress64.Argument.reg,prepared] using result

theorem prepared_memory (operand : Operand) (s : State) : (prepared operand s).mem=s.mem :=
  pointer_memory _ _ _ _

theorem state_memory (operand : Operand) (s : State) : (state operand s).mem=s.mem :=
  (CellNegative64.state_memory _).trans (prepared_memory operand s)

theorem state_register (operand : Operand) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x20,.x21,.x31]) : (state operand s).getReg r=s.getReg r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at apart
  apply Eq.trans (CellNegative64.state_register _ r (by simpa using And.intro apart.1 (And.intro apart.2.1 apart.2.2.1)))
  apply pointer_register operand.index operand.kind .destination s r
  exact ⟨apart.2.2.2.2.1,apart.2.2.2.2.2,apart.2.2.2.1⟩

theorem state_value (operand : Operand) (s : State) (heap : Nat) (values : Heap)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (placed : (operand.cell s).placed)
    (realizes : Realizes s heap values) :
    (state operand s).getReg .x2=if values (operand.cell s)<0 then 1 else 0 := by
  have before := realizes_of_memory realizes (prepared_memory operand s)
  have pointer := prepared_pointer operand s heap base
  have valid : Digit32Cell.Valid (prepared operand s) ((prepared operand s).getReg .x20) operand.kind.capacity := by
    rw [pointer]
    exact (before (operand.cell s) placed).1
  have result := CellNegative64.state_value (prepared operand s) operand.kind.capacity valid
  rw [pointer] at result
  have equal : Digit32Cell.value (prepared operand s) ((operand.cell s).pointer heap)=values (operand.cell s) :=
    (before (operand.cell s) placed).2
  simpa only [equal,state] using result

theorem prepared_pc (operand : Operand) (s : State) (start : Nat) (pc : s.pc=pcAt start) :
    (prepared operand s).pc=pcAt (start+operand.index.block.length+11) := by
  rw [prepared,pointer_pc,pc,pc_add]
  simp only [Nat.add_assoc]

theorem state_pc (operand : Operand) (s : State) (start : Nat) (pc : s.pc=pcAt start) :
    (state operand s).pc=pcAt (start+operand.index.block.length+18) := by
  rw [state,CellNegative64.state_pc,prepared_pc operand s start pc]
  rw [show pcAt (start+operand.index.block.length+11)+28=pcAt (start+operand.index.block.length+11+7) from pc_add _ 7]

theorem access {whole : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access whole regions heap) (operand : Operand) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (placed : (operand.cell s).placed) :
    CellNegative64.Access whole regions (prepared operand s) := by
  have pointer := prepared_pointer operand s heap base
  have length := ports.length (operand.cell s) placed
  have sign := ports.sign (operand.cell s) placed
  have digit := ports.digit (operand.cell s) placed 0 (CellPorts64.capacity_positive operand.kind)
  have zero : Digit32MemorySplice.atOffset ((operand.cell s).pointer heap) 0=(operand.cell s).pointer heap := by
    simp [Digit32MemorySplice.atOffset]
  rw [zero] at digit
  constructor
  · intro offset member
    rw [pointer]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · simpa using digit.1
    · exact sign.1
    · exact length.1
  · intro offset member
    rw [pointer]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · simpa using digit.2.2
    · exact sign.2.2
    · exact length.2.2

theorem run_at {whole : Image} {regions : Option MemoryRegions} {start heap : Nat} {operand : Operand}
    (code : Code whole start operand) (ports : CellPorts64.Access whole regions heap)
    (s : State) (pc : s.pc=pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (placed : (operand.cell s).placed) :
    Cps whole regions s (state operand s) (operand.index.block.length+18) (operand.index.block.length+19) := by
  have first := pointer_at operand.index operand.kind .destination whole regions start heap
    (by rw [pointer_length];have := code.small;omega) code.pointer s pc base (index_reads operand.index ports)
  have second : Cps whole regions (prepared operand s) (state operand s) 7 7 := by
    intro fuel
    exact CellNegative64.run_at whole (start+operand.index.block.length+11) (by have := code.small;omega)
      code.negative (prepared operand s) (prepared_pc operand s start pc) fuel regions (access ports operand s base placed)
  simpa only [Nat.add_assoc] using first.trans second

end HermiteSVP.Lll.CellTest64
