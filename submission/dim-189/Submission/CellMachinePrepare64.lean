import Submission.CellMachineTypes64
import Submission.CellInvokeSmall64
import Submission.CellAbs64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic
open CellLayout64 CellHeap64 CellControl64 CellIndex64

theorem scalar_control_stable (atom : Scalar) (s t : State) (heap : Nat)
    (sourceBase : s.getReg .x29=BitVec.ofNat 64 heap) (targetBase : t.getReg .x29=BitVec.ofNat 64 heap)
    (frame : ControlFrame s t heap) : atom.evalWord t=atom.evalWord s := by
  cases atom with
  | literal value => rfl
  | control slot delta =>
    rw [Scalar.evalWord,Scalar.evalWord,ControlLoop64.slot_address t heap slot.val targetBase slot.isLt,
      ControlLoop64.slot_address s heap slot.val sourceBase slot.isLt,frame slot.val slot.isLt]

theorem index_control_stable (index : Index) (s t : State) (heap : Nat)
    (sourceBase : s.getReg .x29=BitVec.ofNat 64 heap) (targetBase : t.getReg .x29=BitVec.ofNat 64 heap)
    (frame : ControlFrame s t heap) : index.evalWord t=index.evalWord s := by
  cases index with
  | scalar atom => exact scalar_control_stable atom s t heap sourceBase targetBase frame
  | matrix row col => simp only [Index.evalWord,scalar_control_stable row s t heap sourceBase targetBase frame,
      scalar_control_stable col s t heap sourceBase targetBase frame]

theorem Operand.cell_control_stable (operand : Operand) (s t : State) (heap : Nat)
    (sourceBase : s.getReg .x29=BitVec.ofNat 64 heap) (targetBase : t.getReg .x29=BitVec.ofNat 64 heap)
    (frame : ControlFrame s t heap) : operand.cell t=operand.cell s := by
  simp only [Operand.cell,index_control_stable operand.index s t heap sourceBase targetBase frame]

theorem Call.concrete_control_stable (call : Call) (s t : State) (heap : Nat)
    (sourceBase : s.getReg .x29=BitVec.ofNat 64 heap) (targetBase : t.getReg .x29=BitVec.ofNat 64 heap)
    (frame : ControlFrame s t heap) : call.concrete t=call.concrete s := by
  cases call <;> simp only [Call.concrete,Operand.cell_control_stable _ s t heap sourceBase targetBase frame]

theorem Call.prepared_memory (call : Call) (s : State) : (call.prepared s).mem=s.mem := setup_memory call.setups s
theorem Call.prepared_register (call : Call) (s : State) (reg : Reg) (kept : reg=.x29 ∨ reg=.x30) :
    (call.prepared s).getReg reg=s.getReg reg := setup_persistent call.setups s reg kept
theorem Call.prepared_cell (call : Call) (operand : Operand) (s : State) :
    operand.cell (call.prepared s)=operand.cell s := setup_cell call.setups operand s
theorem Call.prepared_concrete (call : Call) (s : State) : call.concrete (call.prepared s)=call.concrete s := by
  cases call <;> simp only [Call.concrete,Call.prepared_cell]
theorem Call.prepared_length (call : Call) (s : State) (address : Word) :
    Digit32Cell.usedLength (call.prepared s) address=Digit32Cell.usedLength s address := by
  simp only [Digit32Cell.usedLength,MachineState.getMem,call.prepared_memory]
theorem Call.prepared_realizes (call : Call) {s : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) : Realizes (call.prepared s) heap values :=
  realizes_of_memory realizes (call.prepared_memory s)

theorem Call.prepared_output (call : Call) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    (call.prepared s).getReg .x20=(call.target.cell s).pointer heap := by
  cases call with
  | small target value =>
    exact setup_pointer [] [.small value] target .destination s heap base (by intros;simp_all [Setup.Preserves,CellAddress64.Argument.reg])
  | copy target source => exact setup_pointer [.pointer source .left] [] target .destination s heap base (by simp)
  | mul target left right | add target left right | sub target left right =>
    exact setup_pointer [.pointer left .left,.pointer right .right] [] target .destination s heap base (by simp)
  | floor target left right =>
    exact setup_pointer [.pointer left .left,.pointer right .right] [.workspace] target .destination s heap base
      (by intros;simp_all [Setup.Preserves,CellAddress64.Argument.reg])
  | abs target => exact setup_pointer [] [] target .destination s heap base (by simp)

theorem prepared_copy_source (target source : Operand) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    ((Call.copy target source).prepared s).getReg .x18=(source.cell s).pointer heap :=
  setup_pointer [] [.pointer target .destination] source .left s heap base
    (by intros;simp_all [Setup.Preserves,CellAddress64.Argument.reg])

theorem binary_pointers (target left right : Operand) (after : List Setup) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (leftKept : ∀setup∈after,setup.Preserves .x18) (rightKept : ∀setup∈after,setup.Preserves .x19) :
    (setupState ([.pointer left .left,.pointer right .right,.pointer target .destination]++after) s).getReg .x18=(left.cell s).pointer heap ∧
    (setupState ([.pointer left .left,.pointer right .right,.pointer target .destination]++after) s).getReg .x19=(right.cell s).pointer heap := by
  constructor
  · apply setup_pointer [] ([Setup.pointer right .right,Setup.pointer target .destination]++after) left .left s heap base
    intro setup member
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with ((rfl|rfl)|member)
    · simp [Setup.Preserves,CellAddress64.Argument.reg]
    · simp [Setup.Preserves,CellAddress64.Argument.reg]
    · exact leftKept setup member
  · apply setup_pointer [.pointer left .left] ([Setup.pointer target .destination]++after) right .right s heap base
    intro setup member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with rfl|member
    · simp [Setup.Preserves,CellAddress64.Argument.reg]
    · exact rightKept setup member

theorem prepared_binary (call : Call) (target left right : Operand)
    (which : call=.mul target left right ∨ call=.add target left right ∨ call=.sub target left right ∨ call=.floor target left right)
    (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    (call.prepared s).getReg .x18=(left.cell s).pointer heap ∧ (call.prepared s).getReg .x19=(right.cell s).pointer heap := by
  rcases which with rfl|rfl|rfl|rfl
  · exact binary_pointers target left right [] s heap base (by simp) (by simp)
  · exact binary_pointers target left right [] s heap base (by simp) (by simp)
  · exact binary_pointers target left right [] s heap base (by simp) (by simp)
  · exact binary_pointers target left right [.workspace] s heap base
      (by intros;simp_all [Setup.Preserves]) (by intros;simp_all [Setup.Preserves])

theorem prepared_small (target : Operand) (value : Nat) (small : value≤3) (s : State) :
    ((Call.small target value).prepared s).getReg .x10=BitVec.ofNat 64 value := by
  change (setupState [.pointer target .destination,.small value] s).getReg .x10=_
  rw [setup_cons,setup_cons]
  change 0#64+signExtend12 (BitVec.ofNat 12 value)=BitVec.ofNat 64 value
  rw [BitVec.zero_add]
  interval_cases value <;> rfl

theorem prepared_workspace (target left right : Operand) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    ((Call.floor target left right).prepared s).getReg .x17=BitVec.ofNat 64 (heap+512) := by
  let before := setupState [.pointer left .left,.pointer right .right,.pointer target .destination] s
  change (setupState ([.pointer left .left,.pointer right .right,.pointer target .destination]++[.workspace]) s).getReg .x17=_
  rw [setup_append,setup_cons]
  change before.getReg .x29+signExtend12 512=_
  rw [show before.getReg .x29=s.getReg .x29 from setup_persistent _ s .x29 (Or.inl rfl),base]
  change BitVec.ofNat 64 heap+BitVec.ofNat 64 512=_
  rw [← BitVec.ofNat_add]

theorem Call.prepared_pc (call : Call) (s : State) (start : Nat) (pc : s.pc=ControlLoop64.pcAt start) :
    (call.prepared s).pc=ControlLoop64.pcAt (start+call.steps) := by
  rw [Call.prepared,setup_pc,pc,ControlLoop64.pc_add]
  rfl

theorem Call.prepare_at (call : Call) (image : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+call.steps<2^40)
    (placed : ∀i (hi : i<call.steps),
      (image.code[start+i]?).bind decodeInstruction=some (.base call.block[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access image regions heap) :
    ControlLoop64.Cps image regions s (call.prepared s) call.steps call.cycles :=
  setup_at call.setups image regions start heap bounded placed s pc base ports

theorem Call.complete_prepared (call : Call) (image : Image) (regions : Option MemoryRegions)
    (caller heap : Nat) (s t : State) (values : Heap) (steps cycles : Nat)
    (beforeExecution : ControlLoop64.Cps image regions s (call.prepared s) call.steps call.cycles)
    (result : CellCall64.Result image regions caller heap (call.prepared s) t values steps cycles) :
    CellCall64.Result image regions caller heap s t values (call.steps+steps) (call.cycles+cycles) := by
  refine ⟨beforeExecution.trans result.execution,result.pc,result.realizes,
    (of_memory (call.prepared_memory s)).trans result.controls,?_⟩
  intro reg kept
  exact (result.registers reg kept).trans (call.prepared_register s reg kept)

end HermiteSVP.Lll.CellMachineCall64
