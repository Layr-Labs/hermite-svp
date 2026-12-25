import Submission.CellIndex64Pointer
import Submission.CellPorts64

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 CellIndex64

structure Operand where
  kind : Kind
  index : Index

def Operand.cell (operand : Operand) (s : State) : Cell :=
  ⟨operand.kind,(operand.index.evalWord s).toNat⟩

theorem index_stable (index : Index) (s t : State)
    (memory : t.mem=s.mem) (base : t.getReg .x29=s.getReg .x29) : index.evalWord t=index.evalWord s := by
  cases index with
  | scalar atom => exact atom.evalWord_of_memory s t memory base
  | matrix row col => simp only [Index.evalWord,row.evalWord_of_memory s t memory base,col.evalWord_of_memory s t memory base]

theorem Operand.cell_stable (operand : Operand) (s t : State)
    (memory : t.mem=s.mem) (base : t.getReg .x29=s.getReg .x29) : operand.cell t=operand.cell s := by
  simp only [Operand.cell,index_stable operand.index s t memory base]

theorem Operand.cell_eq (operand : Operand) (s : State) (index : Nat) (small : index<2^64)
    (value : operand.index.evalWord s=BitVec.ofNat 64 index) : operand.cell s=⟨operand.kind,index⟩ := by
  simp only [Operand.cell,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

inductive Setup where
  | pointer (operand : Operand) (argument : CellAddress64.Argument)
  | small (value : Nat)
  | workspace

def Setup.block : Setup → List Instr
  | .pointer operand argument => pointerBlock operand.index operand.kind argument
  | .small value => [.ADDI .x10 .x0 (BitVec.ofNat 12 value)]
  | .workspace => [.ADDI .x17 .x29 512]
def Setup.state (setup : Setup) (s : State) : State := runBlock setup.block s
def Setup.cycles : Setup → Nat
  | .pointer operand _ => operand.index.block.length+12
  | _ => 1
def Setup.Preserves (setup : Setup) (reg : Reg) : Prop := match setup with
  | .pointer _ argument => reg≠.x21 ∧ reg≠.x31 ∧ reg≠argument.reg
  | .small _ => reg≠.x10
  | .workspace => reg≠.x17

theorem Setup.pointer_state (operand : Operand) (argument : CellAddress64.Argument) (s : State) :
    (Setup.pointer operand argument).state s=pointerState operand.index operand.kind argument s :=
  pointer_runBlock operand.index operand.kind argument s

theorem Setup.memory (setup : Setup) (s : State) : (setup.state s).mem=s.mem := by
  cases setup with
  | pointer operand argument => rw [pointer_state];exact pointer_memory _ _ _ _
  | small value => rfl
  | workspace => rfl

theorem Setup.register (setup : Setup) (s : State) (reg : Reg) (preserved : setup.Preserves reg) :
    (setup.state s).getReg reg=s.getReg reg := by
  cases setup with
  | pointer operand argument => rw [pointer_state];exact pointer_register _ _ _ _ _ preserved
  | small value => cases reg <;> simp [Preserves] at preserved <;> rfl
  | workspace => cases reg <;> simp [Preserves] at preserved <;> rfl

theorem Setup.persistent (setup : Setup) (reg : Reg) (kept : reg=.x29 ∨ reg=.x30) : setup.Preserves reg := by
  cases setup with
  | pointer operand argument => cases argument <;> rcases kept with rfl|rfl <;> simp [Preserves,CellAddress64.Argument.reg]
  | small value => rcases kept with rfl|rfl <;> simp [Preserves]
  | workspace => rcases kept with rfl|rfl <;> simp [Preserves]

theorem Setup.pointer_value (operand : Operand) (argument : CellAddress64.Argument) (s : State)
    (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    ((Setup.pointer operand argument).state s).getReg argument.reg=(operand.cell s).pointer heap := by
  rw [pointer_state]
  apply pointer_exact operand.index operand.kind argument s heap _ base
  simp

theorem Setup.advances (setup : Setup) : ∀instr∈setup.block,Advances instr := by
  intro instr member
  cases setup with
  | pointer operand argument =>
    simp only [block,pointerBlock,List.mem_append] at member
    rcases member with left|right
    · exact operand.index.advances instr left
    · exact pureRegister_pc instr (CellAddress64.pure _ _ instr right)
  | small value => simp only [block,List.mem_singleton] at member;subst instr;intro s;rfl
  | workspace => simp only [block,List.mem_singleton] at member;subst instr;intro s;rfl

theorem Setup.cycle_sum (setup : Setup) :
    (setup.block.map (fun instr => instructionCycles (.base instr))).sum=setup.cycles := by
  cases setup with
  | pointer operand argument => exact pointer_cycles _ _ _
  | small value => rfl
  | workspace => rfl

theorem scalar_reads (atom : Scalar) {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access image regions heap) : atom.Reads image regions heap := by
  cases atom with
  | literal immediate => trivial
  | control slot delta =>
    have read := ports.words (8*slot.val) (by have h:=slot.isLt;unfold scratchBytes;omega) (by omega)
    exact ⟨read.1,read.2.2⟩

theorem index_reads (index : Index) {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (ports : CellPorts64.Access image regions heap) : index.Reads image regions heap := by
  cases index with
  | scalar atom => exact scalar_reads atom ports
  | matrix row col => exact ⟨scalar_reads row ports,scalar_reads col ports⟩

theorem Setup.safe (setup : Setup) (image : Image) (regions : Option MemoryRegions) (heap : Nat)
    (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap) (ports : CellPorts64.Access image regions heap) :
    Safe image regions setup.block s := by
  cases setup with
  | pointer operand argument =>
    apply FixedMemorySafety.safe_append
    · exact operand.index.safe image regions heap s base (index_reads operand.index ports)
    · exact FixedMemorySafety.pure_safe image regions _ _ (List.all_eq_true.mpr (CellAddress64.pure _ _))
  | small value => exact FixedMemorySafety.pure_safe image regions _ _ (by simp [block,pureRegister])
  | workspace => exact FixedMemorySafety.pure_safe image regions _ _ (by simp [block,pureRegister])

def setupBlock (setups : List Setup) : List Instr := setups.flatMap Setup.block
def setupState (setups : List Setup) (s : State) : State := runBlock (setupBlock setups) s
def setupCycles (setups : List Setup) : Nat := (setups.map Setup.cycles).sum

theorem setup_cons (setup : Setup) (rest : List Setup) (s : State) :
    setupState (setup::rest) s=setupState rest (setup.state s) := by
  simp only [setupState,setupBlock,List.flatMap_cons,append_state,Setup.state]

theorem setup_append (left right : List Setup) (s : State) :
    setupState (left++right) s=setupState right (setupState left s) := by
  simp only [setupState,setupBlock,List.flatMap_append,append_state]

theorem setup_memory (setups : List Setup) (s : State) : (setupState setups s).mem=s.mem := by
  induction setups generalizing s with
  | nil => rfl
  | cons first rest ih => rw [setup_cons,ih,first.memory]

theorem setup_register (setups : List Setup) (s : State) (reg : Reg)
    (preserved : ∀setup∈setups,setup.Preserves reg) :
    (setupState setups s).getReg reg=s.getReg reg := by
  induction setups generalizing s with
  | nil => rfl
  | cons first rest ih =>
    rw [setup_cons,ih _ (by intro setup member;exact preserved setup (by simp [member])),
      first.register s reg (preserved first (by simp))]

theorem setup_persistent (setups : List Setup) (s : State) (reg : Reg) (kept : reg=.x29 ∨ reg=.x30) :
    (setupState setups s).getReg reg=s.getReg reg :=
  setup_register setups s reg (fun setup _ => setup.persistent reg kept)

theorem setup_cell (setups : List Setup) (operand : Operand) (s : State) :
    operand.cell (setupState setups s)=operand.cell s :=
  operand.cell_stable s _ (setup_memory setups s) (setup_persistent setups s .x29 (Or.inl rfl))

theorem setup_pointer (left right : List Setup) (operand : Operand) (argument : CellAddress64.Argument)
    (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (preserved : ∀setup∈right,setup.Preserves argument.reg) :
    (setupState (left++Setup.pointer operand argument::right) s).getReg argument.reg=(operand.cell s).pointer heap := by
  rw [setup_append,setup_cons,setup_register _ _ _ preserved,
    Setup.pointer_value operand argument _ heap ((setup_persistent left s .x29 (Or.inl rfl)).trans base),
    setup_cell]

theorem setup_advances (setups : List Setup) : ∀instr∈setupBlock setups,Advances instr := by
  intro instr member
  obtain ⟨setup,_,inside⟩ := List.mem_flatMap.mp member
  exact setup.advances instr inside

theorem setup_cycle_sum (setups : List Setup) :
    ((setupBlock setups).map (fun instr => instructionCycles (.base instr))).sum=setupCycles setups := by
  induction setups with
  | nil => rfl
  | cons first rest ih =>
    rw [show setupBlock (first::rest)=first.block++setupBlock rest from rfl,
      List.map_append,List.sum_append,first.cycle_sum,ih]
    rfl

theorem setup_pc (setups : List Setup) (s : State) :
    (setupState setups s).pc=s.pc+BitVec.ofNat 64 (4*(setupBlock setups).length) :=
  block_pc _ (setup_advances setups) s

theorem setup_safe (setups : List Setup) (image : Image) (regions : Option MemoryRegions) (heap : Nat)
    (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap) (ports : CellPorts64.Access image regions heap) :
    Safe image regions (setupBlock setups) s := by
  induction setups generalizing s with
  | nil => trivial
  | cons first rest ih =>
    apply FixedMemorySafety.safe_append
    · exact first.safe image regions heap s base ports
    · exact ih (first.state s) ((first.register s .x29 (first.persistent .x29 (Or.inl rfl))).trans base)

theorem setup_at (setups : List Setup) (image : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+(setupBlock setups).length<2^40)
    (placed : ∀i (hi : i<(setupBlock setups).length),
      (image.code[start+i]?).bind decodeInstruction=some (.base (setupBlock setups)[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access image regions heap) :
    ControlLoop64.Cps image regions s (setupState setups s) (setupBlock setups).length (setupCycles setups) := by
  intro fuel
  simpa only [setupState,setup_cycle_sum] using
    block_at _ (setup_advances setups) image start bounded placed s pc fuel regions (setup_safe setups image regions heap s base ports)

end HermiteSVP.Lll.CellMachineCall64
