import Submission.ControlLoop64Execution
import Submission.CellAddress64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellIndex64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellControl64

inductive Scalar where
  | literal (value : BitVec 12)
  | control (slot : Fin 64) (delta : BitVec 12)
  deriving DecidableEq

def Scalar.evalWord (value : Scalar) (s : State) : Word := match value with
  | .literal immediate => signExtend12 immediate
  | .control slot delta => s.getMem (s.getReg .x29+signExtend12 (ControlLoop64.immediate slot.val))+signExtend12 delta

def Scalar.block (value : Scalar) (reg : Reg) : List Instr := match value with
  | .literal immediate => [.ADDI reg .x0 immediate]
  | .control slot delta => [.LD reg .x29 (ControlLoop64.immediate slot.val)]++
    if delta=0#12 then [] else [.ADDI reg reg delta]
def Scalar.state (value : Scalar) (reg : Reg) (s : State) : State := runBlock (value.block reg) s

def Scalar.Reads (value : Scalar) (image : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop := match value with
  | .literal _ => True
  | .control slot _ => Digit32FloorEntry.Read image regions (slotAddress heap slot.val)

theorem append_state (left right : List Instr) (s : State) :
    runBlock (left++right) s=runBlock right (runBlock left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons instr rest ih => exact ih (execInstrBr s instr)

theorem Scalar.evalWord_of_memory (value : Scalar) (s t : State)
    (memory : t.mem=s.mem) (base : t.getReg .x29=s.getReg .x29) : value.evalWord t=value.evalWord s := by
  cases value <;> simp only [Scalar.evalWord,base,MachineState.getMem,memory]

theorem Scalar.state_memory (value : Scalar) (reg : Reg) (s : State) : (value.state reg s).mem=s.mem := by
  cases value with
  | literal immediate => cases reg <;> rfl
  | control slot delta => by_cases zero : delta=0#12 <;> cases reg <;> simp [Scalar.state,Scalar.block,zero,runBlock,execInstrBr,MachineState.setReg,MachineState.setPC]

theorem Scalar.state_register (value : Scalar) (reg : Reg) (s : State) (r : Reg) (apart : r≠reg) :
    (value.state reg s).getReg r=s.getReg r := by
  have preserve (block : List Instr) (all : ∀ i∈block,
      sequentialInstruction i=true ∧ FixedMemorySafety.writtenReg i=reg) (s : State) :
      (runBlock block s).getReg r=s.getReg r := by
    by_cases zero : r=.x0
    · subst r
      rfl
    · induction block generalizing s with
      | nil => rfl
      | cons instr rest ih =>
        change (runBlock rest (execInstrBr s instr)).getReg r=s.getReg r
        rw [ih (by intro i hi;exact all i (by simp [hi]))]
        apply FixedMemorySafety.written_preserves instr (all instr (by simp)).1 r _ zero s
        rw [(all instr (by simp)).2]
        exact apart.symm
  apply preserve
  cases value with
  | literal immediate => simp [block,sequentialInstruction,pureRegister,FixedMemorySafety.writtenReg]
  | control slot delta =>
    by_cases zero : delta=0#12 <;> simp [block,zero,sequentialInstruction,pureRegister,FixedMemorySafety.writtenReg]

theorem Scalar.state_value (value : Scalar) (reg : Reg) (nonzero : reg≠.x0) (s : State) :
    (value.state reg s).getReg reg=value.evalWord s := by
  cases value with
  | literal immediate =>
    cases reg <;> simp at nonzero <;>
      simp [state,block,evalWord,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
  | control slot delta =>
    by_cases zero : delta=0#12
    · subst delta
      cases reg <;> simp at nonzero <;>
        simp [state,block,evalWord,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
    · cases reg <;> simp at nonzero <;>
        simp [state,block,evalWord,zero,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]

theorem Scalar.advances (value : Scalar) (reg : Reg) : ∀ i∈value.block reg,Advances i := by
  intro i member
  cases value with
  | literal immediate =>
    simp only [block,List.mem_singleton] at member
    subst i
    intro s
    rfl
  | control slot delta =>
    by_cases zero : delta=0#12
    · simp only [block,zero,ite_true,List.append_nil,List.mem_singleton] at member
      subst i
      intro s
      rfl
    · simp only [block,zero,ite_false,List.cons_append,List.nil_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl <;> intro s <;> rfl

theorem Scalar.cycles (value : Scalar) (reg : Reg) :
    ((value.block reg).map (fun instr => instructionCycles (.base instr))).sum=(value.block reg).length := by
  cases value with
  | literal immediate => rfl
  | control slot delta => by_cases zero : delta=0#12 <;> simp [block,zero,instructionCycles]

theorem Scalar.state_pc (value : Scalar) (reg : Reg) (s : State) :
    (value.state reg s).pc=s.pc+BitVec.ofNat 64 (4*(value.block reg).length) :=
  block_pc (value.block reg) (value.advances reg) s

theorem Scalar.safe (value : Scalar) (reg : Reg) (image : Image) (regions : Option MemoryRegions)
    (heap : Nat) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (read : value.Reads image regions heap) : Safe image regions (value.block reg) s := by
  cases value with
  | literal immediate =>
    have pure := FixedMemorySafety.pure_ok image regions s (.ADDI reg .x0 immediate) rfl
    exact ⟨pure.1,pure.2,True.intro⟩
  | control slot delta =>
    have access : Digit32FloorEntry.Read image regions (s.getReg .x29+signExtend12 (ControlLoop64.immediate slot.val)) := by
      rw [ControlLoop64.slot_address s heap slot.val base slot.isLt]
      exact read
    have first := Digit32FloorEntry.load_ok image regions s reg .x29 (ControlLoop64.immediate slot.val) access
    by_cases zero : delta=0#12
    · simp only [block,zero,ite_true,List.append_nil]
      exact ⟨first.1,first.2,True.intro⟩
    · simp only [block,zero,ite_false,List.cons_append,List.nil_append]
      have second := FixedMemorySafety.pure_ok image regions (execInstrBr s (.LD reg .x29 (ControlLoop64.immediate slot.val)))
        (.ADDI reg reg delta) rfl
      exact ⟨first.1,first.2,second.1,second.2,True.intro⟩

theorem Scalar.run_at (value : Scalar) (reg : Reg) (image : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (bounded : start+(value.block reg).length<2^40)
    (placed : ∀ i (hi : i<(value.block reg).length),
      (image.code[start+i]?).bind decodeInstruction=some (.base (value.block reg)[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (read : value.Reads image regions heap) :
    ControlLoop64.Cps image regions s (value.state reg s) (value.block reg).length (value.block reg).length := by
  intro fuel
  have run := block_at (value.block reg) (value.advances reg) image start bounded placed s pc fuel regions
    (value.safe reg image regions heap s base read)
  simpa only [value.cycles reg,Scalar.state] using run

end HermiteSVP.Lll.CellIndex64
