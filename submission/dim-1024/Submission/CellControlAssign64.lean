import Submission.CellIo64LoopFrame
import Submission.CellMachineSetup64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellControlAssign64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 CellIndex64 CellIo64.Loops

def block (slot : Fin 64) (value : Scalar) : List Instr :=
  value.block .x21++[.SD .x29 .x21 (ControlLoop64.immediate slot.val)]
def state (slot : Fin 64) (value : Scalar) (s : State) : State := runBlock (block slot value) s
def count (value : Scalar) : Nat := (value.block .x21).length+1

theorem state_eq (slot : Fin 64) (value : Scalar) (s : State) :
    state slot value s=execInstrBr (value.state .x21 s) (.SD .x29 .x21 (ControlLoop64.immediate slot.val)) := by
  rw [state,block,append_state]
  rfl

theorem length (slot : Fin 64) (value : Scalar) : (block slot value).length=count value := by
  simp [block,count]

theorem advances (slot : Fin 64) (value : Scalar) : ∀instr∈block slot value,Advances instr := by
  intro instr member
  simp only [block,List.mem_append,List.mem_singleton] at member
  rcases member with member|rfl
  · exact value.advances .x21 instr member
  · intro s;rfl

theorem cycles (slot : Fin 64) (value : Scalar) :
    ((block slot value).map (fun instr => instructionCycles (.base instr))).sum=count value := by
  rw [block,List.map_append,List.sum_append,value.cycles]
  rfl

theorem state_register (slot : Fin 64) (value : Scalar) (s : State) (reg : Reg) (apart : reg≠.x21) :
    (state slot value s).getReg reg=s.getReg reg := by
  rw [state_eq]
  exact value.state_register .x21 s reg apart

theorem state_memory (slot : Fin 64) (value : Scalar) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    (state slot value s).mem=(s.setMem (slotAddress heap slot.val) (value.evalWord s)).mem := by
  rw [state_eq]
  change ((value.state .x21 s).setMem
    ((value.state .x21 s).getReg .x29+signExtend12 (ControlLoop64.immediate slot.val))
    ((value.state .x21 s).getReg .x21)).mem=_
  rw [value.state_register .x21 s .x29 (by decide),
    ControlLoop64.slot_address s heap slot.val base slot.isLt,value.state_value .x21 (by decide)]
  simp only [MachineState.setMem,value.state_memory]

theorem state_value (slot : Fin 64) (value : Scalar) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) :
    (state slot value s).getMem (slotAddress heap slot.val)=value.evalWord s := by
  change (state slot value s).mem _=_
  rw [state_memory slot value s heap base]
  simp [MachineState.setMem]

theorem state_pc (slot : Fin 64) (value : Scalar) (s : State) :
    (state slot value s).pc=s.pc+BitVec.ofNat 64 (4*count value) := by
  rw [state,block_pc _ (advances slot value),length]

theorem safe (slot : Fin 64) (value : Scalar) (whole : Image) (regions : Option MemoryRegions)
    (heap : Nat) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) : Safe whole regions (block slot value) s := by
  apply FixedMemorySafety.safe_append
  · exact value.safe .x21 whole regions heap s base (CellMachineCall64.scalar_reads value ports)
  · have access := ports.words (8*slot.val) (by have h:=slot.isLt;unfold scratchBytes;omega) (by omega)
    have store := Digit32FloorEntry.store_ok whole regions (value.state .x21 s) .x29 .x21 (ControlLoop64.immediate slot.val)
      (by rw [value.state_register .x21 s .x29 (by decide),ControlLoop64.slot_address s heap slot.val base slot.isLt]
          exact access.2)
    exact ⟨store.1,store.2,True.intro⟩

theorem run_at (slot : Fin 64) (value : Scalar) (whole : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (bounded : start+count value<2^40)
    (placed : ∀i (hi : i<(block slot value).length),
      (whole.code[start+i]?).bind decodeInstruction=some (.base (block slot value)[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access whole regions heap) :
    ControlLoop64.Cps whole regions s (state slot value s) (count value) (count value) := by
  intro fuel
  simpa only [length,cycles,state] using block_at (block slot value) (advances slot value) whole start
    (by rw [length];exact bounded) placed s pc fuel regions (safe slot value whole regions heap s base ports)

structure Result (slot : Fin 64) (value : Scalar) (whole : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (s : State) (values : Heap) : Prop where
  execution : ControlLoop64.Cps whole regions s (state slot value s) (count value) (count value)
  pc : (state slot value s).pc=ControlLoop64.pcAt (start+count value)
  assigned : (state slot value s).getMem (slotAddress heap slot.val)=value.evalWord s
  realizes : Realizes (state slot value s) heap values
  persistent : Persistent s (state slot value s) heap [slot.val]
  external : ExternalFrame s (state slot value s) heap

theorem complete_at (slot : Fin 64) (value : Scalar) (whole : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (bounded : start+count value<2^40)
    (placed : ∀i (hi : i<(block slot value).length),
      (whole.code[start+i]?).bind decodeInstruction=some (.base (block slot value)[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) : Result slot value whole regions start heap s values := by
  have memory := state_memory slot value s heap base
  refine ⟨run_at slot value whole regions start heap bounded placed s pc base ports,?_,
    state_value slot value s heap base,stored_realizes memory space slot.isLt realizes,
    ⟨fun reg kept => state_register slot value s reg (by rcases kept with rfl|rfl <;> decide),
      stored_controls memory space slot.isLt [slot.val] (by simp)⟩,
    stored_external memory space slot.isLt⟩
  rw [state_pc,pc,ControlLoop64.pc_add]

end HermiteSVP.Lll.CellControlAssign64
