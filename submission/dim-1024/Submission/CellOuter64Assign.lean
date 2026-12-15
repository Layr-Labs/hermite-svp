import Submission.CellControlAssign64
import Submission.CellImage64Decoded
import Submission.CellImage64Gates
import Submission.CellImage64Tests
import Submission.CellController64

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 CellIndex64 ControlLoop64 CellIo64 CellIo64.Loops

inductive Assignment where
  | initialK | initialPass | nextK | previousK | advance | retreat | pass
  deriving DecidableEq

def Assignment.start : Assignment → Nat
  | .initialK => 988 | .initialPass => 990 | .nextK => 1006 | .previousK => 1009
  | .advance => 2077 | .retreat => 2982 | .pass => 2985
def Assignment.slot : Assignment → Fin 64
  | .initialK | .advance | .retreat => ⟨3,by decide⟩
  | .initialPass | .pass => ⟨16,by decide⟩
  | .nextK => ⟨10,by decide⟩ | .previousK => ⟨11,by decide⟩
def Assignment.value : Assignment → Scalar
  | .initialK => .literal 1 | .initialPass => .literal 0
  | .nextK | .advance => .control ⟨3,by decide⟩ 1
  | .previousK | .retreat => .control ⟨3,by decide⟩ 4095
  | .pass => .control ⟨16,by decide⟩ 1
def Assignment.state (site : Assignment) (s : State) : State := CellControlAssign64.state site.slot site.value s

theorem Assignment.placed (site : Assignment) : ∀i (hi : i<(CellControlAssign64.block site.slot site.value).length),
    (CellImage64.image.code[site.start+i]?).bind decodeInstruction=some (.base (CellControlAssign64.block site.slot site.value)[i]) := by
  cases site <;> exact CellImage64.decoded_slice CellImage64.image _ _ (by rfl)
theorem Assignment.run_at (site : Assignment) (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (pc : s.pc=pcAt site.start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellControlAssign64.Result site.slot site.value CellImage64.image regions site.start heap s values :=
  CellControlAssign64.complete_at site.slot site.value CellImage64.image regions site.start heap
    (by cases site <;> decide) site.placed s pc base values realizes space ports

theorem scalar_increment (s : State) (heap value : Nat) (slot : Fin 64)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot 1).evalWord s=BitVec.ofNat 64 (value+1) := by
  rw [Scalar.evalWord,slot_address s heap slot.val base slot.isLt,stored]
  change BitVec.ofNat 64 value+BitVec.ofNat 64 1=_
  rw [← BitVec.ofNat_add]
theorem scalar_decrement (s : State) (heap value : Nat) (slot : Fin 64)
    (positive : 1≤value) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap slot.val)=BitVec.ofNat 64 value) :
    (Scalar.control slot 4095).evalWord s=BitVec.ofNat 64 (value-1) := by
  rw [Scalar.evalWord,slot_address s heap slot.val base slot.isLt,stored]
  have plus : BitVec.ofNat 64 (value-1)+1=BitVec.ofNat 64 value := by
    change BitVec.ofNat 64 (value-1)+BitVec.ofNat 64 1=_
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel positive]
  change BitVec.ofNat 64 value+18446744073709551615=_
  bv_omega

/-- A 36-bit pass limit requires an upper immediate at this cutoff. -/
def fuelConstant : List Instr := [.LUI .x21 2421,.ADDI .x21 .x21 1569,.SLLI .x21 .x21 12,
  .ADDI .x21 .x21 1022,.ADDI .x21 .x21 0]
def fuelBlock : List Instr := fuelConstant++[.SD .x29 .x21 120]
def fuelState (s : State) : State := runBlock fuelBlock s

theorem fuel_register (s : State) (r : Reg) (apart : r≠.x21) : (fuelState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem fuel_memory (s : State) : (fuelState s).mem=(s.setMem (s.getReg .x29+120) (BitVec.ofNat 64 40624067582)).mem := by
  simp [fuelState,fuelBlock,fuelConstant,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.setMem,signExtend12]
theorem fuel_advances : ∀i∈fuelBlock, Advances i := by
  intro i member s
  simp only [fuelBlock,fuelConstant,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem fuel_pc (s : State) : (fuelState s).pc=s.pc+24 :=
  block_pc fuelBlock fuel_advances s

theorem fuel_safe (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Safe CellImage64.image regions fuelBlock s := by
  apply FixedMemorySafety.safe_append
  · exact ⟨by cases regions <;> rfl,rfl,
      FixedMemorySafety.pure_safe _ _ _ [.ADDI .x21 .x21 1569,.SLLI .x21 .x21 12,
        .ADDI .x21 .x21 1022,.ADDI .x21 .x21 0] rfl⟩
  · let prepared := runBlock fuelConstant s
    have global : prepared.getReg .x29=BitVec.ofNat 64 heap := by
      change s.getReg .x29=_
      exact base
    have write := (ports.words 120 (by decide) (by decide)).2
    have store := Digit32FloorEntry.store_ok CellImage64.image regions prepared .x29 .x21 120
      (by rw [global];simpa [Digit32FloorEntry.Write,CellSetSmall64Safety.Write,signExtend12,BitVec.ofNat_add] using write)
    exact ⟨store.1,store.2,True.intro⟩

structure FuelResult (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap) : Prop where
  execution : Cps CellImage64.image regions s (fuelState s) 6 6
  pc : (fuelState s).pc=pcAt 998
  assigned : (fuelState s).getMem (slotAddress heap 15)=BitVec.ofNat 64 40624067582
  realizes : Realizes (fuelState s) heap values
  persistent : Persistent s (fuelState s) heap [15]
  external : ExternalFrame s (fuelState s) heap

theorem fuel_at (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (pc : s.pc=pcAt 992) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) : FuelResult regions s heap values := by
  have memory : (fuelState s).mem=(s.setMem (slotAddress heap 15) (BitVec.ofNat 64 40624067582)).mem := by
    rw [fuel_memory,show s.getReg .x29+120=slotAddress heap 15 from control_relative s heap 15 base]
  refine ⟨?_,?_,?_,stored_realizes memory space (by decide) realizes,
    ⟨fun r kept => fuel_register s r (by rcases kept with rfl|rfl <;> decide),stored_controls memory space (by decide) [15] (by simp)⟩,
    stored_external memory space (by decide)⟩
  · intro extra
    exact block_at fuelBlock fuel_advances CellImage64.image 992 (by decide)
      (CellImage64.decoded_slice CellImage64.image 992 fuelBlock (by rfl)) s pc extra regions (fuel_safe regions s heap base ports)
  · rw [fuel_pc,pc];rfl
  · rw [read_memory memory,MachineState.getMem_setMem_eq]

def initialState (s : State) : State := fuelState (Assignment.initialPass.state (Assignment.initialK.state s))

structure InitialResult (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap) : Prop where
  execution : Cps CellImage64.image regions s (initialState s) 10 10
  pc : (initialState s).pc=pcAt 998
  realizes : Realizes (initialState s) heap values
  global : (initialState s).getReg .x29=s.getReg .x29
  dimension : (initialState s).getReg .x30=s.getReg .x30
  k : (initialState s).getMem (slotAddress heap 3)=1
  pass : (initialState s).getMem (slotAddress heap 16)=0
  fuel : (initialState s).getMem (slotAddress heap 15)=BitVec.ofNat 64 40624067582
  controls : ControlsExcept s (initialState s) heap [3,15,16]
  external : ExternalFrame s (initialState s) heap

theorem initial_at (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (pc : s.pc=pcAt 988) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) : InitialResult regions s heap values := by
  have k := Assignment.initialK.run_at regions s heap values pc base realizes space ports
  have kBase := (k.persistent.registers .x29 (Or.inl rfl)).trans base
  have p := Assignment.initialPass.run_at regions _ heap values k.pc kBase k.realizes space ports
  have pBase := (p.persistent.registers .x29 (Or.inl rfl)).trans kBase
  have f := fuel_at regions _ heap values p.pc pBase p.realizes space ports
  refine ⟨(k.execution.trans p.execution).trans f.execution,f.pc,f.realizes,
    (f.persistent.registers .x29 (Or.inl rfl)).trans ((p.persistent.registers .x29 (Or.inl rfl)).trans (k.persistent.registers .x29 (Or.inl rfl))),
    (f.persistent.registers .x30 (Or.inr rfl)).trans ((p.persistent.registers .x30 (Or.inr rfl)).trans (k.persistent.registers .x30 (Or.inr rfl))),
    (f.persistent.controls 3 (by decide) (by simp)).trans ((p.persistent.controls 3 (by decide) (by simp [Assignment.slot])).trans k.assigned),
    (f.persistent.controls 16 (by decide) (by simp)).trans p.assigned,f.assigned,?_,(k.external.trans p.external).trans f.external⟩
  intro slot inside kept
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kept
  exact (f.persistent.controls slot inside (by simp [kept.2.1])).trans
    ((p.persistent.controls slot inside (by simp [Assignment.slot,kept.2.2])).trans
      (k.persistent.controls slot inside (by simp [Assignment.slot,kept.1])))

end HermiteSVP.Lll.CellOuter64
