import Submission.CellOuter64Guard
import Submission.CellBody64

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 CellIndex64 ControlLoop64 CellIo64 CellIo64.Loops

inductive Jump where | advance | pass
  deriving DecidableEq
def Jump.start : Jump → Nat | .advance => 2080 | .pass => 2988
def Jump.target : Jump → Nat | .advance => 2985 | .pass => 998
def Jump.offset : Jump → BitVec 21 | .advance => BitVec.ofNat 21 3620 | .pass => BitVec.ofNat 21 2089192
def Jump.assignment : Jump → Assignment | .advance => .advance | .pass => .pass
def Jump.state (site : Jump) (s : State) : State := Digit32FloorEntry.jump s site.offset

theorem Jump.run_at (site : Jump) (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt site.start) :
    Cps CellImage64.image regions s (site.state s) 1 1 :=
  instruction_at CellImage64.image regions site.start (by cases site <;> decide) (.JAL .x0 site.offset)
    (by cases site <;> rfl) rfl s pc (by cases regions <;> rfl) (by rfl)
theorem Jump.pc (site : Jump) (s : State) (pc : s.pc=pcAt site.start) : (site.state s).pc=pcAt site.target := by
  change s.pc+signExtend21 site.offset=_
  rw [pc]
  cases site <;> rfl

def Jump.update (site : Jump) (s : State) : State := site.state (site.assignment.state s)
structure UpdateResult (regions : Option MemoryRegions) (s t : State) (heap : Nat) (values : Heap)
    (slot exit result cost : Nat) : Prop where
  execution : Cps CellImage64.image regions s t cost cost
  pc : t.pc=pcAt exit
  realizes : Realizes t heap values
  persistent : Persistent s t heap [slot]
  assigned : t.getMem (slotAddress heap slot)=BitVec.ofNat 64 result

theorem Jump.update_at (site : Jump) (regions : Option MemoryRegions) (s : State) (heap current : Nat) (values : Heap)
    (pc : s.pc=pcAt site.assignment.start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap site.assignment.slot.val)=BitVec.ofNat 64 current)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    UpdateResult regions s (site.update s) heap values site.assignment.slot.val site.target (current+1) 4 := by
  have first := site.assignment.run_at regions s heap values pc base realizes space ports
  have nextPC : (site.assignment.state s).pc=pcAt site.start := by cases site <;> exact first.pc
  have execution := first.execution.trans (site.run_at regions _ nextPC)
  have memory : (site.update s).mem=(site.assignment.state s).mem := Digit32FloorEntry.jump_memory _ _
  have persistent : Persistent (site.assignment.state s) (site.update s) heap [site.assignment.slot.val] :=
    Persistent.of_memory memory (fun r _ => Digit32FloorEntry.jump_register _ _ r) _ _
  refine ⟨?_,site.pc _ nextPC,realizes_of_memory first.realizes memory,first.persistent.trans persistent,?_⟩
  · cases site <;> exact execution
  · rw [read_memory memory]
    change (CellControlAssign64.state site.assignment.slot site.assignment.value s).getMem (slotAddress heap site.assignment.slot.val)=_
    rw [first.assigned]
    cases site <;> exact scalar_increment s heap current _ base stored

def swapReadBlock : List Instr := [.LD .x21 .x29 24,.ADDI .x22 .x0 1]
def swapRead (s : State) : State := runBlock swapReadBlock s
def swapGate (s : State) : State := ControlGate64.state .different .x21 .x22 (BitVec.ofNat 21 16) (swapRead s)
def swapEnd (k : Nat) (s : State) : State := if k=1 then swapGate s else Assignment.retreat.state (swapGate s)

theorem swapRead_memory (s : State) : (swapRead s).mem=s.mem := rfl
theorem swapRead_register (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x22) : (swapRead s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem swapRead_values (s : State) (heap k : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k) :
    (swapRead s).getReg .x21=BitVec.ofNat 64 k ∧ (swapRead s).getReg .x22=1 := by
  refine ⟨?_,rfl⟩
  change s.getMem (s.getReg .x29+signExtend12 (24#12))=_
  rw [show s.getReg .x29+signExtend12 (24#12)=slotAddress heap 3 from slot_address s heap 3 base (by decide)]
  exact stored

theorem swapRead_at (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (pc : s.pc=pcAt 2978) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    Cps CellImage64.image regions s (swapRead s) 2 2 := by
  have loaded := Digit32FloorEntry.load_ok CellImage64.image regions s .x21 .x29 24
    (by change Digit32FloorEntry.Read CellImage64.image regions (s.getReg .x29+signExtend12 (24#12))
        rw [show s.getReg .x29+signExtend12 (24#12)=slotAddress heap 3 from slot_address s heap 3 base (by decide)]
        exact CellIo64.control_read ports 3 (by decide))
  have pure := FixedMemorySafety.pure_ok CellImage64.image regions (execInstrBr s (.LD .x21 .x29 24)) (.ADDI .x22 .x0 1) rfl
  intro extra
  exact block_at swapReadBlock (SignedControl.advances_of_all _ (by rfl)) CellImage64.image 2978 (by decide)
    (CellImage64.decoded_slice CellImage64.image 2978 swapReadBlock (by rfl)) s pc extra regions
    ⟨loaded.1,loaded.2,pure.1,pure.2,True.intro⟩

theorem swapGate_test (s : State) (heap k : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k) (small : k<2^64) :
    ControlGate64.Condition.test .different .x21 .x22 (swapRead s)=decide (k≠1) := by
  have registers := swapRead_values s heap k base stored
  have equal : (BitVec.ofNat 64 k : Word)=1 ↔ k=1 := by
    constructor
    · intro same
      have h:=congrArg BitVec.toNat same
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,show (1:Word).toNat=1 from rfl] using h
    · rintro rfl;rfl
  simp only [ControlGate64.Condition.test,registers.1,registers.2]
  by_cases one : k=1
  · subst k;rfl
  · have different : (BitVec.ofNat 64 k : Word)≠1 := fun same => one (equal.mp same)
    rw [show ((BitVec.ofNat 64 k : Word)==1)=false from beq_eq_false_iff_ne.mpr different]
    simp [one]

theorem swap_end_at (regions : Option MemoryRegions) (s : State) (heap k : Nat) (values : Heap)
    (pc : s.pc=pcAt 2978) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k) (positive : 1≤k) (small : k<2^64)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    UpdateResult regions s (swapEnd k s) heap values 3 2985 (max (k-1) 1) (if k=1 then 4 else 6) := by
  have readPC : (swapRead s).pc=pcAt 2980 := by
    have advance := block_pc swapReadBlock (SignedControl.advances_of_all _ (by rfl)) s
    change (swapRead s).pc=s.pc+8 at advance
    rw [advance,pc];rfl
  have test := swapGate_test s heap k base stored small
  have gate := ControlGate64.run_at (regions:=regions) CellImage64.gate_2980 (swapRead s) readPC
  have gatePC := ControlGate64.state_pc CellImage64.gate_2980 (swapRead s) readPC
  have memory : (swapGate s).mem=s.mem :=
    (ControlGate64.state_memory .different .x21 .x22 (BitVec.ofNat 21 16) _).trans (swapRead_memory s)
  have persistent : Persistent s (swapGate s) heap [3] := Persistent.of_memory memory
    (fun r kept => (ControlGate64.state_register .different .x21 .x22 (BitVec.ofNat 21 16) _ r).trans
      (swapRead_register s r (by rcases kept with rfl|rfl <;> decide))) heap [3]
  have first := (swapRead_at regions s heap pc base ports).trans gate
  unfold ControlGate64.cost at first
  rw [test] at first gatePC
  by_cases one : k=1
  · have endpoint : swapEnd k s=swapGate s := if_pos one
    rw [endpoint]
    refine ⟨?_,?_,realizes_of_memory realizes memory,persistent,?_⟩
    · simpa only [swapGate,Assignment.state,Nat.reduceAdd,show CellControlAssign64.count Assignment.retreat.value=3 from rfl,one,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true] using first
    · simpa only [swapGate,Assignment.state,Nat.reduceAdd,show CellControlAssign64.count Assignment.retreat.value=3 from rfl,one,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] using gatePC
    · rw [read_memory memory,stored,one];rfl
  · have more : 2≤k := by omega
    have enteredPC : (swapGate s).pc=pcAt 2982 := by simpa only [swapGate,Assignment.state,Nat.reduceAdd,show CellControlAssign64.count Assignment.retreat.value=3 from rfl,one,ne_eq,not_false_eq_true,decide_true,ite_true] using gatePC
    have enteredBase := (persistent.registers .x29 (Or.inl rfl)).trans base
    have enteredStored := (read_memory memory _).trans stored
    have last := Assignment.retreat.run_at regions (swapGate s) heap values enteredPC enteredBase
      (realizes_of_memory realizes memory) space ports
    have assigned := last.assigned.trans (scalar_decrement (swapGate s) heap k ⟨3,by decide⟩ positive enteredBase enteredStored)
    rw [swapEnd,if_neg one]
    refine ⟨?_,last.pc,last.realizes,persistent.trans last.persistent,?_⟩
    · have run := first.trans last.execution
      simpa only [swapGate,Assignment.state,Nat.reduceAdd,show CellControlAssign64.count Assignment.retreat.value=3 from rfl,one,ne_eq,not_false_eq_true,decide_true,ite_true,ite_false] using run
    · change (Assignment.retreat.state (swapGate s)).getMem (slotAddress heap 3)=BitVec.ofNat 64 (k-1) at assigned
      simpa only [max_eq_left (by omega : 1≤k-1)] using assigned

end HermiteSVP.Lll.CellOuter64
