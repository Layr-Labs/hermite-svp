import Submission.CellOuter64Assign

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open CellLayout64 CellHeap64 CellControl64 CellIndex64 ControlLoop64 CellIo64 CellIo64.Loops

inductive Check where
  | dimension | fuel
  deriving DecidableEq

def Check.start : Check → Nat | .dimension => 998 | .fuel => 1002
def Check.index : Check → Nat | .dimension => 3 | .fuel => 16
def Check.bound : Check → Nat | .dimension => 2 | .fuel => 15
def Check.target : Check → Nat | .dimension => 2989 | .fuel => 3022
def Check.offset : Check → BitVec 21 | .dimension => BitVec.ofNat 21 7952 | .fuel => BitVec.ofNat 21 8068
def Check.state (site : Check) (s : State) : State :=
  ControlGate64.state .less .x21 .x22 site.offset (loadBound site.index site.bound s)

theorem Check.code (site : Check) : ControlGate64.Code CellImage64.image (site.start+2) site.target .less .x21 .x22 site.offset := by
  cases site
  · exact CellImage64.gate_1000
  · exact CellImage64.gate_1004

theorem pair_at (regions : Option MemoryRegions) (start heap index bound : Nat)
    (small : start+2<2^40) (indexSmall : index<64) (boundSmall : bound<64)
    (leftCode : (CellImage64.image.code[start]?).bind decodeInstruction=some (.base (.LD .x21 .x29 (immediate index))))
    (rightCode : (CellImage64.image.code[start+1]?).bind decodeInstruction=some (.base (.LD .x22 .x29 (immediate bound))))
    (s : State) (pc : s.pc=pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    Cps CellImage64.image regions s (loadBound index bound s) 2 2 := by
  have firstSafe := Digit32FloorEntry.load_ok CellImage64.image regions s .x21 .x29 (immediate index)
    (by rw [slot_address s heap index base indexSmall];exact CellIo64.control_read ports index indexSmall)
  have first := instruction_at CellImage64.image regions start (by omega) (.LD .x21 .x29 (immediate index)) leftCode rfl s pc firstSafe.1 firstSafe.2
  have nextBase := (loadIndex_register index s .x29 (by decide)).trans base
  have nextPC : (loadIndex index s).pc=pcAt (start+1) := by rw [loadIndex_pc,pc];exact pc_add start 1
  have secondSafe := Digit32FloorEntry.load_ok CellImage64.image regions (loadIndex index s) .x22 .x29 (immediate bound)
    (by rw [slot_address _ heap bound nextBase boundSmall];exact CellIo64.control_read ports bound boundSmall)
  have second := instruction_at CellImage64.image regions (start+1) (by omega) (.LD .x22 .x29 (immediate bound)) rightCode rfl
    (loadIndex index s) nextPC secondSafe.1 secondSafe.2
  exact first.trans second

theorem Check.test (site : Check) (s : State) (heap current limit : Nat)
    (input : Input s heap site.index site.bound current limit) (currentSmall : current<2^64) (limitSmall : limit<2^64) :
    ControlGate64.Condition.test .less .x21 .x22 (loadBound site.index site.bound s)=decide (current<limit) := by
  have pair := loadBound_values site.index site.bound heap current limit s (by cases site <;> decide) (by cases site <;> decide) input
  simp only [ControlGate64.Condition.test,pair.1,pair.2,BitVec.ult_eq_decide,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt currentSmall,Nat.mod_eq_of_lt limitSmall]

theorem Check.run_at (site : Check) (regions : Option MemoryRegions) (s : State) (heap current limit : Nat)
    (input : Input s heap site.index site.bound current limit) (currentSmall : current<2^64) (limitSmall : limit<2^64)
    (pc : s.pc=pcAt site.start) (ports : CellPorts64.Access CellImage64.image regions heap) :
    Cps CellImage64.image regions s (site.state s) (if current<limit then 3 else 4) (if current<limit then 3 else 4) := by
  have pair := pair_at regions site.start heap site.index site.bound (by cases site <;> decide)
    (by cases site <;> decide) (by cases site <;> decide) (by cases site <;> rfl) (by cases site <;> rfl) s pc input.base ports
  have nextPC : (loadBound site.index site.bound s).pc=pcAt (site.start+2) := by
    rw [loadBound_pc,pc];exact pc_add site.start 2
  have gate := ControlGate64.run_at (regions:=regions) site.code (loadBound site.index site.bound s) nextPC
  have result := pair.trans gate
  unfold ControlGate64.cost at result
  rw [site.test s heap current limit input currentSmall limitSmall] at result
  by_cases active : current<limit
  · simpa only [Check.state,Nat.reduceAdd,active,decide_true,ite_true] using result
  · simpa only [Check.state,Nat.reduceAdd,active,decide_false,Bool.false_eq_true,ite_false] using result

theorem Check.pc (site : Check) (s : State) (heap current limit : Nat)
    (input : Input s heap site.index site.bound current limit) (currentSmall : current<2^64) (limitSmall : limit<2^64)
    (pc : s.pc=pcAt site.start) : (site.state s).pc=pcAt (if current<limit then site.start+4 else site.target) := by
  have nextPC : (loadBound site.index site.bound s).pc=pcAt (site.start+2) := by
    rw [loadBound_pc,pc];exact pc_add site.start 2
  have result := ControlGate64.state_pc site.code (loadBound site.index site.bound s) nextPC
  rw [site.test s heap current limit input currentSmall limitSmall] at result
  simpa only [Check.state,decide_eq_true_eq,Nat.add_assoc,Nat.reduceAdd] using result

theorem Check.memory (site : Check) (s : State) : (site.state s).mem=s.mem :=
  (ControlGate64.state_memory .less .x21 .x22 site.offset _).trans (loadBound_memory site.index site.bound s)
theorem Check.register (site : Check) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x22) :
    (site.state s).getReg r=s.getReg r :=
  (ControlGate64.state_register .less .x21 .x22 site.offset _ r).trans (loadBound_register site.index site.bound s r apart)

def neighborsState (s : State) : State := Assignment.previousK.state (Assignment.nextK.state s)
structure NeighborsResult (regions : Option MemoryRegions) (s : State) (heap k : Nat) (values : Heap) : Prop where
  execution : Cps CellImage64.image regions s (neighborsState s) 6 6
  pc : (neighborsState s).pc=pcAt 1012
  realizes : Realizes (neighborsState s) heap values
  persistent : Persistent s (neighborsState s) heap [10,11]
  next : (neighborsState s).getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1)
  previous : (neighborsState s).getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1)

theorem neighbors_at (regions : Option MemoryRegions) (s : State) (heap k : Nat) (values : Heap)
    (pc : s.pc=pcAt 1006) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (stored : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k) (positive : 1≤k)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) : NeighborsResult regions s heap k values := by
  have left := Assignment.nextK.run_at regions s heap values pc base realizes space ports
  have leftBase := (left.persistent.registers .x29 (Or.inl rfl)).trans base
  have kept : (Assignment.nextK.state s).getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (left.persistent.controls 3 (by decide) (by simp [Assignment.slot])).trans stored
  have right := Assignment.previousK.run_at regions _ heap values left.pc leftBase left.realizes space ports
  have leftValue : (Assignment.nextK.state s).getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1) :=
    left.assigned.trans (scalar_increment s heap k ⟨3,by decide⟩ base stored)
  have rightValue : (neighborsState s).getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    right.assigned.trans (scalar_decrement _ heap k ⟨3,by decide⟩ positive leftBase kept)
  refine ⟨left.execution.trans right.execution,right.pc,right.realizes,⟨?_,?_⟩,
    (right.persistent.controls 10 (by decide) (by simp [Assignment.slot])).trans leftValue,rightValue⟩
  · intro r retained
    exact (right.persistent.registers r retained).trans (left.persistent.registers r retained)
  · intro slot inside retained
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at retained
    exact (right.persistent.controls slot inside (by simp [Assignment.slot,retained.2])).trans
      (left.persistent.controls slot inside (by simp [Assignment.slot,retained.1]))

end HermiteSVP.Lll.CellOuter64
