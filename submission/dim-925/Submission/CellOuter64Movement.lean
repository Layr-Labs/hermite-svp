import Submission.CellOuter64Types
import Submission.CellOuter64Tail

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

theorem Live.check {s : State} {heap n k pass : Nat} (before : Live s heap n k pass) (site : Check) :
    Live (site.state s) heap n k pass :=
  before.memory (site.memory s) (fun r kept => site.register s r (by rcases kept with rfl|rfl <;> decide))
theorem Retained.check (site : Check) (s : State) (heap : Nat) : Retained s (site.state s) heap :=
  Retained.memory (site.memory s) (fun r kept => site.register s r (by rcases kept with rfl|rfl <;> decide))
theorem Retained.persistent {s t : State} {heap : Nat} {changed : List Nat}
    (frame : Persistent s t heap changed) (apart : ∀slot∈([0,1,2,15]:List Nat),slot∉changed) : Retained s t heap := by
  refine ⟨frame.registers,?_⟩
  intro slot member
  have inside : slot<64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    omega
  exact frame.controls slot inside (apart slot member)

theorem UpdateResult.live_index {regions : Option MemoryRegions} {s t : State} {heap n k pass next exit cost : Nat} {values : Heap}
    (before : Live s heap n k pass) (update : UpdateResult regions s t heap values 3 exit next cost) : Live t heap n next pass :=
  ⟨(update.persistent.registers .x29 (Or.inl rfl)).trans before.base,
    (update.persistent.registers .x30 (Or.inr rfl)).trans before.dimension,
    (update.persistent.controls 2 (by decide) (by simp)).trans before.size,update.assigned,
    (update.persistent.controls 16 (by decide) (by simp)).trans before.used,
    (update.persistent.controls 15 (by decide) (by simp)).trans before.limit⟩
theorem UpdateResult.live_pass {regions : Option MemoryRegions} {s t : State} {heap n k pass next exit cost : Nat} {values : Heap}
    (before : Live s heap n k pass) (update : UpdateResult regions s t heap values 16 exit next cost) : Live t heap n k next :=
  ⟨(update.persistent.registers .x29 (Or.inl rfl)).trans before.base,
    (update.persistent.registers .x30 (Or.inr rfl)).trans before.dimension,
    (update.persistent.controls 2 (by decide) (by simp)).trans before.size,
    (update.persistent.controls 3 (by decide) (by simp)).trans before.index,update.assigned,
    (update.persistent.controls 15 (by decide) (by simp)).trans before.limit⟩
theorem UpdateResult.retained {regions : Option MemoryRegions} {s t : State} {heap slot next exit cost : Nat} {values : Heap}
    (update : UpdateResult regions s t heap values slot exit next cost) (which : slot=3 ∨ slot=16) : Retained s t heap := by
  apply Retained.persistent update.persistent
  intro index member
  rcases which with rfl|rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.mem_singleton] at member ⊢ <;> omega

def guardState (s : State) : State := neighborsState (Check.fuel.state (Check.dimension.state s))
structure GuardResult (regions : Option MemoryRegions) (s : State) (heap n k pass : Nat) (values : Heap) : Prop where
  execution : Cps CellImage64.image regions s (guardState s) 12 12
  pc : (guardState s).pc=pcAt 1012
  realizes : Realizes (guardState s) heap values
  live : Live (guardState s) heap n k pass
  neighbors : Neighbors (guardState s) heap k
  retained : Retained s (guardState s) heap

theorem guard_at (regions : Option MemoryRegions) (s : State) (heap n k pass : Nat) (values : Heap)
    (pc : s.pc=pcAt 998) (live : Live s heap n k pass) (positive : 1≤k) (active : k<n) (cutoff : n≤1024)
    (remaining : pass<80514847742) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) : GuardResult regions s heap n k pass values := by
  have dimensionInput : Input s heap 3 2 k n := ⟨live.base,live.index,live.size⟩
  have dim := Check.dimension.run_at regions s heap k n dimensionInput (by omega) (by omega) pc ports
  have dimPC : (Check.dimension.state s).pc=pcAt 1002 := by
    simpa only [Check.start,Check.target,if_pos active] using Check.dimension.pc s heap k n dimensionInput (by omega) (by omega) pc
  have live1 := live.check Check.dimension
  have passInput : Input (Check.dimension.state s) heap 16 15 pass 80514847742 := ⟨live1.base,live1.used,live1.limit⟩
  have fuel := Check.fuel.run_at regions _ heap pass 80514847742 passInput (by omega) (by decide) dimPC ports
  have fuelPC : (Check.fuel.state (Check.dimension.state s)).pc=pcAt 1006 := by
    simpa only [Check.start,Check.target,if_pos remaining] using Check.fuel.pc _ heap pass 80514847742 passInput (by omega) (by decide) dimPC
  have live2 := live1.check Check.fuel
  have before : Realizes (Check.fuel.state (Check.dimension.state s)) heap values :=
    realizes_of_memory (realizes_of_memory realizes (Check.dimension.memory s)) (Check.fuel.memory _)
  have neighbors := neighbors_at regions _ heap k values fuelPC live2.base live2.index positive before space ports
  have frame := neighbors.persistent
  have live3 : Live (guardState s) heap n k pass :=
    ⟨(frame.registers .x29 (Or.inl rfl)).trans live2.base,(frame.registers .x30 (Or.inr rfl)).trans live2.dimension,
      (frame.controls 2 (by decide) (by simp)).trans live2.size,(frame.controls 3 (by decide) (by simp)).trans live2.index,
      (frame.controls 16 (by decide) (by simp)).trans live2.used,(frame.controls 15 (by decide) (by simp)).trans live2.limit⟩
  refine ⟨?_,neighbors.pc,neighbors.realizes,live3,⟨neighbors.next,neighbors.previous⟩,
    ((Retained.check Check.dimension s heap).trans (Retained.check Check.fuel _ heap)).trans
      (Retained.persistent frame (by intro slot member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;omega))⟩
  have execution := (dim.trans fuel).trans neighbors.execution
  simpa only [guardState,Nat.reduceAdd,if_pos active,if_pos remaining] using execution

theorem done_at (regions : Option MemoryRegions) (s : State) (heap n k pass : Nat) (values : Heap)
    (pc : s.pc=pcAt 998) (live : Live s heap n k pass) (cutoff : n≤1024) (indexBound : k≤n) (done : ¬k<n)
    (realizes : Realizes s heap values) (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellBody64.Result CellImage64.image regions 2989 heap s (Check.dimension.state s) values 4 4 := by
  have input : Input s heap 3 2 k n := ⟨live.base,live.index,live.size⟩
  have run := Check.dimension.run_at regions s heap k n input (by omega) (by omega) pc ports
  have finish := Check.dimension.pc s heap k n input (by omega) (by omega) pc
  apply CellBody64.of_memory (realizes:=realizes) (memory:=Check.dimension.memory s)
  · simpa only [if_neg done] using run
  · simpa only [Check.target,if_neg done] using finish
  · intro r kept;exact Check.dimension.register s r (by rcases kept with rfl|rfl <;> decide)

theorem exhausted_at (regions : Option MemoryRegions) (s : State) (heap n k : Nat) (values : Heap)
    (pc : s.pc=pcAt 998) (live : Live s heap n k 80514847742) (cutoff : n≤1024) (active : k<n)
    (realizes : Realizes s heap values) (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellBody64.Result CellImage64.image regions 3022 heap s (Check.fuel.state (Check.dimension.state s)) values 7 7 := by
  have dimensionInput : Input s heap 3 2 k n := ⟨live.base,live.index,live.size⟩
  have dim := Check.dimension.run_at regions s heap k n dimensionInput (by omega) (by omega) pc ports
  have dimPC : (Check.dimension.state s).pc=pcAt 1002 := by
    simpa only [Check.start,Check.target,if_pos active] using Check.dimension.pc s heap k n dimensionInput (by omega) (by omega) pc
  have live1 := live.check Check.dimension
  have passInput : Input (Check.dimension.state s) heap 16 15 80514847742 80514847742 := ⟨live1.base,live1.used,live1.limit⟩
  have fuel := Check.fuel.run_at regions _ heap 80514847742 80514847742 passInput (by decide) (by decide) dimPC ports
  have finish := Check.fuel.pc _ heap 80514847742 80514847742 passInput (by decide) (by decide) dimPC
  apply CellBody64.of_memory (realizes:=realizes)
    (memory:=(Check.fuel.memory _).trans (Check.dimension.memory s))
  · simpa only [if_pos active,lt_self_iff_false,ite_false] using dim.trans fuel
  · simpa only [Check.target,lt_self_iff_false,ite_false] using finish
  · intro r kept
    exact (Check.fuel.register _ r (by rcases kept with rfl|rfl <;> decide)).trans
      (Check.dimension.register s r (by rcases kept with rfl|rfl <;> decide))

end HermiteSVP.Lll.CellOuter64
