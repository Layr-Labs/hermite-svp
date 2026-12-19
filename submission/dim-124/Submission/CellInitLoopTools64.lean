import Submission.CellCallChain64
import Submission.CellControlAssign64
import Submission.ControlLoop64Exists

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellCallChain64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellInitializerSafety64

theorem allSafe_range_step (body : Nat → List CellPlan64.Call) (count : Nat) (values : Heap)
    (safe : AllSafe ((List.range count).flatMap body) values) (index : Nat) (inside : index<count) :
    AllSafe (body index) (CellPlan64.executeCalls ((List.range index).flatMap body) values) := by
  induction count generalizing index with
  | zero => omega
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafe_append] at safe
    by_cases same : index=count
    · subst index;exact safe.2
    · exact ih safe.1 index (by omega)

theorem Result.persistent {whole : Image} {regions : Option MemoryRegions} {exit heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (result : Result whole regions exit heap s t values steps cycles) (changed : List Nat) :
    CellIo64.Loops.Persistent s t heap changed :=
  ⟨result.registers,CellIo64.Loops.ControlsExcept.of_all result.controls changed⟩

end HermiteSVP.Lll.CellCallChain64

namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellControl64 CellLayout64

theorem Persistent.weaken {s t : State} {heap : Nat} {before after : List Nat}
    (frame : Persistent s t heap before) (included : ∀slot∈before,slot∈after) : Persistent s t heap after := by
  refine ⟨frame.registers,?_⟩
  intro slot inside outside
  apply frame.controls slot inside
  intro member
  exact outside (included slot member)

theorem header_realizes {s : State} {heap : Nat} {values : Heap} (index bound : Nat)
    (realizes : Realizes s heap values) : Realizes (ControlLoop64.header index bound s) heap values :=
  realizes_of_memory realizes (ControlLoop64.header_memory index bound s)

theorem terminal_realizes {s : State} {heap : Nat} {values : Heap} (index bound : Nat) (exitOffset : BitVec 21)
    (realizes : Realizes s heap values) : Realizes (ControlLoop64.terminal index bound exitOffset s) heap values :=
  realizes_of_memory realizes (ControlLoop64.terminal_memory index bound exitOffset s)

theorem tail_realizes {s : State} {heap : Nat} {values : Heap} (index : Nat) (backOffset : BitVec 21)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) (small : index<64)
    (realizes : Realizes s heap values) : Realizes (ControlLoop64.tail index backOffset s) heap values :=
  stored_realizes (tail_store index backOffset s heap base small) space small realizes

end HermiteSVP.Lll.CellIo64.Loops
