import Submission.CellBody64
import Submission.CellCallChain64
import Submission.CellControlAssign64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellBody64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops

theorem slot_small (slot : Nat) (member : slot∈slots) : slot<64 := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at member
  omega

theorem Result.of_chain {whole : Image} {regions : Option MemoryRegions} {exit heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (result : CellCallChain64.Result whole regions exit heap s t values steps cycles) :
    Result whole regions exit heap s t values steps cycles :=
  ⟨result.execution,result.pc,result.realizes,
    fun slot member => result.controls slot (slot_small slot member),result.registers⟩

theorem Result.of_persistent {whole : Image} {regions : Option MemoryRegions} {exit heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat} {changed : List Nat}
    (execution : Cps whole regions s t steps cycles) (pc : t.pc=pcAt exit)
    (realizes : Realizes t heap values) (persistent : Persistent s t heap changed)
    (disjoint : ∀slot∈slots,slot∉changed) : Result whole regions exit heap s t values steps cycles :=
  ⟨execution,pc,realizes,fun slot member => persistent.controls slot (slot_small slot member) (disjoint slot member),persistent.registers⟩

theorem Result.of_assign {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {slot : Fin 64} {value : CellIndex64.Scalar} {s : State} {values : Heap}
    (result : CellControlAssign64.Result slot value whole regions start heap s values)
    (disjoint : slot.val∉slots) :
    Result whole regions (start+CellControlAssign64.count value) heap s (CellControlAssign64.state slot value s) values
      (CellControlAssign64.count value) (CellControlAssign64.count value) := by
  apply Result.of_persistent result.execution result.pc result.realizes result.persistent
  intro i member
  simp only [List.mem_singleton]
  intro same
  subst i
  exact disjoint member

end HermiteSVP.Lll.CellBody64
