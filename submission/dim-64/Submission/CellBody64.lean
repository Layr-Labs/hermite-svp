import Submission.CellIo64LoopFrame

set_option autoImplicit false
namespace HermiteSVP.Lll.CellBody64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

def slots : List Nat := [0,1,2,3,10,11,15,16]
def Controls (s t : State) (heap : Nat) : Prop :=
  ∀slot∈slots,t.getMem (slotAddress heap slot)=s.getMem (slotAddress heap slot)

structure Result (whole : Image) (regions : Option MemoryRegions) (exit heap : Nat)
    (s t : State) (values : Heap) (steps cycles : Nat) : Prop where
  execution : Cps whole regions s t steps cycles
  pc : t.pc=pcAt exit
  realizes : Realizes t heap values
  controls : Controls s t heap
  registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r

theorem Controls.trans {s t u : State} {heap : Nat} (first : Controls s t heap) (second : Controls t u heap) : Controls s u heap :=
  fun slot member => (second slot member).trans (first slot member)
theorem Controls.of_memory {s t : State} (memory : t.mem=s.mem) (heap : Nat) : Controls s t heap :=
  fun slot _ => read_memory memory _

theorem Result.trans {whole : Image} {regions : Option MemoryRegions} {middle exit heap : Nat}
    {s t u : State} {before after : Heap} {a b c d : Nat}
    (first : Result whole regions middle heap s t before a b) (second : Result whole regions exit heap t u after c d) :
    Result whole regions exit heap s u after (a+c) (b+d) :=
  ⟨first.execution.trans second.execution,second.pc,second.realizes,first.controls.trans second.controls,
    fun r kept => (second.registers r kept).trans (first.registers r kept)⟩

theorem of_memory {whole : Image} {regions : Option MemoryRegions} {exit heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (execution : Cps whole regions s t steps cycles) (pc : t.pc=pcAt exit) (realizes : Realizes s heap values)
    (memory : t.mem=s.mem) (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) :
    Result whole regions exit heap s t values steps cycles :=
  ⟨execution,pc,realizes_of_memory realizes memory,Controls.of_memory memory heap,registers⟩

end HermiteSVP.Lll.CellBody64
