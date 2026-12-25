import Submission.CellOuter64Guard
import Submission.CellBody64
import Submission.CellOuter64Decision

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

structure Live (s : State) (heap n k pass : Nat) : Prop where
  base : s.getReg .x29=BitVec.ofNat 64 heap
  dimension : s.getReg .x30=BitVec.ofNat 64 n
  size : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  index : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k
  used : s.getMem (slotAddress heap 16)=BitVec.ofNat 64 pass
  limit : s.getMem (slotAddress heap 15)=BitVec.ofNat 64 80514847742
structure Neighbors (s : State) (heap k : Nat) : Prop where
  next : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1)
  previous : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1)
structure Retained (s t : State) (heap : Nat) : Prop where
  registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r
  controls : ∀slot∈([0,1,2,15]:List Nat),t.getMem (slotAddress heap slot)=s.getMem (slotAddress heap slot)

theorem Live.memory {s t : State} {heap n k pass : Nat} (before : Live s heap n k pass) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : Live t heap n k pass :=
  ⟨(registers .x29 (Or.inl rfl)).trans before.base,(registers .x30 (Or.inr rfl)).trans before.dimension,
    (read_memory memory _).trans before.size,(read_memory memory _).trans before.index,
    (read_memory memory _).trans before.used,(read_memory memory _).trans before.limit⟩
theorem Live.body {whole : Image} {regions : Option MemoryRegions} {s t : State} {heap n k pass exit : Nat}
    {values : Heap} {steps cycles : Nat} (before : Live s heap n k pass)
    (body : CellBody64.Result whole regions exit heap s t values steps cycles) : Live t heap n k pass :=
  ⟨(body.registers .x29 (Or.inl rfl)).trans before.base,(body.registers .x30 (Or.inr rfl)).trans before.dimension,
    (body.controls 2 (by simp [CellBody64.slots])).trans before.size,
    (body.controls 3 (by simp [CellBody64.slots])).trans before.index,
    (body.controls 16 (by simp [CellBody64.slots])).trans before.used,
    (body.controls 15 (by simp [CellBody64.slots])).trans before.limit⟩
theorem Neighbors.body {whole : Image} {regions : Option MemoryRegions} {s t : State} {heap k exit : Nat}
    {values : Heap} {steps cycles : Nat} (before : Neighbors s heap k)
    (body : CellBody64.Result whole regions exit heap s t values steps cycles) : Neighbors t heap k :=
  ⟨(body.controls 10 (by simp [CellBody64.slots])).trans before.next,
    (body.controls 11 (by simp [CellBody64.slots])).trans before.previous⟩
theorem Retained.refl (s : State) (heap : Nat) : Retained s s heap := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem Retained.trans {s t u : State} {heap : Nat} (first : Retained s t heap) (second : Retained t u heap) : Retained s u heap :=
  ⟨fun r kept => (second.registers r kept).trans (first.registers r kept),
    fun slot kept => (second.controls slot kept).trans (first.controls slot kept)⟩
theorem Retained.memory {s t : State} {heap : Nat} (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : Retained s t heap :=
  ⟨registers,fun _ _ => read_memory memory _⟩
theorem Retained.body {whole : Image} {regions : Option MemoryRegions} {s t : State} {heap exit : Nat}
    {values : Heap} {steps cycles : Nat} (body : CellBody64.Result whole regions exit heap s t values steps cycles) : Retained s t heap := by
  refine ⟨body.registers,?_⟩
  intro slot member
  apply body.controls
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> simp [CellBody64.slots]

def nextHeap (values : Heap) (n k : Nat) : Heap :=
  if negative (measured values n k) then CellSwap64.state (measured values n k) n k else measured values n k
def nextIndex (values : Heap) (n k : Nat) : Nat := if negative (measured values n k) then max (k-1) 1 else k+1
def swapBit (values : Heap) (n k : Nat) : Nat := if negative (measured values n k) then 1 else 0

structure Callbacks (regions : Option MemoryRegions) (heap n phaseCap swapCap : Nat)
    (P : Heap → Nat → Nat → Nat → Prop) : Prop where
  phase : ∀values k pass swaps s,P values k pass swaps → 1≤k → k<n → pass<80514847742 →
    Live s heap n k pass → Neighbors s heap k → Realizes s heap values → s.pc=pcAt 1012 →
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 2056 heap s t (measured values n k) steps cycles ∧
      steps≤ phaseCap ∧ cycles≤ phaseCap
  swap : ∀values k pass swaps s,P values k pass swaps → 1≤k → k<n → pass<80514847742 →
    Live s heap n k pass → Neighbors s heap k → Realizes s heap (measured values n k) →
    s.pc=pcAt 2081 → negative (measured values n k) →
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 2978 heap s t (CellSwap64.state (measured values n k) n k) steps cycles ∧
      steps≤ swapCap ∧ cycles≤ swapCap
  progress : ∀values k pass swaps,P values k pass swaps → 1≤k → k<n → pass<80514847742 →
    P (nextHeap values n k) (nextIndex values n k) (pass+1) (swaps+swapBit values n k)

end HermiteSVP.Lll.CellOuter64
