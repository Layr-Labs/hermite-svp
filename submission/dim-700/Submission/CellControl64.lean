import Submission.CellHeap64
import Submission.CallExecution

/-! The first512 scratch bytes contain persistent controller slots. Every
allocated integer cell and the division workspace lie strictly above them. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellControl64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 Digit32MemorySplice

def slotAddress (heap slot : Nat) : Word := BitVec.ofNat 64 (heap+8*slot)
def ControlFrame (s t : State) (heap : Nat) : Prop :=
  ∀ slot<64,t.getMem (slotAddress heap slot)=s.getMem (slotAddress heap slot)

theorem address_nat (heap slot : Nat) (space : heap+scratchBytes≤2^64) (inside : slot<64) :
    (slotAddress heap slot).toNat=heap+8*slot := by
  have bound : heap+8*slot<2^64 := by unfold scratchBytes at space;omega
  exact Nat.mod_eq_of_lt bound

theorem address_as_offset (heap slot : Nat) :
    slotAddress heap slot=atOffset (BitVec.ofNat 64 heap) slot := by
  unfold slotAddress atOffset
  rw [BitVec.ofNat_add]

theorem slots_apart (heap left right : Nat) (space : heap+scratchBytes≤2^64)
    (leftInside : left<64) (rightInside : right<64) (different : left≠right) :
    slotAddress heap left≠slotAddress heap right := by
  intro equal
  have natural := congrArg BitVec.toNat equal
  rw [address_nat heap left space leftInside,address_nat heap right space rightInside] at natural
  omega

theorem cell_apart (heap slot : Nat) (cell : Cell) (space : heap+scratchBytes≤2^64)
    (inside : slot<64) (placed : cell.placed) (i : Nat) (digit : i<cell.kind.capacity+2) :
    slotAddress heap slot≠cell.wordAddress heap i := by
  intro equal
  have natural := congrArg BitVec.toNat equal
  rw [address_nat heap slot space inside,cell.word_nat heap placed space i digit] at natural
  have bounds := cell.bounds placed
  omega

theorem outside_floor (heap slot : Nat) (space : heap+scratchBytes≤2^64) (inside : slot<64) :
    (slotAddress heap slot).toNat<heap+512 := by
  rw [address_nat heap slot space inside]
  omega

theorem ControlFrame.refl (s : State) (heap : Nat) : ControlFrame s s heap := fun _ _ => rfl
theorem ControlFrame.trans {s t u : State} {heap : Nat}
    (left : ControlFrame s t heap) (right : ControlFrame t u heap) : ControlFrame s u heap :=
  fun slot inside => (right slot inside).trans (left slot inside)
theorem of_memory {s t : State} {heap : Nat} (memory : t.mem=s.mem) : ControlFrame s t heap :=
  fun slot _ => congrArg (fun mem => mem (slotAddress heap slot)) memory

theorem of_output {s t : State} {heap : Nat} {target : Cell}
    (space : heap+scratchBytes≤2^64) (placed : target.placed)
    (frame : ∀ address,
      (∀ i<target.kind.capacity,address≠atOffset (target.pointer heap) i) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 →
      t.getMem address=s.getMem address) : ControlFrame s t heap := by
  intro slot inside
  apply frame
  · intro i hi
    rw [target.word_digit]
    exact cell_apart heap slot target space inside placed (i+2) (by omega)
  · rw [← length_address]
    exact cell_apart heap slot target space inside placed 0 (by omega)
  · rw [← sign_address]
    exact cell_apart heap slot target space inside placed 1 (by omega)

theorem of_floor {s t : State} {heap : Nat} {target : Cell} {count : Nat}
    (space : heap+scratchBytes≤2^64) (placed : target.placed) (fits : count≤target.kind.capacity)
    (frame : ∀ address,
      (address.toNat<heap+512 ∨ heap+512+Digit32FloorGeometry.bytes≤address.toNat) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 →
      (∀ i<count,address≠atOffset (target.pointer heap) i) →
      t.getMem address=s.getMem address) : ControlFrame s t heap := by
  intro slot inside
  apply frame
  · exact Or.inl (outside_floor heap slot space inside)
  · rw [← length_address]
    exact cell_apart heap slot target space inside placed 0 (by omega)
  · rw [← sign_address]
    exact cell_apart heap slot target space inside placed 1 (by omega)
  · intro i hi
    rw [target.word_digit]
    exact cell_apart heap slot target space inside placed (i+2) (by omega)

theorem call_frame (offset : BitVec 21) {s t : State} {heap : Nat}
    (frame : ControlFrame (CallExecution.callState offset s) t heap) :
    ControlFrame s (CallExecution.returnState t) heap := by
  intro slot inside
  exact CallExecution.call_frame offset s t (slotAddress heap slot) (frame slot inside)

theorem call_realizes (offset : BitVec 21) {s : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) : Realizes (CallExecution.callState offset s) heap values :=
  realizes_of_memory realizes (CallExecution.call_memory offset s)

theorem return_realizes {s : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) : Realizes (CallExecution.returnState s) heap values :=
  realizes_of_memory realizes rfl

end HermiteSVP.Lll.CellControl64
