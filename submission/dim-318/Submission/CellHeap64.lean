import Submission.CellLayout64
import Submission.Digit32Cell

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace HermiteSVP.Lll.CellHeap64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 Digit32MemorySplice SignedMemory

abbrev Heap := Cell → Int
def value (s : State) (heap : Nat) (cell : Cell) : Int := Digit32Cell.value s (cell.pointer heap)
def Realizes (s : State) (heap : Nat) (values : Heap) : Prop :=
  ∀ cell,cell.placed → Digit32Cell.Valid s (cell.pointer heap) cell.kind.capacity ∧ value s heap cell=values cell
def Frame (s t : State) (heap : Nat) (cell : Cell) : Prop :=
  ∀ i<cell.kind.capacity+2,t.getMem (cell.wordAddress heap i)=s.getMem (cell.wordAddress heap i)

theorem length_address (heap : Nat) (cell : Cell) : cell.wordAddress heap 0=cell.pointer heap-16 := by
  rw [cell.header_pointer]
  simp [Cell.wordAddress]
theorem sign_address (heap : Nat) (cell : Cell) : cell.wordAddress heap 1=cell.pointer heap-8 := by
  change BitVec.ofNat 64 (heap+cell.offset+8)=BitVec.ofNat 64 (heap+cell.offset+16)-8
  conv_rhs => rw [show heap+cell.offset+16=(heap+cell.offset+8)+8 by omega,BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm

theorem Frame.length {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell) :
    t.getMem (cell.pointer heap-16)=s.getMem (cell.pointer heap-16) := by
  rw [← length_address]
  exact frame 0 (by omega)
theorem Frame.sign {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell) :
    t.getMem (cell.pointer heap-8)=s.getMem (cell.pointer heap-8) := by
  rw [← sign_address]
  exact frame 1 (by omega)
theorem Frame.usedLength {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell) :
    Digit32Cell.usedLength t (cell.pointer heap)=Digit32Cell.usedLength s (cell.pointer heap) :=
  congrArg BitVec.toNat frame.length
theorem Frame.read {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell)
    (count : Nat) (inside : count≤cell.kind.capacity) :
    t.readWords (cell.pointer heap) count=s.readWords (cell.pointer heap) count := by
  apply readWords_of_frame
  intro i hi
  change t.getMem (atOffset (cell.pointer heap) i)=s.getMem (atOffset (cell.pointer heap) i)
  rw [cell.word_digit]
  exact frame (i+2) (by omega)
theorem Frame.words {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell)
    (valid : Digit32Cell.Valid s (cell.pointer heap) cell.kind.capacity) :
    Digit32Cell.words t (cell.pointer heap)=Digit32Cell.words s (cell.pointer heap) := by
  unfold Digit32Cell.words
  rw [frame.usedLength]
  exact frame.read _ valid.fits
theorem Frame.valid {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell)
    (valid : Digit32Cell.Valid s (cell.pointer heap) cell.kind.capacity) :
    Digit32Cell.Valid t (cell.pointer heap) cell.kind.capacity := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [frame.usedLength];exact valid.positive
  · rw [frame.usedLength];exact valid.fits
  · rw [frame.words valid];exact valid.digits
  · rw [frame.words valid];exact valid.canonical
  · rw [frame.sign];exact valid.signBit
theorem Frame.value {s t : State} {heap : Nat} {cell : Cell} (frame : Frame s t heap cell)
    (valid : Digit32Cell.Valid s (cell.pointer heap) cell.kind.capacity) : value t heap cell=value s heap cell := by
  unfold CellHeap64.value Digit32Cell.value Digit32Cell.sign
  rw [frame.sign,frame.words valid]

def assign (values : Heap) (target : Cell) (integer : Int) : Heap :=
  fun cell => if cell=target then integer else values cell
theorem Realizes.assign {s t : State} {heap : Nat} {values : Heap} (realizes : Realizes s heap values)
    (target : Cell) (integer : Int)
    (valid : Digit32Cell.Valid t (target.pointer heap) target.kind.capacity)
    (result : value t heap target=integer)
    (frame : ∀ cell,cell.placed → cell≠target → Frame s t heap cell) :
    Realizes t heap (assign values target integer) := by
  intro cell placed
  by_cases same : cell=target
  · subst cell
    exact ⟨valid,by simpa [CellHeap64.assign] using result⟩
  · have prior := realizes cell placed
    have unchanged := frame cell placed same
    refine ⟨unchanged.valid prior.1,?_⟩
    rw [unchanged.value prior.1]
    simpa [CellHeap64.assign,same] using prior.2

/-- A leaf's output-only memory footprint preserves every other cell, including its headers. -/
theorem frame_of_output {s t : State} {heap : Nat} {target cell : Cell}
    (space : heap+scratchBytes≤2^64) (targetPlaced : target.placed) (cellPlaced : cell.placed)
    (different : cell≠target)
    (outside : ∀ address,
      (∀ i<target.kind.capacity,address≠atOffset (target.pointer heap) i) →
      address≠target.pointer heap-16 → address≠target.pointer heap-8 →
      t.getMem address=s.getMem address) : Frame s t heap cell := by
  intro j hj
  apply outside
  · intro i hi
    rw [target.word_digit]
    exact cell.words_apart heap target cellPlaced targetPlaced different space j (i+2) hj (by omega)
  · rw [← length_address]
    exact cell.words_apart heap target cellPlaced targetPlaced different space j 0 hj (by omega)
  · rw [← sign_address]
    exact cell.words_apart heap target cellPlaced targetPlaced different space j 1 hj (by omega)

theorem realizes_of_memory {s t : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) (memory : t.mem=s.mem) : Realizes t heap values := by
  intro cell placed
  have frame : Frame s t heap cell := by
    intro i hi
    exact congrArg (fun mem => mem (cell.wordAddress heap i)) memory
  have prior := realizes cell placed
  exact ⟨frame.valid prior.1,(frame.value prior.1).trans prior.2⟩

end HermiteSVP.Lll.CellHeap64
