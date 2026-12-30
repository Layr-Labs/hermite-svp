import Submission.CellHeap64
import Submission.CellClear64Execution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.CellPorts64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 Digit32MemorySplice

structure Access (whole : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop where
  aligned : heap%8=0
  words : ∀offset,offset+8≤scratchBytes → offset%8=0 →
    NormalizedQuotientSafety.ReadWrite whole regions (BitVec.ofNat 64 (heap+offset))

variable {whole : Image} {regions : Option MemoryRegions} {heap : Nat}

theorem capacity_positive (kind : Kind) : 0<kind.capacity := by cases kind <;> decide
theorem capacity_bound (kind : Kind) : kind.capacity≤18022400 := by cases kind <;> decide

theorem Access.word (access : Access whole regions heap) (cell : Cell) (placed : cell.placed)
    (i : Nat) (inside : i<cell.kind.capacity+2) :
    NormalizedQuotientSafety.ReadWrite whole regions (cell.wordAddress heap i) := by
  have bounds := cell.bounds placed
  unfold Cell.finish Kind.stride at bounds
  have port := access.words (cell.offset+8*i) (by omega) (by have alignment:=cell.aligned;omega)
  simpa only [Cell.wordAddress,Nat.add_assoc] using port

theorem Access.length (access : Access whole regions heap) (cell : Cell) (placed : cell.placed) :
    NormalizedQuotientSafety.ReadWrite whole regions (cell.pointer heap-16) := by
  rw [← CellHeap64.length_address]
  exact access.word cell placed 0 (by omega)

theorem Access.sign (access : Access whole regions heap) (cell : Cell) (placed : cell.placed) :
    NormalizedQuotientSafety.ReadWrite whole regions (cell.pointer heap-8) := by
  rw [← CellHeap64.sign_address]
  exact access.word cell placed 1 (by omega)

theorem Access.digit (access : Access whole regions heap) (cell : Cell) (placed : cell.placed)
    (i : Nat) (inside : i<cell.kind.capacity) :
    NormalizedQuotientSafety.ReadWrite whole regions (atOffset (cell.pointer heap) i) := by
  rw [cell.word_digit]
  exact access.word cell placed (i+2) (by omega)

theorem Access.read (access : Access whole regions heap) (cell : Cell) (placed : cell.placed)
    (count : Nat) (fits : count≤cell.kind.capacity) :
    ∀i<count,NormalizedQuotientSafety.Read whole regions (atOffset (cell.pointer heap) i) := by
  intro i hi
  have port := access.digit cell placed i (by omega)
  exact ⟨port.1,port.2.2⟩

theorem Access.write (access : Access whole regions heap) (cell : Cell) (placed : cell.placed)
    (count : Nat) (fits : count≤cell.kind.capacity) :
    ∀i<count,CellSetSmall64Safety.Write whole regions (atOffset (cell.pointer heap) i) := by
  intro i hi
  exact (access.digit cell placed i (by omega)).2

theorem Access.headers (access : Access whole regions heap) (cell : Cell) (placed : cell.placed) :
    ∀offset∈[16,8],NormalizedQuotientSafety.Read whole regions (cell.pointer heap-BitVec.ofNat 64 offset) := by
  intro offset member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact ⟨(access.length cell placed).1,(access.length cell placed).2.2⟩
  · exact ⟨(access.sign cell placed).1,(access.sign cell placed).2.2⟩

theorem Access.floor (access : Access whole regions heap) : Digit32FloorGeometry.Access whole regions (heap+512) := by
  intro offset inside aligned
  have port := access.words (512+offset) (by unfold Digit32FloorGeometry.bytes at inside;unfold scratchBytes;omega) (by omega)
  simpa only [Digit32FloorGeometry.address,Nat.add_assoc] using port

theorem Access.floor_fits (access : Access whole regions heap) (space : heap+scratchBytes≤2^64) :
    Digit32FloorGeometry.Fits (heap+512) := CellLayout64.floor_fits heap space access.aligned

theorem Access.clear (access : Access whole regions heap) : CellClear64.Access whole regions heap := by
  intro cell placed
  refine ⟨(access.length cell placed).2,(access.sign cell placed).2,?_⟩
  have first := (access.digit cell placed 0 (capacity_positive cell.kind)).2
  simpa only [CellSetSmall64Safety.Write,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using first

theorem room_space (cell : Cell) (placed : cell.placed) (space : heap+scratchBytes≤2^64)
    (count : Nat) (fits : count≤cell.kind.capacity) :
    16≤(cell.pointer heap).toNat ∧ (cell.pointer heap).toNat+8*count≤2^64 := by
  have bounds := pointer_space heap cell placed space
  exact ⟨bounds.1,by omega⟩

theorem digits_apart (left right : Cell) (leftPlaced : left.placed) (rightPlaced : right.placed)
    (different : left≠right) (space : heap+scratchBytes≤2^64) (leftCount rightCount : Nat)
    (leftFits : leftCount≤left.kind.capacity) (rightFits : rightCount≤right.kind.capacity) :
    ∀i<leftCount,∀j<rightCount,atOffset (left.pointer heap) i≠atOffset (right.pointer heap) j := by
  intro i hi j hj
  rw [left.word_digit,right.word_digit]
  exact left.words_apart heap right leftPlaced rightPlaced different space (i+2) (j+2) (by omega) (by omega)

theorem outside_floor (cell : Cell) (placed : cell.placed) (space : heap+scratchBytes≤2^64)
    (count : Nat) (fits : count≤cell.kind.capacity) :
    Digit32FloorGeometry.OutsideScratch (heap+512) (cell.pointer heap) count := by
  intro i hi
  have outside := cell.outside_floor heap placed space (i+2) (by omega)
  rw [cell.word_header,← cell.word_digit] at outside
  exact outside

end HermiteSVP.Lll.CellPorts64
