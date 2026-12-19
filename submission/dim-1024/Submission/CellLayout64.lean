import Submission.Digit32FloorGeometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellLayout64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

def scratchBytes : Nat := 297132359760
inductive Kind where
  | basis | nu | determinant | gram | activeBasis | activeNu | wide | quotient | saved | constant
  deriving DecidableEq, Repr
def Kind.capacity : Kind → Nat
  | .basis => 19 | .nu | .determinant | .saved => 35137 | .gram => 35
  | .activeBasis => 17618 | .activeNu => 52737 | .wide => 18022400 | .quotient => 17601 | .constant => 1
def Kind.count : Kind → Nat
  | .basis | .nu | .gram => 1048576 | .determinant => 1025 | .activeBasis | .activeNu => 1024
  | .wide | .constant => 4 | .quotient => 1 | .saved => 6
def Kind.base : Kind → Nat
  | .basis => 432538256 | .nu => 608699024 | .determinant => 295376519152 | .gram => 295664877552
  | .activeBasis => 295975256048 | .activeNu => 296119959536 | .wide => 296552497136
  | .quotient => 297129738224 | .saved => 297130262512 | .constant => 297132359664
def Kind.stride (kind : Kind) : Nat := 16+8*kind.capacity
def Kind.limit (kind : Kind) : Nat := kind.base+kind.stride*kind.count

structure Cell where
  kind : Kind
  index : Nat
  deriving DecidableEq, Repr
def Cell.placed (cell : Cell) : Prop := cell.index<cell.kind.count
def Cell.offset (cell : Cell) : Nat := cell.kind.base+cell.kind.stride*cell.index
def Cell.finish (cell : Cell) : Nat := cell.offset+cell.kind.stride
def Cell.pointer (heap : Nat) (cell : Cell) : Word := BitVec.ofNat 64 (heap+cell.offset+16)

theorem stride_positive (kind : Kind) : 0<kind.stride := by unfold Kind.stride;omega
theorem block_extent (kind : Kind) : 432538256≤kind.base ∧ kind.limit≤scratchBytes := by cases kind <;> decide
theorem block_apart (left right : Kind) (different : left≠right) :
    left.limit≤right.base ∨ right.limit≤left.base := by cases left <;> cases right <;> first | contradiction | decide

theorem Cell.extent (cell : Cell) (placed : cell.placed) :
    cell.kind.base≤cell.offset ∧ cell.finish≤cell.kind.limit := by
  have bound := Nat.mul_le_mul_left cell.kind.stride (show cell.index+1≤cell.kind.count from placed)
  rw [Nat.mul_add,Nat.mul_one] at bound
  unfold Cell.finish Cell.offset Kind.limit
  omega
theorem Cell.bounds (cell : Cell) (placed : cell.placed) :
    432538256≤cell.offset ∧ cell.finish≤scratchBytes := by
  have block := block_extent cell.kind
  have within := cell.extent placed
  omega
theorem Cell.ordered (left right : Cell) (same : left.kind=right.kind) (less : left.index<right.index) :
    left.finish≤right.offset := by
  have bound := Nat.mul_le_mul_left left.kind.stride (show left.index+1≤right.index from less)
  rw [Nat.mul_add,Nat.mul_one] at bound
  unfold Cell.finish Cell.offset
  rw [← same]
  omega
theorem Cell.apart (left right : Cell) (leftPlaced : left.placed) (rightPlaced : right.placed)
    (different : left≠right) : left.finish≤right.offset ∨ right.finish≤left.offset := by
  by_cases same : left.kind=right.kind
  · have indexNe : left.index≠right.index := by
      intro equal
      apply different
      cases left
      cases right
      simp_all
    rcases Nat.lt_or_gt_of_ne indexNe with less|greater
    · exact Or.inl (left.ordered right same less)
    · exact Or.inr (right.ordered left same.symm greater)
  · have positions := block_apart left.kind right.kind same
    have leftWithin := left.extent leftPlaced
    have rightWithin := right.extent rightPlaced
    omega

theorem Cell.aligned (cell : Cell) : cell.offset%8=0 := by
  have hb : cell.kind.base%8=0 := by cases cell.kind <;> decide
  have hs : cell.kind.stride%8=0 := by cases cell.kind <;> decide
  rw [Cell.offset,Nat.add_mod,Nat.mul_mod,hb,hs,Nat.zero_mul]

theorem pointer_nat (heap : Nat) (cell : Cell) (placed : cell.placed)
    (space : heap+scratchBytes≤2^64) : (cell.pointer heap).toNat=heap+cell.offset+16 := by
  have bounds := cell.bounds placed
  have positive : 0<cell.kind.capacity := by cases cell.kind <;> decide
  have below : heap+cell.offset+16<2^64 := by
    unfold Cell.finish Kind.stride at bounds
    omega
  exact Nat.mod_eq_of_lt below

theorem pointer_space (heap : Nat) (cell : Cell) (placed : cell.placed)
    (space : heap+scratchBytes≤2^64) :
    16≤(cell.pointer heap).toNat ∧ (cell.pointer heap).toNat+8*cell.kind.capacity≤2^64 := by
  rw [pointer_nat heap cell placed space]
  have bounds := cell.bounds placed
  unfold Cell.finish Kind.stride at bounds
  omega

theorem floor_fits (heap : Nat) (space : heap+scratchBytes≤2^64) (aligned : heap%8=0) :
    Digit32FloorGeometry.Fits (heap+512) := by
  constructor
  · unfold Digit32FloorGeometry.bytes scratchBytes at *
    omega
  · omega

def Cell.wordAddress (heap : Nat) (cell : Cell) (index : Nat) : Word :=
  BitVec.ofNat 64 (heap+cell.offset+8*index)

theorem Cell.word_nat (heap : Nat) (cell : Cell) (placed : cell.placed)
    (space : heap+scratchBytes≤2^64) (index : Nat) (inside : index<cell.kind.capacity+2) :
    (cell.wordAddress heap index).toNat=heap+cell.offset+8*index := by
  have bounds := cell.bounds placed
  have bound : heap+cell.offset+8*index<2^64 := by
    unfold Cell.finish Kind.stride at bounds
    omega
  exact Nat.mod_eq_of_lt bound

theorem Cell.header_pointer (heap : Nat) (cell : Cell) :
    cell.pointer heap-16=BitVec.ofNat 64 (heap+cell.offset) := by
  rw [Cell.pointer,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Cell.word_header (heap : Nat) (cell : Cell) (index : Nat) :
    Digit32MemorySplice.atOffset (cell.pointer heap-16) index=cell.wordAddress heap index := by
  rw [cell.header_pointer,Digit32MemorySplice.atOffset,← BitVec.ofNat_add]
  rfl

theorem Cell.word_digit (heap : Nat) (cell : Cell) (index : Nat) :
    Digit32MemorySplice.atOffset (cell.pointer heap) index=cell.wordAddress heap (index+2) := by
  rw [Cell.pointer,Digit32MemorySplice.atOffset,← BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem Cell.words_apart (heap : Nat) (left right : Cell)
    (leftPlaced : left.placed) (rightPlaced : right.placed) (different : left≠right)
    (space : heap+scratchBytes≤2^64) (i j : Nat)
    (iBound : i<left.kind.capacity+2) (jBound : j<right.kind.capacity+2) :
    left.wordAddress heap i≠right.wordAddress heap j := by
  intro same
  have equal := congrArg BitVec.toNat same
  rw [left.word_nat heap leftPlaced space i iBound,right.word_nat heap rightPlaced space j jBound] at equal
  have apart := left.apart right leftPlaced rightPlaced different
  unfold Cell.finish Kind.stride at apart
  omega

theorem Cell.outside_floor (heap : Nat) (cell : Cell) (placed : cell.placed)
    (space : heap+scratchBytes≤2^64) :
    Digit32FloorGeometry.OutsideScratch (heap+512) (cell.pointer heap-16) (cell.kind.capacity+2) := by
  intro i hi
  rw [cell.word_header,cell.word_nat heap placed space i hi]
  right
  have bounds := cell.bounds placed
  unfold Digit32FloorGeometry.bytes
  omega

end HermiteSVP.Lll.CellLayout64
