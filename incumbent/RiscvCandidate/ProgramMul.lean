import RiscvCandidate.ProgramLayout
import RiscvCandidate.LimbRowCorrectness
import RiscvCandidate.ProgramFast

/-!
Refinement of the candidate image's schoolbook multiplication routine.
The scalar row here is the exact sixteen-word block in `Program.image`.
-/

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 4096

theorem rowCode (i : Fin 16) :
    Program.image.code[Program.limb_row_blockIndex + i.val]? = limbRowCode[i.val]? := by
  rw [← fastCode_eq]; fin_cases i <;> rfl

theorem run_row (state : State) (count : Nat) (bounded : count ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.limb_row_blockIndex))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count)
    (source : ∀ i < count,
      accessValid (state.getReg .x12 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (destination : ∀ i ≤ count,
      accessValid (state.getReg .x14 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    Runs Program.image state (limbRowEnd count state) (14 * count + 2) (17 * count + 2) :=
  run_limbRow Program.image state Program.limb_row_blockIndex count (by decide)
    (by omega) pc counter rowCode source (fun i hi => destination i (by omega))

theorem row_pc (state : State) (count : Nat) (bounded : count ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.limb_row_blockIndex))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count) :
    (limbRowEnd count state).pc = BitVec.ofNat 64 (4096 + 4 * 772) :=
  limbRowEnd_pc count state Program.limb_row_blockIndex (by omega) pc counter

theorem row_cycle_bound (count : Nat) (bounded : count ≤ 256) :
    17 * count + 2 ≤ 4354 := by omega

theorem wordAddress_add (base : BitVec 64) (first second : Nat) :
    wordAddress base first + BitVec.ofNat 64 second =
      wordAddress base (first + second) := by
  simp only [wordAddress, BitVec.add_assoc, BitVec.ofNat_add]

theorem rowAddress_add (base : BitVec 64) (row index : Nat) :
    wordAddress base (16 + 8 * row) + BitVec.ofNat 64 (8 * index) =
      wordAddress base (16 + 8 * (row + index)) := by
  rw [wordAddress_add]
  congr 1
  omega

/-- Whole-slot assumptions discharge all modeled load/store guards and all
nonaliasing requirements for a row inside the multiplication output. -/
theorem row_buffers (sourceBase destinationBase : BitVec 64) (row count : Nat)
    (sourceSafe : SlotSafe sourceBase) (destinationSafe : SlotSafe destinationBase)
    (disjoint : SlotsDisjoint sourceBase destinationBase)
    (fit : row + count < Program.limbCapacity) :
    (∀ i < count,
      accessValid (wordAddress sourceBase 16 + BitVec.ofNat 64 (8 * i)) 8 = true) ∧
    (∀ i ≤ count,
      accessValid (wordAddress destinationBase (16 + 8 * row) +
        BitVec.ofNat 64 (8 * i)) 8 = true) ∧
    (∀ i < count, ∀ j ≤ count,
      wordAddress sourceBase 16 + BitVec.ofNat 64 (8 * i) ≠
        wordAddress destinationBase (16 + 8 * row) + BitVec.ofNat 64 (8 * j)) ∧
    (∀ i ≤ count, ∀ j ≤ count, i ≠ j →
      wordAddress destinationBase (16 + 8 * row) + BitVec.ofNat 64 (8 * i) ≠
        wordAddress destinationBase (16 + 8 * row) + BitVec.ofNat 64 (8 * j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [wordAddress_add]
    exact slotLimb_access sourceSafe i (by omega)
  · intro i hi
    rw [rowAddress_add]
    exact slotLimb_access destinationSafe (row + i) (by omega)
  · intro i hi j hj
    rw [wordAddress_add, rowAddress_add]
    apply wordAddress_separate sourceSafe destinationSafe disjoint
    · change 16 + 8 * i < 4096
      change row + count < 256 at fit
      omega
    · change 16 + 8 * (row + j) < 4096
      change row + count < 256 at fit
      omega
  · intro i hi j hj different
    rw [rowAddress_add, rowAddress_add]
    exact slotLimb_distinct destinationSafe (row + i) (row + j)
      (by omega) (by omega) (by omega)

/-- One exact image row returns the integer scalar product plus the previous
destination slice. The extra output cell holds the final carry. -/
theorem run_row_correct (state : State) (count row : Nat)
    (sourceBase destinationBase : BitVec 64)
    (sourceSafe : SlotSafe sourceBase) (destinationSafe : SlotSafe destinationBase)
    (disjoint : SlotsDisjoint sourceBase destinationBase)
    (fit : row + count < Program.limbCapacity)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.limb_row_blockIndex))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count)
    (sourcePointer : state.getReg .x12 = wordAddress sourceBase 16)
    (destinationPointer : state.getReg .x14 = wordAddress destinationBase (16 + 8 * row))
    (scalar : (state.getReg .x5).toNat < limbBase)
    (carry : state.getReg .x9 = 0)
    (source : ∀ i < count,
      (state.getMem (wordAddress sourceBase (16 + 8 * i))).toNat < limbBase)
    (destination : ∀ i < count,
      (state.getMem (wordAddress destinationBase (16 + 8 * (row + i)))).toNat < limbBase) :
    Runs Program.image state (limbRowEnd count state) (14 * count + 2) (17 * count + 2) ∧
    limbMemoryValue (limbRowEnd count state) (wordAddress destinationBase (16 + 8 * row))
        (count + 1) =
      (state.getReg .x5).toNat * limbMemoryValue state (wordAddress sourceBase 16) count +
        limbMemoryValue state (wordAddress destinationBase (16 + 8 * row)) count ∧
    ∀ i ≤ count,
      ((limbRowEnd count state).getMem
        (wordAddress destinationBase (16 + 8 * (row + i)))).toNat < limbBase := by
  obtain ⟨reads, writes, separate, distinct⟩ :=
    row_buffers sourceBase destinationBase row count sourceSafe destinationSafe disjoint fit
  have bounded : count ≤ 256 := by change row + count < 256 at fit; omega
  have arithmetic := limbRowEnd_correct count state scalar
    (by rw [carry]; decide)
    (by intro i hi; rw [sourcePointer, wordAddress_add]; exact source i hi)
    (by intro i hi; rw [destinationPointer, rowAddress_add]; exact destination i hi)
    (by simpa only [sourcePointer, destinationPointer] using separate)
    (by simpa only [destinationPointer] using distinct)
  refine ⟨run_row state count bounded pc counter
    (by simpa only [sourcePointer] using reads)
    (by simpa only [destinationPointer] using writes), ?_, ?_⟩
  · have carryNat : (state.getReg .x9).toNat = 0 := by rw [carry]; rfl
    simpa only [destinationPointer, sourcePointer, carryNat, Nat.add_zero]
      using arithmetic.1
  · simpa only [destinationPointer, rowAddress_add] using arithmetic.2

end HermiteSVP.RiscvCandidate.ProgramMul
