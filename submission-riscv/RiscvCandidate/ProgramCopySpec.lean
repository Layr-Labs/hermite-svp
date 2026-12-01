import RiscvCandidate.ProgramCopyCall
import RiscvCandidate.ProgramLayout

namespace HermiteSVP.RiscvCandidate.ProgramMemory

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

theorem copyEnd_memory_frame (state : State) (count : Nat) (address : BitVec 64)
    (sign : address ≠ state.getReg .x10)
    (length : address ≠ state.getReg .x10 + 8)
    (digits : ∀ i < count, address ≠ limbAddress (state.getReg .x10) i) :
    (copyEnd state count).getMem address = state.getMem address := by
  rw [copyEnd_memory]
  have outside : ∀ i < count,
      address ≠ (copyPrologueEnd state).getReg .x10 + BitVec.ofNat 64 (8 * i) := by
    intro i hi
    rw [(copyPrologueEnd_registers state).1, limb_offset]
    exact digits i hi
  rw [copyDigitsEnd_memory_frame _ count address outside, copyPrologueEnd_memory,
    if_neg length, if_neg sign]

private theorem header_ne_limb (base : BitVec 64) (safe : SlotSafe base)
    (offset : Nat) (header : offset = 0 ∨ offset = 8)
    (index : Nat) (bounded : index < 256) :
    wordAddress base offset ≠ limbAddress base index := by
  intro equal
  have offsets := (wordAddress_injective safe offset (16 + 8 * index)
    (by rcases header with rfl | rfl <;> decide)
    (by change 16 + 8 * index ≤ 4096; omega)).mp equal
  rcases header with rfl | rfl <;> omega

theorem copyEnd_headers (state : State) (count : Nat) (bounded : count ≤ 256)
    (destination : SlotSafe (state.getReg .x10)) :
    (copyEnd state count).getMem (state.getReg .x10) =
        state.getMem (state.getReg .x11) ∧
      (copyEnd state count).getMem (state.getReg .x10 + 8) =
        state.getMem (state.getReg .x11 + 8) := by
  have outside (offset : Nat) (header : offset = 0 ∨ offset = 8) :
      ∀ i < count, wordAddress (state.getReg .x10) offset ≠
        (copyPrologueEnd state).getReg .x10 + BitVec.ofNat 64 (8 * i) := by
    intro i hi
    rw [(copyPrologueEnd_registers state).1, limb_offset]
    exact header_ne_limb _ destination offset header i (by omega)
  have signFrame := copyDigitsEnd_memory_frame (copyPrologueEnd state) count
    (wordAddress (state.getReg .x10) 0) (outside 0 (Or.inl rfl))
  have lengthFrame := copyDigitsEnd_memory_frame (copyPrologueEnd state) count
    (wordAddress (state.getReg .x10) 8) (outside 8 (Or.inr rfl))
  have distinct : state.getReg .x10 ≠ state.getReg .x10 + 8 := by
    have h := wordAddress_injective destination 0 8 (by decide) (by decide)
    simpa [wordAddress] using h.not.mpr (by decide : ¬(0 : Nat) = 8)
  have signFrame' : (copyDigitsEnd (copyPrologueEnd state) count).getMem (state.getReg .x10) =
      (copyPrologueEnd state).getMem (state.getReg .x10) := by
    simpa [wordAddress] using signFrame
  change (copyDigitsEnd (copyPrologueEnd state) count).getMem
      (state.getReg .x10 + 8) =
    (copyPrologueEnd state).getMem (state.getReg .x10 + 8) at lengthFrame
  rw [copyEnd_memory, copyEnd_memory, signFrame', lengthFrame,
    copyPrologueEnd_memory, copyPrologueEnd_memory]
  simp [distinct]

theorem copyEnd_stores (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x11) negative digits)
    (source : SlotSafe (state.getReg .x11))
    (destination : SlotSafe (state.getReg .x10))
    (disjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10)) :
    Stores (copyEnd state digits.length) (state.getReg .x10) negative digits := by
  have bounded : digits.length ≤ 256 := stored.2.2.1
  have headers := copyEnd_headers state digits.length bounded destination
  refine ⟨headers.1.trans stored.1, headers.2.trans stored.2.1,
    stored.2.2.1, stored.2.2.2.1, stored.2.2.2.2.1, stored.2.2.2.2.2.1, ?_⟩
  have separate (i : Nat) (hi : i < digits.length)
      (offset : Nat) (inside : offset < 4096) :
      limbAddress (state.getReg .x11) i ≠ wordAddress (state.getReg .x10) offset := by
    apply wordAddress_separate source destination disjoint (16 + 8 * i) offset
    · change 16 + 8 * i < 4096
      omega
    · exact inside
  have injective : Function.Injective
      (fun i : Fin digits.length => (copyPrologueEnd state).getReg .x10 +
        BitVec.ofNat 64 (8 * i.val)) := by
    intro i j equal
    dsimp only at equal
    rw [(copyPrologueEnd_registers state).1, limb_offset, limb_offset] at equal
    have offsets := (wordAddress_injective destination (16 + 8 * i.val)
      (16 + 8 * j.val) (by change 16 + 8 * i.val ≤ 4096; omega)
      (by change 16 + 8 * j.val ≤ 4096; omega)).mp equal
    apply Fin.ext
    omega
  have loopDisjoint : ∀ i < digits.length, ∀ j < digits.length,
      (copyPrologueEnd state).getReg .x11 + BitVec.ofNat 64 (8 * i) ≠
        (copyPrologueEnd state).getReg .x10 + BitVec.ofNat 64 (8 * j) := by
    intro i hi j hj
    rw [(copyPrologueEnd_registers state).1, (copyPrologueEnd_registers state).2.1,
      limb_offset, limb_offset]
    exact separate i hi (16 + 8 * j) (by omega)
  intro i
  have output := copyDigitsEnd_copied (copyPrologueEnd state) digits.length
    injective loopDisjoint i.val i.isLt
  rw [(copyPrologueEnd_registers state).1, (copyPrologueEnd_registers state).2.1,
    limb_offset, limb_offset] at output
  rw [copyEnd_memory, output, copyPrologueEnd_memory]
  have notSign : limbAddress (state.getReg .x11) i.val ≠ state.getReg .x10 := by
    simpa [wordAddress] using separate i.val i.isLt 0 (by decide)
  have notLength : limbAddress (state.getReg .x11) i.val ≠ state.getReg .x10 + 8 := by
    exact separate i.val i.isLt 8 (by decide)
  rw [if_neg notLength, if_neg notSign]
  exact stored.2.2.2.2.2.2 i

/-- The public callable copy contract uses whole-slot safety and canonical storage. -/
theorem run_copy_stored (state : State) (negative : Bool) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.copyIndex))
    (stored : Stores state (state.getReg .x11) negative digits)
    (source : SlotSafe (state.getReg .x11))
    (destination : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (copyEnd state digits.length)
      (8 + 6 * digits.length) (8 + 6 * digits.length) := by
  apply run_copy state digits.length stored.2.2.1 pc stored.2.1
  · simpa [wordAddress] using slotWord_access source 0 (by decide)
  · exact slotWord_access source 1 (by decide)
  · simpa [wordAddress] using slotWord_access destination 0 (by decide)
  · exact slotWord_access destination 1 (by decide)
  · intro i hi
    exact slotLimb_access source i (by have := stored.2.2.1; omega)
  · intro i hi
    exact slotLimb_access destination i (by have := stored.2.2.1; omega)

end HermiteSVP.RiscvCandidate.ProgramMemory
