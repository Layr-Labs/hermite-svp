import RiscvCandidate.ProgramDivInitialize
import RiscvCandidate.ProgramDivBodyCommon

/-! Shared-frame save and zero initialization for a full division call. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

def divisionEntryEnd (state : State) : State :=
  initializeEnd (ProgramFrame144.saveEnd state)

theorem save_source (state : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores state base negative digits) (safe : SlotSafe base)
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint base 4096 (ProgramFrame144.frameBase state) 144) :
    Stores (ProgramFrame144.saveEnd state) base negative digits := by
  apply stores_of_slot_memory state _ base negative digits stored
  intro offset inside
  apply ProgramFrame144.saveEnd_memory_frame
  intro i hi
  exact wordAddress_separate safe frameSafe disjoint offset (8 * i) inside (by omega)

theorem stored_positive_length (state : State) (base : Word) (negative : Bool)
    (digits : List Nat) (stored : Stores state base negative digits)
    (positive : 0 < limbValue digits) : state.getMem (base + 8) ≠ 0 := by
  have nonempty : digits ≠ [] := by rintro rfl; simp [limbValue] at positive
  have lengthPositive := List.length_pos_iff.mpr nonempty
  have room : digits.length ≤ 256 := stored.2.2.1
  rw [stored.2.1]
  intro equality
  have length := congrArg BitVec.toNat equality
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : digits.length < 2 ^ 64)] at length
  change digits.length = 0 at length
  omega

theorem saved_divisor_headers (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x12) false digits)
    (positive : 0 < limbValue digits) (safe : SlotSafe (state.getReg .x12))
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint (state.getReg .x12) 4096 (ProgramFrame144.frameBase state) 144) :
    (ProgramFrame144.saveEnd state).getMem ((ProgramFrame144.saveEnd state).getReg .x12 + 8) ≠ 0 ∧
      (ProgramFrame144.saveEnd state).getMem ((ProgramFrame144.saveEnd state).getReg .x12) = 0 := by
  rw [ProgramFrame144.saveEnd_registers state .x12 (by decide)]
  have saved := save_source state _ false digits stored safe frameSafe disjoint
  exact ⟨stored_positive_length _ _ _ _ saved positive, saved.1⟩

theorem saved_entry_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836)) :
    (ProgramFrame144.saveEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 854) := by
  rw [ProgramFrame144.saveEnd_pc, pc]
  rfl

theorem run_entry (state : State) (divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (divisorStored : Stores state (state.getReg .x12) false divisor)
    (positive : 0 < limbValue divisor)
    (quotientSafe : SlotSafe (state.getReg .x10))
    (numeratorSafe : SlotSafe (state.getReg .x11))
    (divisorSafe : SlotSafe (state.getReg .x12))
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (divisorFrame : RegionsDisjoint (state.getReg .x12) 4096
      (ProgramFrame144.frameBase state) 144) :
    Runs Program.image state (divisionEntryEnd state) 38 38 := by
  have save := ProgramFrame144.run_save state 836 (Or.inr (Or.inr rfl)) pc frameSafe
  have headers := saved_divisor_headers state divisor divisorStored positive divisorSafe frameSafe divisorFrame
  have initialization := run_initialize (ProgramFrame144.saveEnd state) (saved_entry_pc state pc)
    (by rw [ProgramFrame144.saveEnd_registers state .x10 (by decide)]; exact quotientSafe)
    (by rw [ProgramFrame144.saveEnd_registers state .x11 (by decide)]; exact numeratorSafe)
    (by rw [ProgramFrame144.saveEnd_registers state .x12 (by decide)]; exact divisorSafe)
    remainderSafe headers.1 headers.2
  exact save.thenDo initialization

theorem divisionEntryEnd_pc (state : State) (divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (divisorStored : Stores state (state.getReg .x12) false divisor)
    (positive : 0 < limbValue divisor)
    (divisorSafe : SlotSafe (state.getReg .x12))
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (divisorFrame : RegionsDisjoint (state.getReg .x12) 4096
      (ProgramFrame144.frameBase state) 144) :
    (divisionEntryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 868) := by
  have headers := saved_divisor_headers state divisor divisorStored positive divisorSafe frameSafe divisorFrame
  exact initializeEnd_pc _ (saved_entry_pc state pc) headers.1 headers.2

theorem divisionEntryEnd_quotient (state : State) :
    Stores (divisionEntryEnd state) (state.getReg .x10) false [] := by
  have stored := initializeEnd_quotient (ProgramFrame144.saveEnd state)
  simpa only [ProgramFrame144.saveEnd_registers state .x10 (by decide), divisionEntryEnd] using stored

theorem divisionEntryEnd_remainder (state : State) :
    Stores (divisionEntryEnd state) remainderAddress false [] :=
  initializeEnd_remainder (ProgramFrame144.saveEnd state)

theorem divisionEntryEnd_sp (state : State) :
    (divisionEntryEnd state).getReg .x2 = ProgramFrame144.frameBase state := by
  rw [divisionEntryEnd, initializeEnd_register _ .x2 (by decide) (by decide)]
  exact ProgramFrame144.saveEnd_sp state

theorem divisionEntryEnd_q (state : State) :
    (divisionEntryEnd state).getReg .x16 = state.getReg .x10 := by
  rw [divisionEntryEnd, initializeEnd_register _ .x16 (by decide) (by decide)]
  simp only [prepareRegister, if_pos (by decide : 1 ≤ 12)]
  exact ProgramFrame144.saveEnd_registers state .x10 (by decide)

theorem divisionEntryEnd_n (state : State) :
    (divisionEntryEnd state).getReg .x17 = state.getReg .x11 := by
  rw [divisionEntryEnd, initializeEnd_register _ .x17 (by decide) (by decide)]
  simp only [prepareRegister, if_pos (by decide : 2 ≤ 12)]
  exact ProgramFrame144.saveEnd_registers state .x11 (by decide)

theorem divisionEntryEnd_d (state : State) :
    (divisionEntryEnd state).getReg .x18 = state.getReg .x12 := by
  rw [divisionEntryEnd, initializeEnd_register _ .x18 (by decide) (by decide)]
  simp only [prepareRegister, if_pos (by decide : 3 ≤ 12)]
  exact ProgramFrame144.saveEnd_registers state .x12 (by decide)

theorem divisionEntryEnd_sign (state : State) (negative : Bool) (numerator : List Nat)
    (stored : Stores state (state.getReg .x11) negative numerator)
    (safe : SlotSafe (state.getReg .x11))
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint (state.getReg .x11) 4096 (ProgramFrame144.frameBase state) 144) :
    (divisionEntryEnd state).getReg .x19 = if negative then 1 else 0 := by
  have saved := save_source state _ negative numerator stored safe frameSafe disjoint
  rw [divisionEntryEnd, initializeEnd_register _ .x19 (by decide) (by decide)]
  simp only [prepareRegister, if_pos (by decide : 4 ≤ 12),
    ProgramFrame144.saveEnd_registers state .x11 (by decide)]
  exact saved.1

theorem divisionEntryEnd_counter (state : State) (negative : Bool) (numerator : List Nat)
    (stored : Stores state (state.getReg .x11) negative numerator)
    (safe : SlotSafe (state.getReg .x11))
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint (state.getReg .x11) 4096 (ProgramFrame144.frameBase state) 144) :
    (divisionEntryEnd state).getReg .x20 = BitVec.ofNat 64 (32 * numerator.length) := by
  apply initializeEnd_counter (ProgramFrame144.saveEnd state) negative numerator
  rw [ProgramFrame144.saveEnd_registers state .x11 (by decide)]
  exact save_source state _ negative numerator stored safe frameSafe disjoint

theorem divisionEntryEnd_memory (state : State) (address : Word)
    (outsideQ : OutsideSlot address (state.getReg .x10))
    (outsideR : OutsideSlot address remainderAddress)
    (outsideFrame : ∀ i < 17, address ≠ wordAddress (ProgramFrame144.frameBase state) (8 * i)) :
    (divisionEntryEnd state).getMem address = state.getMem address := by
  rw [divisionEntryEnd, initializeEnd_memory,
    ProgramFrame144.saveEnd_registers state .x10 (by decide)]
  have neqQ0 : address ≠ state.getReg .x10 := by simpa [wordAddress] using outsideQ 0 (by decide)
  have neqR0 : address ≠ remainderAddress := by simpa [wordAddress] using outsideR 0 (by decide)
  have neqQ8 : address ≠ state.getReg .x10 + 8 := outsideQ 8 (by decide)
  have neqR8 : address ≠ remainderAddress + 8 := outsideR 8 (by decide)
  rw [if_neg (by tauto)]
  exact ProgramFrame144.saveEnd_memory_frame state address outsideFrame

theorem divisionEntryEnd_source (state : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores state base negative digits)
    (safe : SlotSafe base)
    (quotientSafe : SlotSafe (state.getReg .x10))
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (quotientDisjoint : SlotsDisjoint base (state.getReg .x10))
    (remainderDisjoint : SlotsDisjoint base remainderAddress)
    (frameDisjoint : RegionsDisjoint base 4096 (ProgramFrame144.frameBase state) 144) :
    Stores (divisionEntryEnd state) base negative digits := by
  apply stores_of_slot_memory state _ base negative digits stored
  intro offset inside
  apply divisionEntryEnd_memory
  · exact outside_of_disjoint safe quotientSafe quotientDisjoint offset inside
  · exact outside_of_disjoint safe remainderSafe remainderDisjoint offset inside
  · intro i hi
    exact wordAddress_separate safe frameSafe frameDisjoint offset (8 * i) inside (by omega)

theorem divisionEntryEnd_intact (state : State)
    (quotientSafe : SlotSafe (state.getReg .x10))
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (quotientDisjoint : RegionsDisjoint (state.getReg .x10) 4096
      (ProgramFrame144.frameBase state) 144)
    (remainderDisjoint : RegionsDisjoint remainderAddress 4096
      (ProgramFrame144.frameBase state) 144) :
    ProgramFrame144.Intact state (divisionEntryEnd state) := by
  refine ⟨divisionEntryEnd_sp state, ?_⟩
  intro i
  rw [divisionEntryEnd, initializeEnd_memory,
    ProgramFrame144.saveEnd_registers state .x10 (by decide)]
  have separateQ (offset : Nat) (inside : offset < 4096) :
      wordAddress (ProgramFrame144.frameBase state) (8 * i.val) ≠
        wordAddress (state.getReg .x10) offset :=
    wordAddress_separate frameSafe quotientSafe quotientDisjoint.symm _ offset (by omega) inside
  have separateR (offset : Nat) (inside : offset < 4096) :
      wordAddress (ProgramFrame144.frameBase state) (8 * i.val) ≠ wordAddress remainderAddress offset :=
    wordAddress_separate frameSafe remainderSafe remainderDisjoint.symm _ offset (by omega) inside
  have neqQ0 := separateQ 0 (by decide)
  have neqQ8 := separateQ 8 (by decide)
  have neqR0 := separateR 0 (by decide)
  have neqR8 := separateR 8 (by decide)
  have nq0 : wordAddress (ProgramFrame144.frameBase state) (8 * i.val) ≠ state.getReg .x10 := by
    simpa [wordAddress] using neqQ0
  have nr0 : wordAddress (ProgramFrame144.frameBase state) (8 * i.val) ≠ remainderAddress := by
    simpa [wordAddress] using neqR0
  have outside : ¬(wordAddress (ProgramFrame144.frameBase state) (8 * i.val) = remainderAddress + 8 ∨
      wordAddress (ProgramFrame144.frameBase state) (8 * i.val) = remainderAddress ∨
      wordAddress (ProgramFrame144.frameBase state) (8 * i.val) = state.getReg .x10 + 8 ∨
      wordAddress (ProgramFrame144.frameBase state) (8 * i.val) = state.getReg .x10) := by
    rintro (h | h | h | h)
    · exact neqR8 h
    · exact nr0 h
    · exact neqQ8 h
    · exact nq0 h
  rw [if_neg outside]
  exact ProgramFrame144.saveEnd_saved state frameSafe i

attribute [irreducible] divisionEntryEnd

end HermiteSVP.RiscvCandidate.ProgramDiv
