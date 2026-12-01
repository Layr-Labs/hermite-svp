import RiscvCandidate.ProgramDivBodyCommon

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem run_subtractCall (state : State) (remainder divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 884))
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (ordered : limbValue divisor ≤ limbValue remainder)
    (remainderRoom : remainder.length < 256) (divisorRoom : divisor.length < 256)
    (remainderSafe : SlotSafe remainderAddress) (scratchSafe : SlotSafe scratchAddress)
    (divisorSafe : SlotSafe (state.getReg .x18))
    (remainderScratch : SlotsDisjoint remainderAddress scratchAddress)
    (divisorScratch : SlotsDisjoint (state.getReg .x18) scratchAddress)
    (stack : RegionSafe (ProgramFrame144.frameBase state) 144)
    (remainderStack : RegionsDisjoint remainderAddress 4096
      (ProgramFrame144.frameBase state) 144)
    (scratchStack : RegionsDisjoint scratchAddress 4096
      (ProgramFrame144.frameBase state) 144)
    (divisorStack : RegionsDisjoint (state.getReg .x18) 4096
      (ProgramFrame144.frameBase state) 144) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps ≤ 37 * remainder.length + 100 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 888) ∧
      Stores finish scratchAddress false output ∧
      limbValue output = limbValue remainder - limbValue divisor ∧
      output.length ≤ remainder.length ∧ Preserved state finish ∧
      (∀ address, OutsideSlot address scratchAddress → OutsideStack state address →
        finish.getMem address = state.getMem address) := by
  let ready := blockEnd .subtract state
  have fields := subtract_fields state
  have frame : ProgramFrame144.frameBase ready = ProgramFrame144.frameBase state :=
    congrArg (fun value => value + signExtend12 (-144)) (preserved_block .subtract state).sp
  have storedR : Stores ready (ready.getReg .x11) false remainder := by
    rw [fields.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false remainder remainderStored
      (blockEnd_memory .subtract state)
  have storedD : Stores ready (ready.getReg .x12) false divisor := by
    rw [fields.2.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false divisor divisorStored
      (blockEnd_memory .subtract state)
  obtain ⟨subtracted, count, subRun, subBudget, subSpec⟩ :=
    ProgramAddSub.run_callable ready false false true remainder divisor
      (blockEnd_pc .subtract state pc) storedR storedD
      (by rw [fields.2.1]; exact remainderSafe)
      (by rw [fields.2.2.1]; exact divisorSafe)
      (by rw [fields.1]; exact scratchSafe)
      (by rw [fields.2.1, fields.1]; exact remainderScratch)
      (by rw [fields.2.2.1, fields.1]; exact divisorScratch)
      remainderRoom divisorRoom
      (by rw [frame]; exact stack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.2.1, frame]; exact remainderStack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.2.2.1, frame]; exact divisorStack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.1, frame]; exact scratchStack)
  obtain ⟨outSign, output, outputStored, outputValue, outputRoom⟩ := subSpec.1
  have nonnegative : 0 ≤ signedLimbValue outSign output := by
    rw [outputValue]
    simp only [ProgramAddSub.signedResultValue, signedLimbValue, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte]
    omega
  have sign := stored_nonnegative_sign subtracted _ outSign output outputStored nonnegative
  subst outSign
  have outputNat : limbValue output = limbValue remainder - limbValue divisor := by
    simp only [ProgramAddSub.signedResultValue, signedLimbValue, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte] at outputValue
    omega
  have lengthD := ProgramAddSub.ordered_length remainder divisor remainderStored.2.2.2.1
    divisorStored.2.2.2.2.2.1 ordered
  refine ⟨subtracted, 4 + count, output,
    (run_block .subtract state pc).thenDo subRun, ?_, ?_, ?_, outputNat, ?_, ?_, ?_⟩
  · rw [Nat.max_eq_left lengthD] at subBudget
    omega
  · rw [subSpec.2.1, fields.2.2.2, pc]
    rfl
  · rw [← fields.1]
    exact outputStored
  · apply ProgramAddSub.ordered_length remainder output remainderStored.2.2.2.1
      outputStored.2.2.2.2.2.1
    omega
  · apply (preserved_block .subtract state).trans
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact subSpec.2.2.1
    · exact subSpec.2.2.2.1 ⟨1, by decide⟩
    · exact subSpec.2.2.2.1 ⟨2, by decide⟩
    · exact subSpec.2.2.2.1 ⟨3, by decide⟩
    · exact subSpec.2.2.2.1 ⟨4, by decide⟩
    · exact subSpec.2.2.2.1 ⟨5, by decide⟩
  · intro address outside outsideFrame
    rw [subSpec.2.2.2.2 address ?_ ?_, blockEnd_memory]
    · rw [fields.1]
      exact outside
    · intro i hi
      rw [frame]
      exact outsideFrame (8 * i) (by omega)

theorem run_copyStage (state : State) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 888))
    (stored : Stores state scratchAddress false digits)
    (remainderSafe : SlotSafe remainderAddress) (scratchSafe : SlotSafe scratchAddress)
    (disjoint : SlotsDisjoint scratchAddress remainderAddress) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps = 6 * digits.length + 12 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 892) ∧
      Stores finish remainderAddress false digits ∧ finish.getReg .x21 = 1 ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address remainderAddress →
        finish.getMem address = state.getMem address) := by
  let ready := blockEnd .copy state
  have fields := copy_fields state
  have readyStored : Stores ready (ready.getReg .x11) false digits := by
    rw [fields.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false digits stored
      (blockEnd_memory .copy state)
  have source : SlotSafe (ready.getReg .x11) := by rw [fields.2.1]; exact scratchSafe
  have dest : SlotSafe (ready.getReg .x10) := by rw [fields.1]; exact remainderSafe
  let copied := copyEnd ready digits.length
  have copyRun := run_copy_stored ready false digits (blockEnd_pc .copy state pc)
    readyStored source dest
  have copiedStored := copyEnd_stores ready false digits readyStored source dest
    (by rw [fields.2.1, fields.1]; exact disjoint)
  have copiedPC : copied.pc = BitVec.ofNat 64 (4096 + 4 * 891) := by
    rw [copyEnd_pc, fields.2.2, pc]
    rfl
  refine ⟨blockEnd .one copied, 3 + (8 + 6 * digits.length) + 1,
    ((run_block .copy state pc).thenDo copyRun).thenDo (run_block .one copied copiedPC),
    by omega, blockEnd_pc .one copied copiedPC, ?_, one_bit copied, ?_, ?_⟩
  · rw [← fields.1]
    exact ProgramAddSubFrame.stores_mem_eq copied (blockEnd .one copied) _ false digits
      copiedStored (blockEnd_memory .one copied)
  · apply ((preserved_block .copy state).trans ?_).trans (preserved_block .one copied)
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact copyEnd_registers ready digits.length _ (by decide) (by decide) (by decide) (by decide)
  · intro address outside
    rw [blockEnd_memory]
    have unchanged : copied.getMem address = ready.getMem address := by
      apply copyEnd_memory_frame ready digits.length address
      · rw [fields.1]
        simpa [wordAddress] using outside 0 (by decide)
      · rw [fields.1]
        exact outside 8 (by decide)
      · intro i hi
        rw [fields.1]
        exact outside (16 + 8 * i) (by have bound : digits.length ≤ 256 := stored.2.2.1; omega)
    exact unchanged.trans (blockEnd_memory .copy state address)

end HermiteSVP.RiscvCandidate.ProgramDivBody
