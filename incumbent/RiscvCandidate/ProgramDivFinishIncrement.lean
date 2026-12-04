import RiscvCandidate.ProgramAddSubCallable
import RiscvCandidate.ProgramDivFinishBlocks

namespace HermiteSVP.RiscvCandidate.ProgramDivFinish

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv ProgramDivBody

/-- Rounding a negative nonintegral quotient down executes the actual ADD
entry point into scratch and the actual COPY entry point back to Q. -/
theorem run_incrementCall (state : State) (quotient : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 900))
    (quotientStored : Stores state (state.getReg .x16) false quotient)
    (oneStored : Stores state oneAddress false [1])
    (room : quotient.length < 256)
    (quotientSafe : SlotSafe (state.getReg .x16))
    (scratchSafe : SlotSafe scratchAddress) (oneSafe : SlotSafe oneAddress)
    (quotientScratch : SlotsDisjoint (state.getReg .x16) scratchAddress)
    (oneScratch : SlotsDisjoint oneAddress scratchAddress)
    (stack : RegionSafe (ProgramFrame144.frameBase state) 144)
    (quotientStack : RegionsDisjoint (state.getReg .x16) 4096
      (ProgramFrame144.frameBase state) 144)
    (scratchStack : RegionsDisjoint scratchAddress 4096 (ProgramFrame144.frameBase state) 144)
    (oneStack : RegionsDisjoint oneAddress 4096 (ProgramFrame144.frameBase state) 144) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧ steps ≤ 43 * max quotient.length 1 + 117 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 907) ∧
      Stores finish (state.getReg .x16) false output ∧
      limbValue output = limbValue quotient + 1 ∧ Preserved state finish ∧
      (∀ address, OutsideSlot address (state.getReg .x16) → OutsideSlot address scratchAddress →
        OutsideStack state address → finish.getMem address = state.getMem address) := by
  let ready := finishBlockEnd .increment state
  have fields := increment_fields state
  have frame : ProgramFrame144.frameBase ready = ProgramFrame144.frameBase state :=
    (finishBlock_preserved .increment state).frame
  have storedQ : Stores ready (ready.getReg .x11) false quotient := by
    rw [fields.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ _ _ quotientStored
      (finishBlock_memory .increment state)
  have storedOne : Stores ready (ready.getReg .x12) false [1] := by
    rw [fields.2.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ _ _ oneStored
      (finishBlock_memory .increment state)
  obtain ⟨added, addSteps, addRun, addBudget, addResult⟩ :=
    ProgramAddSub.run_callable ready false false false quotient [1]
      (finishBlock_pc .increment state pc) storedQ storedOne
      (by rw [fields.2.1]; exact quotientSafe)
      (by rw [fields.2.2.1]; exact oneSafe)
      (by rw [fields.1]; exact scratchSafe)
      (by rw [fields.2.1, fields.1]; exact quotientScratch)
      (by rw [fields.2.2.1, fields.1]; exact oneScratch)
      room (by decide) (by rw [frame]; exact stack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.2.1, frame]; exact quotientStack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.2.2.1, frame]; exact oneStack)
      (by change RegionsDisjoint _ 4096 _ 144; rw [fields.1, frame]; exact scratchStack)
  obtain ⟨outSign, output, outputStored, outputValue, outputLength⟩ := addResult.1
  have sign : outSign = false := stored_nonnegative_sign added _ outSign output outputStored (by
    rw [outputValue]
    simp [ProgramAddSub.signedResultValue, signedLimbValue, limbValue]
    positivity)
  subst outSign
  have magnitude : limbValue output = limbValue quotient + 1 := by
    simp only [ProgramAddSub.signedResultValue, signedLimbValue, Bool.false_eq_true,
      if_false, limbValue, Nat.mul_zero, Nat.add_zero, List.length_singleton] at outputValue
    exact_mod_cast outputValue
  have addedPC : added.pc = BitVec.ofNat 64 (4096 + 4 * 904) := by
    rw [addResult.2.1, fields.2.2.2, pc]
    rfl
  have addedPreserved : Preserved state added := by
    apply (finishBlock_preserved .increment state).trans
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact addResult.2.2.1
    · exact addResult.2.2.2.1 ⟨1, by decide⟩
    · exact addResult.2.2.2.1 ⟨2, by decide⟩
    · exact addResult.2.2.2.1 ⟨3, by decide⟩
    · exact addResult.2.2.2.1 ⟨4, by decide⟩
    · exact addResult.2.2.2.1 ⟨5, by decide⟩
  let copyReady := finishBlockEnd .copy added
  have copyFields := finishCopy_fields added
  have sourceStored : Stores copyReady (copyReady.getReg .x11) false output := by
    rw [copyFields.2.1]
    have stored : Stores added scratchAddress false output := by rwa [fields.1] at outputStored
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ stored (finishBlock_memory .copy added)
  have source : SlotSafe (copyReady.getReg .x11) := by rw [copyFields.2.1]; exact scratchSafe
  have dest : SlotSafe (copyReady.getReg .x10) := by
    rw [copyFields.1, addedPreserved.q]
    exact quotientSafe
  have copied := copyEnd_stores copyReady false output sourceStored source dest (by
    rw [copyFields.2.1, copyFields.1, addedPreserved.q]
    exact quotientScratch.symm)
  have copiedRun := run_copy_stored copyReady false output (finishBlock_pc .copy added addedPC)
    sourceStored source dest
  refine ⟨copyEnd copyReady output.length, 4 + addSteps + 3 + (8 + 6 * output.length), output,
    (((run_finishBlock .increment state pc).thenDo addRun).thenDo
      (run_finishBlock .copy added addedPC)).thenDo copiedRun, ?_, ?_, ?_, magnitude, ?_, ?_⟩
  · change output.length ≤ max quotient.length 1 + 1 at outputLength
    change addSteps ≤ ProgramAddSub.callCycles (max quotient.length 1) at addBudget
    unfold ProgramAddSub.callCycles at addBudget
    omega
  · rw [copyEnd_pc, copyFields.2.2, addedPC]
    rfl
  · rwa [copyFields.1, addedPreserved.q] at copied
  · apply (addedPreserved.trans (finishBlock_preserved .copy added)).trans
    intro reg member
    apply copyEnd_registers <;> intro equal <;> subst reg <;> simp at member
  · intro address outsideQ outsideScratch outsideFrame
    have copiedMemory : (copyEnd copyReady output.length).getMem address = copyReady.getMem address := by
      apply copyEnd_memory_frame
      · rw [copyFields.1, addedPreserved.q]
        simpa [wordAddress] using outsideQ 0 (by decide)
      · rw [copyFields.1, addedPreserved.q]
        exact outsideQ 8 (by decide)
      · intro i hi
        rw [copyFields.1, addedPreserved.q]
        exact outsideQ (16 + 8 * i) (by have b : output.length ≤ 256 := outputStored.2.2.1; omega)
    have addedMemory : added.getMem address = ready.getMem address := by
      apply addResult.2.2.2.2 address
      · rw [fields.1]
        exact outsideScratch
      · intro i hi
        rw [frame]
        exact outsideFrame (8 * i) (by omega)
    rw [copiedMemory, finishBlock_memory, addedMemory, finishBlock_memory]

end HermiteSVP.RiscvCandidate.ProgramDivFinish
