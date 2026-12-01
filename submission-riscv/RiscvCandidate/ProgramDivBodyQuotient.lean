import RiscvCandidate.ProgramDivBodyCommon

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem run_quotientStage (state : State) (quotient : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 892))
    (stored : Stores state (state.getReg .x16) false quotient)
    (room : quotient.length < 256)
    (bit : (state.getReg .x21).toNat < 2)
    (slot : SlotSafe (state.getReg .x16))
    (stack : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint (state.getReg .x16) 4096
      (ProgramFrame144.frameBase state) 144) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps ≤ 12 * quotient.length + 31 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 868) ∧
      Stores finish (state.getReg .x16) false output ∧
      limbValue output = 2 * limbValue quotient + (state.getReg .x21).toNat ∧
      output.length ≤ quotient.length + 1 ∧ Preserved state finish ∧
      (∀ address, OutsideSlot address (state.getReg .x16) → OutsideStack state address →
        finish.getMem address = state.getMem address) := by
  let ready := blockEnd .quotient state
  have fields := quotient_fields state
  have frame : ProgramShift.frameBase ready = ProgramShift.frameBase state := by
    exact congrArg (fun value => value + signExtend12 (-48)) (preserved_block .quotient state).sp
  have readyStored : Stores ready (ready.getReg .x10) false quotient := by
    rw [fields.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false quotient stored
      (blockEnd_memory .quotient state)
  have readySlot : SlotSafe (ready.getReg .x10) := by rw [fields.1]; exact slot
  have readyStack : RegionSafe (ProgramShift.frameBase ready) 48 := by
    rw [frame]
    exact smallFrame_safe state stack
  have readyDisjoint : RegionsDisjoint (ready.getReg .x10) Program.integerBytes
      (ProgramShift.frameBase ready) 48 := by
    rw [fields.1, frame]
    exact smallFrame_disjoint state _ stack disjoint
  have readyBit : (ready.getReg .x11).toNat < 2 := by rw [fields.2.1]; exact bit
  let shifted := ProgramShift.shiftEnd ready quotient.length
  have shiftRun := ProgramShift.run_shift_stored ready quotient
    (blockEnd_pc .quotient state pc) readyStored room readySlot readyStack readyDisjoint
  have shiftStored := ProgramShift.shiftEnd_stores ready quotient readyStored readyBit room
    readySlot readyStack readyDisjoint
  have shiftPC : shifted.pc = BitVec.ofNat 64 (4096 + 4 * 895) := by
    rw [ProgramShift.shiftEnd_pc ready quotient.length room readySlot readyStack readyDisjoint,
      fields.2.2, pc]
    rfl
  have shiftPreserved : Preserved ready shifted := by
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ProgramShift.shiftEnd_registers ready quotient.length room readySlot readyStack
        readyDisjoint _ (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨blockEnd .back shifted, 3 + ProgramShift.shiftCycles ready quotient.length + 1,
    shiftedDigits quotient (ready.getReg .x11).toNat,
    ((run_block .quotient state pc).thenDo shiftRun).thenDo (run_block .back shifted shiftPC),
    ?_, blockEnd_pc .back shifted shiftPC, ?_, ?_, ?_,
    ((preserved_block .quotient state).trans shiftPreserved).trans (preserved_block .back shifted),
    ?_⟩
  · have budget := ProgramShift.shiftCycles_bound ready quotient.length
    omega
  · rw [← fields.1]
    exact ProgramAddSubFrame.stores_mem_eq shifted (blockEnd .back shifted) _ false _
      shiftStored (blockEnd_memory .back shifted)
  · rw [shiftedDigits_value quotient _ stored.2.2.2.1 readyBit, fields.2.1]
  · rw [shiftedDigits_length quotient _ stored.2.2.2.1 readyBit]
    split <;> omega
  · intro address outside outsideFrame
    rw [blockEnd_memory]
    have shiftMemory : shifted.getMem address = ready.getMem address := by
      apply ProgramShift.shiftEnd_memory_frame ready quotient.length address
      · rw [fields.1]
        exact outside 8 (by decide)
      · intro i hi
        rw [fields.1]
        exact outside (16 + 8 * i) (by omega)
      · intro i
        rw [frame]
        exact outside_smallFrame state address outsideFrame (8 * i.val) (by omega)
    exact shiftMemory.trans (blockEnd_memory .quotient state address)

end HermiteSVP.RiscvCandidate.ProgramDivBody
