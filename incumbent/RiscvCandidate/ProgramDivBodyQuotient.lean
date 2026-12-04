import RiscvCandidate.ProgramDivBodyCommon
import RiscvCandidate.ProgramLeafShift

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem run_quotientStage (state : State) (quotient : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 892))
    (stored : Stores state (state.getReg .x16) false quotient)
    (room : quotient.length < 256)
    (bit : (state.getReg .x21).toNat < 2)
    (slot : SlotSafe (state.getReg .x16)) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps + 3*quotient.length ≤ 9 * quotient.length + 13 + 3*output.length ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 868) ∧
      Stores finish (state.getReg .x16) false output ∧
      limbValue output = 2 * limbValue quotient + (state.getReg .x21).toNat ∧
      output.length ≤ quotient.length + 1 ∧ Preserved state finish ∧
      (∀ address, OutsideSlot address (state.getReg .x16) → OutsideStack state address →
        finish.getMem address = state.getMem address) := by
  let ready := blockEnd .quotient state
  have fields := quotient_fields state
  have readyStored : Stores ready (ready.getReg .x10) false quotient := by
    rw [fields.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false quotient stored
      (blockEnd_memory .quotient state)
  have readyBit : (ready.getReg .x11).toNat < 2 := by rw [fields.2.1]; exact bit
  obtain ⟨shifted,shiftSteps,shiftRun,budget,result⟩ := LeafShift.run_shift ready quotient (blockEnd_pc .quotient state pc)
    readyStored readyBit room (by rw [fields.1]; exact slot)
  have shiftPC : shifted.pc = BitVec.ofNat 64 (4096 + 4 * 895) := by
    rw [result.pc,fields.2.2,pc]
    rfl
  have shiftPreserved : Preserved ready shifted := by
    intro reg member
    apply result.stable
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    tauto
  refine ⟨blockEnd .back shifted, 3 + shiftSteps + 1,
    shiftedDigits quotient (ready.getReg .x11).toNat,
    ((run_block .quotient state pc).thenDo shiftRun).thenDo (run_block .back shifted shiftPC),
    ?_, blockEnd_pc .back shifted shiftPC, ?_, ?_, ?_,
    ((preserved_block .quotient state).trans shiftPreserved).trans (preserved_block .back shifted),
    ?_⟩
  · omega
  · rw [← fields.1]
    exact ProgramAddSubFrame.stores_mem_eq shifted (blockEnd .back shifted) _ false _
      result.stored (blockEnd_memory .back shifted)
  · rw [shiftedDigits_value quotient _ stored.2.2.2.1 readyBit,fields.2.1]
  · rw [shiftedDigits_length quotient _ stored.2.2.2.1 readyBit]
    split <;> omega
  · intro address outside _
    rw [blockEnd_memory,result.memory address (by rwa [fields.1]),blockEnd_memory]

end HermiteSVP.RiscvCandidate.ProgramDivBody
