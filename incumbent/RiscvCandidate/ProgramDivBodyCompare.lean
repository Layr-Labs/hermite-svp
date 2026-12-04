import RiscvCandidate.ProgramDivBodyCommon

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem run_compareStage (state : State) (remainder divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 879))
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (remainderSafe : SlotSafe remainderAddress)
    (divisorSafe : SlotSafe (state.getReg .x18)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ (if remainder.length = divisor.length then 10 * remainder.length + 12 else 12) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 *
        (if limbValue remainder < limbValue divisor then 892 else 884)) ∧
      finish.getReg .x21 = 0 ∧ Preserved state finish ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      finish.getReg .x10 = ProgramCompare.compareWord (limbValue remainder) (limbValue divisor) ∧
      (remainder.length = divisor.length →
        ∃ cut, ProgramCompare.CutResult finish remainder divisor (steps-9) cut) := by
  let ready := blockEnd .compare state
  have fields := compare_fields state
  have storedR : Stores ready (ready.getReg .x11) false remainder := by
    rw [fields.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false remainder remainderStored
      (blockEnd_memory .compare state)
  have storedD : Stores ready (ready.getReg .x12) false divisor := by
    rw [fields.2.1]
    exact ProgramAddSubFrame.stores_mem_eq state ready _ false divisor divisorStored
      (blockEnd_memory .compare state)
  obtain ⟨compared, count, compareRun, compareCost, comparedSpec, comparedCut⟩ :=
    ProgramCompare.run_compare_with_cut ready false false remainder divisor
      (blockEnd_pc .compare state pc) storedR storedD
      (by rw [fields.1]; exact remainderSafe)
      (by rw [fields.2.1]; exact divisorSafe)
  have comparedPC : compared.pc = BitVec.ofNat 64 (4096 + 4 * 882) := by
    rw [comparedSpec.2.2.2, fields.2.2, pc]
    rfl
  refine ⟨branchEnd compared, 3 + count + 2,
    ((run_block .compare state pc).thenDo compareRun).thenDo (run_branch compared comparedPC),
    by split at compareCost <;> split <;> omega, branchEnd_pc compared _ _ comparedPC comparedSpec.1,
    branchEnd_bit compared, ?_, ?_, ?_, ?_⟩
  · apply (preserved_block .compare state).trans
    apply Preserved.trans (second := compared)
    · intro reg member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact comparedSpec.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved_branch compared
  · intro address
    rw [branchEnd_memory, comparedSpec.2.1, blockEnd_memory]

  · rw [branchEnd_registers compared .x10 (by decide),comparedSpec.1]
  · intro same
    obtain ⟨cut,detail⟩ := comparedCut same
    refine ⟨cut,detail.within,detail.higher,?_,detail.equalCut,?_⟩
    · rw [branchEnd_registers compared .x5 (by decide)]
      exact detail.index
    · have price := detail.budget
      omega

end HermiteSVP.RiscvCandidate.ProgramDivBody
