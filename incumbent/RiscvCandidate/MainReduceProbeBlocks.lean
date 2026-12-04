import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.MainLovaszCompare
import RiscvCandidate.ProgramFast

/-! Actual control and call setup of the size-reduction test. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def probeHeader (state : State) : State := execInstrBr state (.ADDI .x24 .x20 1)
theorem run_probeHeader (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*176)) :
    Runs Program.image state (probeHeader state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 176 (.base (.ADDI .x24 .x20 1))
    (by decide) pc (by rfl)) (by rfl)
theorem probeHeader_fields (state : State) (j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*176))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j) :
    (probeHeader state).pc = BitVec.ofNat 64 (4096+4*177) ∧
    (probeHeader state).getReg .x24 = BitVec.ofNat 64 (j+1) ∧
    (∀ reg, reg ≠ .x24 → (probeHeader state).getReg reg = state.getReg reg) ∧
    (∀ address, (probeHeader state).getMem address = state.getMem address) := by
  simp only [probeHeader, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, rj, signExtend12]
  refine ⟨by decide, ?_, ?_, by intro address; trivial⟩
  · change BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j+1)
    rw [BitVec.ofNat_add]
  · intro reg different
    cases reg <;> simp_all [reg_zero]

attribute [irreducible] probeHeader
end HermiteSVP.RiscvCandidate.MainExecution
