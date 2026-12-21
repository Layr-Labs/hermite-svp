import Submission.CellOuter64Output
import Submission.CellRiscv64Core
import DeterministicCertificate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellRiscv64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellAbi64 CellIo64.Loops

/-- All initialization, actual native-bounded passes/swaps, output, and HALT. -/
def cycleBound : Nat := 2513691777289
theorem cycleBound_allowed : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES := by decide
theorem final_room : coreBudget+10000 ≤ cycleBound := by decide

theorem run (budget : Nat) (room : coreBudget+10000 ≤ budget) {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision : p ≤ 16) (input : RiscvDimensionInput p basis) :
    let result := execute CellImage64.image budget
      (riscvDimensionInitial p CellImage64.image basis spaceBound 3278560231 1059990848)
      (some (dimensionRegions p n CellImage64.image spaceBound 3278560231 1059990848))
    result.exit=.success ∧ HermiteShortVector 3278560231 1059990848 basis (riscvDimensionOutput p n 3278560231 1059990848 result.state) ∧
      result.cycles ≤ budget := by
  have prec64 : p ≤ 16 := by omega
  have small : n ≤ 16 := by omega
  obtain ⟨t,steps,cycles,core⟩ := core_at p basis positive dimension precision input
  have data := output_data n small t core.global core.dimension core.destination core.size
  have bounds := output_total_bounds n outputBack outputCallOffset t
  have stepBound : steps+outputSteps n outputBack outputCallOffset t+3 ≤ budget := by
    have before := core.steps_bound
    omega
  have budgeted : cycles+outputCyclesTotal n outputBack outputCallOffset t+3 ≤ budget := by
    have before := core.cycles_bound
    omega
  let extra := budget-(steps+outputSteps n outputBack outputCallOffset t+3)
  have fuel : budget=steps+(outputSteps n outputBack outputCallOffset t+(extra+3)) := by omega
  have execution : execute CellImage64.image budget (initial p basis) (some (regions n))=
      {exit:=.success,state:=CellOuter64.outputState n t,
        cycles:=cycles+outputCyclesTotal n outputBack outputCallOffset t+3} := by
    rw [fuel,core.execution,CellOuter64.output_success_at data (reduced p basis) core.realizes core.pc extra]
    simp only [Execution.charge,Nat.add_assoc]
  have decoded : riscvDimensionOutput p n 3278560231 1059990848 (CellOuter64.outputState n t)=
      (fun i => reduced p basis (CellStaging64.basis 0 i.val)) := by
    funext i
    rw [output_decode p n prec64]
    exact CellOuter64.output_integer data (reduced p basis) core.realizes core.pc i
      (core.row_bound dimension precision input ⟨0,positive⟩ i)
  dsimp only
  rw [regions_eq p n prec64]
  change (execute CellImage64.image budget (initial p basis) (some (regions n))).exit=.success ∧ _
  rw [execution]
  refine ⟨rfl,?_,budgeted⟩
  rw [decoded]
  exact core.quality positive dimension precision input

/-- The frozen 3493-word dynamic LLL image solves every admitted input through64. -/
theorem certificate : RiscvPrefixCertificate 16 CellImage64.image cycleBound spaceBound 3278560231 1059990848 := by
  refine ⟨by unfold SupportedDimension;decide,by rw [CellImage64.code_length];decide,cycleBound_allowed,by decide,?_⟩
  intro p n positive dimension precision
  refine ⟨layout p n (by omega) (by omega),?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  exact run cycleBound final_room p basis positive dimension precision input

end HermiteSVP.Lll.CellRiscv64
