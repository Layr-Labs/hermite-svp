import Submission.CellRiscv64Core
import Submission.CellOuter64Output
import DeterministicCertificate

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellRiscv64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellAbi64 CellIo64.Loops

/-- All initialization, actual native-bounded passes/swaps, output, and HALT. -/
def cycleBound : Nat := 14098232919935093276
theorem cycleBound_allowed : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES := by decide
theorem final_room : coreBudget+10000 ≤ cycleBound := by decide

theorem run (budget : Nat) (room : coreBudget+10000 ≤ budget) {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision : p ≤ 128) (input : RiscvDimensionInput p basis) :
    let result := execute CellImage64.image budget
      (riscvDimensionInitial p CellImage64.image basis spaceBound 4294967296 1)
      (some (dimensionRegions p n CellImage64.image spaceBound 4294967296 1))
    result.exit=.success ∧ HermiteShortVector 4294967296 1 basis (riscvDimensionOutput p n 4294967296 1 result.state) ∧
      result.cycles ≤ budget := by
  have small : n ≤ 128 := by omega
  obtain ⟨t,steps,cycles,core⟩ := core_at p basis positive dimension precision input
  have data := output_data p n precision small t core.global core.dimension core.destination core.size
  have wide : limbs p=1 ∨ limbs p=2 := by have h := widths p precision;omega
  have bounded (i : Fin n) : |reduced p basis (CellStaging64.basis 0 i.val)| < (2:Int)^63 :=
    lt_of_lt_of_le (core.row_bound dimension precision input ⟨0,positive⟩ i) (by decide)
  obtain ⟨last,tailSteps,tailCycles,final,hs,hc,decoded⟩ :=
    CellOuter64.output_wide_at data (reduced p basis) core.realizes core.pc positive
      (limbs p) wide rfl (fun j hj => output_port p n j precision small hj) bounded
  have sb := core.steps_bound
  have cb := core.cycles_bound
  let extra := budget-(steps+tailSteps)
  have fuel : budget=steps+(tailSteps+extra) := by omega
  have execution : execute CellImage64.image budget (initial p basis) (some (regions p n))=
      {exit:=.success,state:=last,cycles:=cycles+tailCycles} := by
    rw [fuel,core.execution,final extra]
    rfl
  have equal : riscvDimensionOutput p n 4294967296 1 last=
      (fun i => reduced p basis (CellStaging64.basis 0 i.val)) := by
    funext i
    exact decoded i
  let result := execute CellImage64.image budget (initial p basis) (some (regions p n))
  change result.exit=.success ∧ HermiteShortVector 4294967296 1 basis
    (riscvDimensionOutput p n 4294967296 1 result.state) ∧ result.cycles ≤ budget
  unfold result
  rw [execution]
  refine ⟨rfl,?_,show cycles+tailCycles ≤ budget by omega⟩
  rw [equal]
  exact core.quality positive dimension precision input

/-- Deterministic integer LLL on every admitted encoding and dimension up to the cutoff. -/
theorem certificate : RiscvPrefixCertificate 128 CellImage64.image cycleBound spaceBound 4294967296 1 := by
  refine ⟨by unfold SupportedDimension;decide,by rw [CellImage64.code_length];decide,cycleBound_allowed,by decide,?_⟩
  intro p n positive dimension precision
  refine ⟨layout p n precision (by omega),?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  exact run cycleBound final_room p basis positive dimension precision input

end HermiteSVP.Lll.CellRiscv64
