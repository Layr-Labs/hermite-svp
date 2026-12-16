import Submission.CellRiscv64Core
import Submission.CellAbi64Return
import OutputCapacity
import DeterministicCertificate

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellRiscv64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellAbi64 CellIo64.Loops

/-- All initialization, actual native-bounded passes/swaps, output, and HALT. -/
def cycleBound : Nat := 4436115640419932132163345252
theorem cycleBound_allowed : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES := by decide
theorem final_room : coreBudget+300000 ≤ cycleBound := by decide

theorem run (budget : Nat) (room : coreBudget+300000 ≤ budget) {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision : p ≤ 1024) (input : RiscvDimensionInput p basis) :
    let result := execute CellImage64.image budget
      (riscvDimensionInitial p CellImage64.image basis spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1)
      (some (dimensionRegions p n CellImage64.image spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1))
    result.exit=.success ∧ HermiteShortVector 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 basis (riscvDimensionOutput p n 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 result.state) ∧
      result.cycles ≤ budget := by
  have small : n ≤ 1024 := by omega
  obtain ⟨t,steps,cycles,core⟩ := core_at p basis positive dimension precision input
  have data := output_data p n precision small t core.global core.dimension core.destination core.size
  obtain ⟨last,tailSteps,tailCycles,final,written,hs,hc⟩ :=
    CellOuter64.output_success_at data (reduced p basis) core.realizes core.pc
  have width : limbs p ≤ 9 := data.width
  have stepLimit := Nat.mul_le_mul small (Nat.add_le_add_left (Nat.mul_le_mul_left 16 width) 41)
  have cycleLimit := Nat.mul_le_mul small (Nat.add_le_add_left (Nat.mul_le_mul_left 16 width) 46)
  have sb := core.steps_bound
  have cb := core.cycles_bound
  let extra := budget-(steps+tailSteps)
  have fuel : budget=steps+(tailSteps+extra) := by omega
  have execution : execute CellImage64.image budget (initial p basis) (some (regions p n))=
      {exit:=.success,state:=last,cycles:=cycles+tailCycles} := by
    rw [fuel,core.execution,final extra]
    rfl
  have equal : riscvDimensionOutput p n 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 last=
      (fun i => reduced p basis (CellStaging64.basis 0 i.val)) := by
    funext i
    have quality := core.quality positive dimension precision input
    have roundtrip := hermite_output_roundTrip positive dimension (by omega : p ≤ 1024)
      (by decide : 0 < 1) input quality.2.2 i
    refine Eq.trans ?_ roundtrip
    apply CellIo64.decode_congr
    intro j hj
    exact written i ⟨j,hj⟩
  let result := execute CellImage64.image budget (initial p basis) (some (regions p n))
  change result.exit=.success ∧ HermiteShortVector 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 basis
    (riscvDimensionOutput p n 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 result.state) ∧ result.cycles ≤ budget
  unfold result
  rw [execution]
  refine ⟨rfl,?_,show cycles+tailCycles ≤ budget by omega⟩
  rw [equal]
  exact core.quality positive dimension precision input

/-- Deterministic integer LLL on every admitted encoding and dimension up to the cutoff. -/
theorem certificate : RiscvPrefixCertificate 1024 CellImage64.image cycleBound spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 := by
  refine ⟨by unfold SupportedDimension;decide,by rw [CellImage64.code_length];decide,cycleBound_allowed,by decide,?_⟩
  intro p n positive dimension precision
  refine ⟨layout p n precision (by omega),?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  exact run cycleBound final_room p basis positive dimension precision input

end HermiteSVP.Lll.CellRiscv64
