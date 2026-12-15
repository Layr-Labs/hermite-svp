import Submission.Binding
import Submission.Machine
import Submission.Iterations

set_option maxRecDepth 100000

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter

theorem run_two (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image 557 (riscvDimensionInitial 2 image basis 3872 87967528 81863009)
      (some (dimensionRegions 2 2 image 3872 87967528 81863009))
    result.exit = .success ∧ HermiteShortVector 87967528 81863009 basis
      (riscvDimensionOutput 2 2 87967528 81863009 result.state) ∧ result.cycles ≤ 557 := by
  let pair := Gauss.ofBasis basis
  let fuel := Gauss.measure pair
  have nonzero : Gauss.det pair ≠ 0 := by simpa only [pair, Gauss.ofBasis_det] using input.1
  have colNorms := Gauss.ofBasis_col_norms (by decide) (by decide) basis input
  have bounded : Gauss.Bounded pair := Gauss.ofBasis_bounded (by decide) (by decide) basis input
  obtain ⟨loaded, headRun, initPC, ux, uy, vx, vy, _, outputBase⟩ := entry_two basis
  let prepped := initNormUExec loaded
  have prepRun := initNormURuns loaded twoRegions initPC
  have loopPC : prepped.pc = 0x1020 := initNormUPC loaded initPC
  have prepPres := initNormUPreserved loaded
  have inputRegs : Registers pair prepped := initNormURegs loaded pair ux uy vx vy
  obtain ⟨out, steps, cycles, body, stepsLe, cycleBound, exitPC, outputRegs, preserved⟩ :=
    loop fuel pair prepped twoRegions loopPC inputRegs nonzero bounded le_rfl
  have roundsBound := Gauss.Iterations.rounds_bounded_sharp fuel pair nonzero colNorms.1 colNorms.2
  obtain ⟨finish, tailRun, haltPC, halt, status, low, high⟩ :=
    exit_two out exitPC ((preserved.output.trans prepPres.output).trans outputBase)
  have fullRun := ((headRun.thenDo prepRun).thenDo body).thenDo tailRun
  have enough : ((5 + 3) + steps + 4) + 1 ≤ 557 := by omega
  have complete := fullRun.halt_success
    (fetch_of_code image finish 40 (.base .ECALL) (by decide) haltPC rfl) halt status
    (557 - ((5 + 3) + steps + 4 + 1))
  rw [show (((5 + 3) + steps) + 4) + (557 - ((5 + 3) + steps + 4 + 1) + 1) = 557 by omega]
    at complete
  have spec := Gauss.runFuel_spec fuel pair nonzero le_rfl
  have resultBounded : Gauss.Bounded (Gauss.runFuel fuel pair) := spec.bounded.trans_lt bounded
  have coordinates := Gauss.coordinate_bounds (Gauss.runFuel fuel pair) resultBounded
  have decoded : riscvDimensionOutput 2 2 87967528 81863009 finish =
      Gauss.toVector (Gauss.runFuel fuel pair).u := by
    funext i
    fin_cases i
    · change (finish.getMem (0x200028 : Word)).toInt = (Gauss.runFuel fuel pair).u.x
      rw [low, outputRegs.ux]
      exact Gauss.signed_word_exact _ (abs_lt.mp coordinates.1).1 (abs_lt.mp coordinates.1).2
    · change (finish.getMem (0x200030 : Word)).toInt = (Gauss.runFuel fuel pair).u.y
      rw [high, outputRegs.uy]
      exact Gauss.signed_word_exact _ (abs_lt.mp coordinates.2.1).1 (abs_lt.mp coordinates.2.1).2
  dsimp only
  change (execute image 557 (twoInitial basis) (some twoRegions)).exit = .success ∧
    HermiteShortVector 87967528 81863009 basis
      (riscvDimensionOutput 2 2 87967528 81863009 (execute image 557 (twoInitial basis) (some twoRegions)).state) ∧
    (execute image 557 (twoInitial basis) (some twoRegions)).cycles ≤ 557
  rw [complete]
  refine ⟨rfl, ?_, ?_⟩
  · change HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput 2 2 87967528 81863009 finish)
    rw [decoded]
    exact Gauss.reduced_short basis input.1 (Gauss.runFuel fuel pair) spec
  · change (((5 + 5) + cycles) + 4) + 1 ≤ 557
    omega

end HermiteSVP.GaussMachine
