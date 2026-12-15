import Submission.Binding
import Submission.Machine
import Submission.Iterations

set_option maxRecDepth 100000

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter

theorem run_two (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image (1683) (riscvDimensionInitial 2 image basis 3968 537284965911771 500000000000000)
      (some (dimensionRegions 2 2 image 3968 537284965911771 500000000000000))
    result.exit = .success ∧ HermiteShortVector 537284965911771 500000000000000 basis
      (riscvDimensionOutput 2 2 537284965911771 500000000000000 result.state) ∧ result.cycles ≤ 1683 := by
  let pair := Gauss.ofBasis basis
  let fuel := Gauss.measure pair
  have nonzero : Gauss.det pair ≠ 0 := by simpa only [pair, Gauss.ofBasis_det] using input.1
  have bounded : Gauss.Bounded pair := Gauss.ofBasis_bounded (by decide) (by decide) basis input
  obtain ⟨loaded, headRun, loopPC, ux, uy, vx, vy, _, outputBase⟩ := entry_two basis
  have inputRegs : Registers pair loaded := ⟨ux, uy, vx, vy⟩
  obtain ⟨out, steps, cycles, body, stepsLe, cycleBound, exitPC, outputRegs, preserved⟩ :=
    loop fuel pair loaded twoRegions loopPC inputRegs nonzero bounded le_rfl
  have roundsBound := Gauss.Iterations.rounds_bounded_sharp fuel pair nonzero bounded
  obtain ⟨finish, tailRun, haltPC, halt, status, low, high⟩ :=
    exit_two out exitPC (preserved.output.trans outputBase)
  have fullRun := headRun.thenDo body |>.thenDo tailRun
  have enough : 6 + steps + 4 + 1 ≤ 1683 := by omega
  have complete := fullRun.halt_success
    (fetch_of_code image finish 43 (.base .ECALL) (by decide) haltPC rfl) halt status
    (1683 - (6 + steps + 4 + 1))
  rw [show (6 + steps + 4) + (1683 - (6 + steps + 4 + 1) + 1) = 1683 by omega]
    at complete
  have spec := Gauss.runFuel_spec fuel pair nonzero le_rfl
  have resultBounded : Gauss.Bounded (Gauss.runFuel fuel pair) := spec.bounded.trans_lt bounded
  have coordinates := Gauss.coordinate_bounds (Gauss.runFuel fuel pair) resultBounded
  have decoded : riscvDimensionOutput 2 2 537284965911771 500000000000000 finish =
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
  change (execute image (1683) (twoInitial basis) (some twoRegions)).exit = .success ∧
    HermiteShortVector 537284965911771 500000000000000 basis
      (riscvDimensionOutput 2 2 537284965911771 500000000000000 (execute image (1683) (twoInitial basis) (some twoRegions)).state) ∧
    (execute image (1683) (twoInitial basis) (some twoRegions)).cycles ≤ 1683
  rw [complete]
  refine ⟨rfl, ?_, ?_⟩
  · change HermiteShortVector 537284965911771 500000000000000 basis (riscvDimensionOutput 2 2 537284965911771 500000000000000 finish)
    rw [decoded]
    exact Gauss.reduced_short basis input.1 (Gauss.runFuel fuel pair) spec
  · change (6 + cycles + 4) + 1 ≤ 1683
    omega

end HermiteSVP.GaussMachine
