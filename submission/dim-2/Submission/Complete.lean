import Submission.Binding
import Submission.Machine
import Submission.Iterations

set_option maxRecDepth 100000

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter

theorem run_two (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image 422 (riscvDimensionInitial 2 image basis 3872 151232273264067 140737488355328)
      (some (dimensionRegions 2 2 image 3872 151232273264067 140737488355328))
    result.exit = .success ∧ HermiteShortVector 151232273264067 140737488355328 basis
      (riscvDimensionOutput 2 2 151232273264067 140737488355328 result.state) ∧ result.cycles ≤ 422 := by
  let orig := Gauss.ofBasis basis
  let pair := Gauss.swap orig
  let fuel := Gauss.measure pair
  have origNz : Gauss.det orig ≠ 0 := by simpa only [orig, Gauss.ofBasis_det] using input.1
  have nonzero : Gauss.det pair ≠ 0 := by rw [Gauss.det_swap]; omega
  have colNorms := Gauss.ofBasis_col_norms (by decide) (by decide) basis input
  have colNormsLt := Gauss.ofBasis_col_norms_lt (by decide) (by decide) basis input
  have origBounded : Gauss.Bounded orig := Gauss.ofBasis_bounded (by decide) (by decide) basis input
  have bounded : Gauss.Bounded pair := Gauss.swap_bounded orig origBounded
  obtain ⟨loaded, headRun, initPC, ux, uy, vx, vy, _, outputBase⟩ := entry_two basis
  obtain ⟨prepped, prepRun, loopPC, inputRegs, prepPres⟩ :=
    initSwapBlock loaded twoRegions orig initPC origBounded ux uy vx vy
  obtain ⟨out, steps, cycles, body, stepsLe, cycleBound, exitPC, outputRegs, preserved⟩ :=
    loop fuel pair prepped twoRegions loopPC inputRegs nonzero bounded le_rfl
  have itersBound := Gauss.Iterations.iters_bounded_sharp fuel pair nonzero colNormsLt.2
  have spec := Gauss.runFuel_spec fuel pair nonzero le_rfl
  have resultBounded : Gauss.Bounded (Gauss.runFuel fuel pair) := spec.bounded.trans_lt bounded
  have coordinates := Gauss.coordinate_bounds (Gauss.runFuel fuel pair) resultBounded
  let unpacked := unpackExec out
  have unpackRun := unpackRuns out twoRegions exitPC
  have unpackPC_eq : unpacked.pc = 0x1090 := unpackPC out exitPC
  have unpackPres := unpackPreserved out
  have unpackedRegs := unpackRegs out (Gauss.runFuel fuel pair).u outputRegs.pu
    coordinates.1 coordinates.2.1
  obtain ⟨finish, tailRun, haltPC, halt, status, low, high⟩ :=
    exit_two unpacked unpackPC_eq
      (((unpackPres.output.trans preserved.output).trans prepPres.output).trans outputBase)
  have fullRun := (((headRun.thenDo prepRun).thenDo body).thenDo unpackRun).thenDo tailRun
  have enough : ((((5 + 19) + steps) + 3) + 4) + 1 ≤ 422 := by omega
  have complete := fullRun.halt_success
    (fetch_of_code image finish 40 (.base .ECALL) (by decide) haltPC rfl) halt status
    (422 - ((((5 + 19) + steps) + 3) + 4 + 1))
  rw [show ((((5 + 19) + steps) + 3) + 4) + (422 - ((((5 + 19) + steps) + 3) + 4 + 1) + 1) = 422 by omega]
    at complete
  have decoded : riscvDimensionOutput 2 2 151232273264067 140737488355328 finish =
      Gauss.toVector (Gauss.runFuel fuel pair).u := by
    funext i
    fin_cases i
    · change (finish.getMem (0x200028 : Word)).toInt = (Gauss.runFuel fuel pair).u.x
      rw [low, unpackedRegs.1]
      exact Gauss.signed_word_exact _ (by linarith [(abs_lt.mp coordinates.1).1])
        (by linarith [(abs_lt.mp coordinates.1).2])
    · change (finish.getMem (0x200030 : Word)).toInt = (Gauss.runFuel fuel pair).u.y
      rw [high, unpackedRegs.2]
      exact Gauss.signed_word_exact _ (by linarith [(abs_lt.mp coordinates.2.1).1])
        (by linarith [(abs_lt.mp coordinates.2.1).2])
  dsimp only
  change (execute image 422 (twoInitial basis) (some twoRegions)).exit = .success ∧
    HermiteShortVector 151232273264067 140737488355328 basis
      (riscvDimensionOutput 2 2 151232273264067 140737488355328 (execute image 422 (twoInitial basis) (some twoRegions)).state) ∧
    (execute image 422 (twoInitial basis) (some twoRegions)).cycles ≤ 422
  rw [complete]
  refine ⟨rfl, ?_, ?_⟩
  · change HermiteShortVector 151232273264067 140737488355328 basis
      (riscvDimensionOutput 2 2 151232273264067 140737488355328 finish)
    rw [decoded]
    exact Gauss.reduced_short basis input (Gauss.runFuel fuel pair) spec colNorms.2
  · change ((((5 + 23) + cycles) + 3) + 4) + 1 ≤ 422
    omega

end HermiteSVP.GaussMachine
