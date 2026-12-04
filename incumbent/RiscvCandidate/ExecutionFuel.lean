import RiscvCandidate.Execution

/-! Every unfinished instruction consumes at least one modeled cycle. -/
namespace HermiteSVP.RiscvCandidate
open Riscv RiscvZkvm.Rv64

theorem instructionCycles_positive (instruction : Instruction) :
    1 ≤ instructionCycles instruction := by
  cases instruction with
  | base instruction => cases instruction <;> simp [instructionCycles]
  | word op rd rs1 rs2 => cases op <;> simp [instructionCycles]
  | sraiw rd rs shift => simp [instructionCycles]

theorem unfinished_steps_le_cycles (image : Image) (steps : Nat) (state : State)
    (unfinished : (execute image steps state).exit = .unfinished) :
    steps ≤ (execute image steps state).cycles := by
  induction steps generalizing state with
  | zero => simp [execute]
  | succ steps induction =>
    cases fetched : fetch image state with
    | none => simp [execute,fetched] at unfinished
    | some instruction =>
      cases stepped : ordinaryStep state instruction with
      | none =>
        cases instruction with
        | base instruction =>
          cases instruction <;> simp_all [execute,ordinaryStep]
          split_ifs at unfinished <;> cases unfinished
        | word op rd rs1 rs2 => simp [ordinaryStep] at stepped
        | sraiw rd rs shift => simp [ordinaryStep] at stepped
      | some next =>
        have first := execute_ordinary_step image instruction state next steps fetched stepped
        rw [first] at unfinished ⊢
        change (execute image steps next).exit = .unfinished at unfinished
        have later := induction next unfinished
        have positive := instructionCycles_positive instruction
        simp only [Riscv.Execution.charge]
        omega

theorem Runs.steps_le_cycles {image : Image} {start finish : State} {steps cycles : Nat}
    (run : Runs image start finish steps cycles) : steps ≤ cycles := by
  have zero := run 0
  simp only [Nat.add_zero,execute,Riscv.Execution.charge,Nat.add_zero] at zero
  have unfinished : (execute image steps start).exit = .unfinished := by rw [zero]
  have bounded := unfinished_steps_le_cycles image steps start unfinished
  simpa only [zero] using bounded

end HermiteSVP.RiscvCandidate
