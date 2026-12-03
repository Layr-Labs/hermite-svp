import RiscvCandidate.MainOutputLoop
import RiscvCandidate.ProgramFast

/-!
The final output block of the submitted program, including every actual
serialization instruction and the successful HALT.  The only numerical
precondition is the proved bound on the final first basis row.
-/
namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Starting at instruction 489, write the first basis row to the protected
output buffer and halt successfully. The bound includes the HALT cycle.
The returned equality remains true for every additional amount of fuel. -/
theorem execute_output (state : State) (n : Nat) (values : Fin n → Int)
    (positive : 0 < n) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 489))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (stored : RowStored state values)
    (bounded : ∀ index, (values index).natAbs ≤ 2^24) :
    ∃ finish cycles,
      (∀ extra, execute Program.image (cycles + extra) state =
        { exit := .success, state := finish, cycles := cycles }) ∧
      cycles ≤ 19 * n + 6 ∧ cycles ≤ 158 ∧
      riscvOutput finish = values ∧
      (∀ address, OutsidePrefix address n → finish.getMem address = state.getMem address) := by
  have start := startEnd_fields state pc
  have startControl : Control (startEnd state) n 0 := by
    refine ⟨?_, ?_, start.2.1, start.2.2.1, start.2.2.2.1⟩
    · simpa [positive] using start.1
    · exact (start.2.2.2.2.2 .x18 (by decide) (by decide) (by decide)).trans dimension
  have startStored : RowStored (startEnd state) values := by
    intro index
    exact (stored index).frame (fun _ _ => start.2.2.2.2.1 _)
  obtain ⟨finished, steps, loopRun, budget, control, _, written, memory⟩ :=
    run_prefix (startEnd state) n n values nle (by omega) startControl startStored bounded
  have endPC : finished.pc = BitVec.ofNat 64 (4096 + 4 * 511) := by
    simpa using control.1
  have run := ((run_start state pc).thenDo loopRun).thenDo (run_haltSetup finished endPC)
  have execute (extra : Nat) := run.halt_success
    (fetch_fast Program.image (haltEnd finished) 513 (.base .ECALL) (by decide)
      (by simp [haltEnd, haltInstructions, execInstrBr, MachineState.setPC, endPC]) (by rfl))
    (by rfl) (by rfl) extra
  refine ⟨haltEnd finished, 3 + steps + 3, ?_, by omega, by omega, ?_, ?_⟩
  · intro extra
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using execute extra
  · apply decode_written (haltEnd finished) values nle
    · intro index before
      rw [haltEnd_memory, written index before]
    · exact bounded
  · intro address outside
    rw [haltEnd_memory, memory address outside, start.2.2.2.2.1]

end HermiteSVP.RiscvCandidate.MainOutput
