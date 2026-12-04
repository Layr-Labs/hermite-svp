import RiscvCandidate.ProgramMulStep

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

def rowsEnd (rightCount count : Nat) (state : State) : State :=
  (rowEnd rightCount)^[count] state

theorem rowsEnd_zero (rightCount : Nat) (state : State) :
    rowsEnd rightCount 0 state = state := rfl

theorem rowsEnd_succ (rightCount count : Nat) (state : State) :
    rowsEnd rightCount (count + 1) state = rowsEnd rightCount count (rowEnd rightCount state) :=
  Function.iterate_succ_apply (rowEnd rightCount) count state

/-- Run every schoolbook row of the actual image, including the inner digit
branches and the outer row branch. Buffers need only be safe for execution;
the arithmetic refinement separately requires nonaliasing and valid digits. -/
theorem run_rows (leftCount rightCount : Nat) (state : State)
    (leftPositive : 0 < leftCount) (fit : leftCount + rightCount ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 747))
    (counter : state.getReg .x21 = 0)
    (leftLength : state.getReg .x19 = BitVec.ofNat 64 leftCount)
    (rightLength : state.getReg .x20 = BitVec.ofNat 64 rightCount)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (rowsEnd rightCount leftCount state)
        ((14 * rightCount + 13) * leftCount) ((17 * rightCount + 13) * leftCount) ∧
      (rowsEnd rightCount leftCount state).pc = BitVec.ofNat 64 (4096 + 4 * 774) ∧
      (rowsEnd rightCount leftCount state).getReg .x21 = BitVec.ofNat 64 leftCount ∧
      (rowsEnd rightCount leftCount state).getReg .x16 = state.getReg .x16 ∧
      (rowsEnd rightCount leftCount state).getReg .x17 = state.getReg .x17 ∧
      (rowsEnd rightCount leftCount state).getReg .x18 = state.getReg .x18 := by
  let ready (remaining : Nat) (s : State) : Prop :=
    remaining ≤ leftCount ∧
    s.pc = BitVec.ofNat 64 (4096 + 4 * if remaining = 0 then 774 else 747) ∧
    s.getReg .x21 = BitVec.ofNat 64 (leftCount - remaining) ∧
    s.getReg .x19 = BitVec.ofNat 64 leftCount ∧
    s.getReg .x20 = BitVec.ofNat 64 rightCount ∧
    s.getReg .x16 = state.getReg .x16 ∧
    s.getReg .x17 = state.getReg .x17 ∧
    s.getReg .x18 = state.getReg .x18
  have one (remaining : Nat) (s : State) (initial : ready (remaining + 1) s) :
      Runs Program.image s (rowEnd rightCount s)
        (14 * rightCount + 13) (17 * rightCount + 13) ∧
      ready remaining (rowEnd rightCount s) := by
    obtain ⟨remainingBound, currentPc, currentRow, currentLeft, currentRight,
      currentDestination, currentSource, currentSecond⟩ := initial
    have entryPc : s.pc = BitVec.ofNat 64 (4096 + 4 * 747) := by simpa using currentPc
    have rowFit : leftCount - (remaining + 1) + rightCount < Program.limbCapacity := by
      change leftCount - (remaining + 1) + rightCount < 256
      omega
    have rowRun := run_rowEnd rightCount (leftCount - (remaining + 1)) s
      (by omega) rowFit entryPc currentRow currentRight
      (by rw [currentSource]; exact leftSafe)
      (by rw [currentSecond]; exact rightSafe)
      (by rw [currentDestination]; exact destinationSafe)
    refine ⟨rowRun, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rowEnd_pc rightCount (leftCount - (remaining + 1)) leftCount s
        (by omega) (by omega) (by omega) entryPc currentRow currentRight currentLeft]
      by_cases zero : remaining = 0
      · have last : ¬leftCount - (remaining + 1) + 1 < leftCount := by omega
        simp only [if_neg last]
        simp only [zero, ite_true]
      · have more : leftCount - (remaining + 1) + 1 < leftCount := by omega
        simp only [if_pos more, if_neg zero]
    · rw [rowEnd_counter rightCount s (leftCount - (remaining + 1)) currentRow]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · exact (rowEnd_stable rightCount s .x19 (by simp)).trans currentLeft
    · exact (rowEnd_stable rightCount s .x20 (by simp)).trans currentRight
    · exact (rowEnd_stable rightCount s .x16 (by simp)).trans currentDestination
    · exact (rowEnd_stable rightCount s .x17 (by simp)).trans currentSource
    · exact (rowEnd_stable rightCount s .x18 (by simp)).trans currentSecond
  have initial : ready leftCount state := by
    refine ⟨le_refl _, ?_, ?_, leftLength, rightLength, rfl, rfl, rfl⟩
    · simpa only [if_neg (by omega : leftCount ≠ 0)] using pc
    · rw [Nat.sub_self]
      exact counter.trans rfl
  have result := runs_counted_loop Program.image (rowEnd rightCount) (rowsEnd rightCount)
    (rowsEnd_zero rightCount) (rowsEnd_succ rightCount)
    (14 * rightCount + 13) (17 * rightCount + 13) ready one leftCount state initial
  obtain ⟨_, exitPc, exitCounter, _, _, destination, source, second⟩ := result.2
  exact ⟨result.1, by simpa using exitPc, by simpa using exitCounter,
    destination, source, second⟩

theorem rows_cycle_bound (leftCount rightCount : Nat) (fit : leftCount + rightCount ≤ 256) :
    (17 * rightCount + 13) * leftCount ≤ 1117440 := by
  have left : leftCount ≤ 256 := by omega
  have right : 17 * rightCount + 13 ≤ 4365 := by omega
  nlinarith

end HermiteSVP.RiscvCandidate.ProgramMul
