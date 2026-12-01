import RiscvCandidate.MainOutputIteration

namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def RowStored {n : Nat} (state : State) (values : Fin n → Int) : Prop :=
  ∀ index, StoresInt state (basisSlot 0 index.val) (values index)

def WrittenPrefix {n : Nat} (state : State) (values : Fin n → Int) (count : Nat) : Prop :=
  ∀ index : Fin n, index.val < count →
    state.getMem (outputAddress index.val) = BitVec.ofInt 64 (values index)

def OutsidePrefix (address : Word) (count : Nat) : Prop :=
  ∀ index < count, address ≠ outputAddress index

/-- The actual bounded output loop. Memory outside its written output cells,
including the entire integer basis and original input, is unchanged. -/
theorem run_prefix (state : State) (n count : Nat) (values : Fin n → Int)
    (nle : n ≤ 8) (within : count ≤ n)
    (initial : Control state n 0)
    (stored : RowStored state values)
    (bounded : ∀ index, (values index).natAbs ≤ 2^24) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 19 * count ∧
      Control finish n count ∧ RowStored finish values ∧ WrittenPrefix finish values count ∧
      (∀ address, OutsidePrefix address count → finish.getMem address = state.getMem address) := by
  induction count with
  | zero =>
    refine ⟨state, 0, Runs.zero _ _, by omega, initial, stored, ?_, ?_⟩
    · intro index impossible; omega
    · intro address _; rfl
  | succ count ih =>
    obtain ⟨middle, steps, run, budget, control, middleStored, written, framed⟩ := ih (by omega)
    have before : count < n := by omega
    let index : Fin n := ⟨count,before⟩
    obtain ⟨finish, nextSteps, nextRun, nextBudget, nextControl, memory⟩ :=
      run_iteration middle n count (values index) nle before control
        (middleStored index) (bounded index)
    refine ⟨finish, steps + nextSteps, run.thenDo nextRun, by omega, nextControl, ?_, ?_, ?_⟩
    · intro i
      apply (middleStored i).frame
      intro offset offsetBound
      rw [memory, if_neg (basis_output_separate i.val count offset
        (by have h := i.isLt; omega) (by omega) offsetBound)]
    · intro i hi
      by_cases same : i.val = count
      · have equal : i = index := Fin.ext same
        subst i
        rw [memory, if_pos rfl]
      · have earlier : i.val < count := by omega
        rw [memory, if_neg (outputAddress_distinct i.val count
          (by have h := i.isLt; omega) (by omega) same), written i earlier]
    · intro address outside
      rw [memory, if_neg (outside count (by omega))]
      exact framed address (fun i hi => outside i (by omega))

theorem decode_written {n : Nat} (state : State) (values : Fin n → Int)
    (nle : n ≤ 8) (written : WrittenPrefix state values n)
    (bounded : ∀ index, (values index).natAbs ≤ 2^24) :
    riscvOutput state = values := by
  funext index
  change (readBuffer state (riscvOutputBase + 8 * index.val) 8).toInt = values index
  rw [read_outputWord _ _ (by have h := index.isLt; omega), written index index.isLt]
  have small := bounded index
  have signed := Int.natAbs_eq (values index)
  apply BitVec.toInt_ofInt_eq_self (by decide)
  all_goals norm_num at *; rcases signed with signed | signed <;> omega

end HermiteSVP.RiscvCandidate.MainOutput
