import RiscvCandidate.PivotCyclePotential
import RiscvCandidate.MainOuterGuard
import RiscvCandidate.NativeOuterStep
import RiscvCandidate.NativeSwapAccessors

/-! Outer-loop invariant and bounded composition of complete concrete iterations. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Credit for a current row whose descending sweep only probes its columns. -/
noncomputable def nativeReductionCredit {n : Nat} (position : NativePosition n n) : Nat := by
  classical
  exact if running : position.index < n then
    if RowNoops position.state (currentRow position running) then reductionCredit position.index else 0
  else 0

theorem nativeReductionCredit_done {n : Nat} (position : NativePosition n n)
    (done : position.index = n) : nativeReductionCredit position = 0 := by
  simp [nativeReductionCredit, done]

theorem nativeReductionCredit_of_noops {n : Nat} (position : NativePosition n n)
    (running : position.index < n) (already : RowNoops position.state (currentRow position running)) :
    nativeReductionCredit position = reductionCredit position.index := by
  classical
  simp [nativeReductionCredit,running,already]

theorem nativeReductionCredit_of_active {n : Nat} (position : NativePosition n n)
    (running : position.index < n) (active : ¬RowNoops position.state (currentRow position running)) :
    nativeReductionCredit position = 0 := by
  classical
  simp [nativeReductionCredit,running,active]

/-- An adjacent swap moves the just-reduced row to k-1 and leaves its
coefficients at all columns strictly before k-1 unchanged. -/
theorem movedRowNoops {n : Nat} (s : LLLState n n) (k : Fin n)
    (positive : 0 < k.val) (valid : s.Valid) (independent : s.b.independent) :
    RowNoops ((s.sizeReduce k.val).swapStep k.val) (previousRow k) := by
  intro j earlier reducing
  let reduced := s.sizeReduce k.val
  let determinant : Fin (n+1) := ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  have smaller : j.val < k.val := by
    change j.val < k.val-1 at earlier
    omega
  have unchanged : determinant.val ≠ k.val := by
    change j.val < k.val-1 at earlier
    change j.val+1 ≠ k.val
    omega
  change (reduced.swapStep k.val).d.get determinant <
    2 * ((((reduced.swapStep k.val).ν.getRow (previousRow k)).get j).natAbs) at reducing
  rw [NativeSwap.determinant_get reduced k positive determinant,if_neg unchanged,
    NativeSwap.coefficients_previous reduced k positive j,if_pos earlier] at reducing
  dsimp only [reduced] at reducing
  rw [LLLState.sizeReduce_d] at reducing
  have bounded := LLLState.sizeReduce_ν_bound s k.val k.isLt valid independent j.val smaller
  change 2 * ((reduced.ν.getRow k).get j).natAbs ≤ s.d.get determinant at bounded
  exact (Nat.not_lt_of_ge bounded) reducing

structure OuterStored {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (processed : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*172)
  dimension : state.getReg .x18 = BitVec.ofNat 64 n
  index : state.getReg .x19 = BitVec.ofNat 64 (nativeOuter basis hn processed).index
  fuel : state.getReg .x23 = BitVec.ofNat 64 (28008-processed)
  native : NativeStored state (nativeOuter basis hn processed).state
  constants : ProgramConstants state
  stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop

structure OuterFinished {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*489)
  dimension : state.getReg .x18 = BitVec.ofNat 64 n
  native : NativeStored state (nativeOuter basis hn 28008).state
  constants : ProgramConstants state
  stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop

theorem outer_finish {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8) (processed : Nat) (within : processed≤28008)
    (stored : OuterStored state basis hn processed)
    (done : (nativeOuter basis hn processed).index=n) :
    Runs Program.image state (outerTest state) 1 1 ∧
      OuterFinished (outerTest state) basis hn := by
  have doneIndex : state.getReg .x19 = BitVec.ofNat 64 n := by
    simpa only [done] using stored.index
  obtain ⟨run,pc,effect⟩ := run_outerDone state n stored.pc stored.dimension doneIndex nle
  refine ⟨run,pc,(effect.main .x18 (by simp [MainRegister])).trans stored.dimension,?_,?_,
    (effect.main .x2 (by simp [MainRegister])).trans stored.stack⟩
  · rw [←nativeOuter_terminal_eq basis hn processed within done]
    exact stored.native.workFrame nle (fun index inside => effect.memory index (by omega) (by simp))
  · intro index
    have constant := stored.constants index
    rw [temporarySlot_work] at constant ⊢
    exact effect.frame _ (by have := index.isLt; omega) (by simp) constant

theorem run_outerRemaining_of_step {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent)
    (step : ∀ (state : State) (processed : Nat), processed<28008 →
      (nativeOuter basis hn processed).index<n → OuterStored state basis hn processed →
      ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
        cycles + nativeReductionCredit (nativeOuter basis hn processed) +
          advancePrefixCost (nativeOuter basis hn processed).index +
            pivotPotential (nativeOuter basis hn (processed + 1)).state ≤
          advancePrefixCost (nativeOuter basis hn (processed + 1)).index +
            pivotPotential (nativeOuter basis hn processed).state +
            nativeReductionCredit (nativeOuter basis hn (processed + 1)) ∧
        OuterStored finish basis hn (processed+1))
    (remaining : Nat) (state : State) (processed : Nat) (total : processed+remaining=28008)
    (stored : OuterStored state basis hn processed) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles + nativeReductionCredit (nativeOuter basis hn processed) +
        advancePrefixCost (nativeOuter basis hn processed).index ≤
        advancePrefixCost n + pivotPotential (nativeOuter basis hn processed).state + 1 ∧
      OuterFinished finish basis hn := by
  induction remaining generalizing state processed with
  | zero =>
    have same : processed=28008 := by omega
    have done : (nativeOuter basis hn processed).index=n := by
      rw [same]
      exact nativeOuter_28008_done basis hn nle fits independent
    obtain ⟨run,finish⟩ := outer_finish state basis hn nle processed (by omega) stored done
    exact ⟨outerTest state,1,1,run,by rw [nativeReductionCredit_done _ done,done]; omega,finish⟩
  | succ remaining ih =>
    by_cases done : (nativeOuter basis hn processed).index=n
    · obtain ⟨run,finish⟩ := outer_finish state basis hn nle processed (by omega) stored done
      exact ⟨outerTest state,1,1,run,by rw [nativeReductionCredit_done _ done,done]; omega,finish⟩
    · have running : (nativeOuter basis hn processed).index<n :=
        Nat.lt_of_le_of_ne (nativeOuter basis hn processed).index_le done
      obtain ⟨next,t1,c1,run1,cost1,nextStored⟩ :=
        step state processed (by omega) running stored
      obtain ⟨finish,t2,c2,run2,cost2,finishStored⟩ :=
        ih next (processed+1) (by omega) nextStored
      exact ⟨finish,t1+t2,c1+c2,run1.thenDo run2,by omega,finishStored⟩

end HermiteSVP.RiscvCandidate.MainExecution
