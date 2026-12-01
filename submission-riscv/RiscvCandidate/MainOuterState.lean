import RiscvCandidate.LoopCycleBounds
import RiscvCandidate.MainOuterGuard
import RiscvCandidate.NativeOuterStep

/-! Outer-loop invariant and bounded composition of complete concrete iterations. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

structure OuterStored {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (processed : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*172)
  dimension : state.getReg .x18 = BitVec.ofNat 64 n
  index : state.getReg .x19 = BitVec.ofNat 64 (nativeOuter basis hn processed).index
  fuel : state.getReg .x23 = BitVec.ofNat 64 (16808-processed)
  native : NativeStored state (nativeOuter basis hn processed).state
  constants : ProgramConstants state
  stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop

structure OuterFinished {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*489)
  dimension : state.getReg .x18 = BitVec.ofNat 64 n
  native : NativeStored state (nativeOuter basis hn 16808).state
  constants : ProgramConstants state
  stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop

theorem outer_finish {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8) (processed : Nat) (within : processed≤16808)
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
    (step : ∀ (state : State) (processed : Nat), processed<16808 →
      (nativeOuter basis hn processed).index<n → OuterStored state basis hn processed →
      ∃ (finish : State) (instructions cycles swaps : Nat),
        Runs Program.image state finish instructions cycles ∧
        cycles + advancePrefixCost (nativeOuter basis hn processed).index ≤
          15348790 * swaps + advancePrefixCost (nativeOuter basis hn (processed + 1)).index ∧
        ProgressTrace n (nativeOuter basis hn processed).state.potential
          (nativeOuter basis hn processed).index
          (nativeOuter basis hn (processed+1)).state.potential
          (nativeOuter basis hn (processed+1)).index 1 swaps ∧
        OuterStored finish basis hn (processed+1))
    (remaining : Nat) (state : State) (processed : Nat) (total : processed+remaining=16808)
    (stored : OuterStored state basis hn processed) :
    ∃ finish instructions cycles iterations swaps,
      Runs Program.image state finish instructions cycles ∧
      cycles + advancePrefixCost (nativeOuter basis hn processed).index ≤
        15348790 * swaps + advancePrefixCost n + 1 ∧
      ProgressTrace n (nativeOuter basis hn processed).state.potential
        (nativeOuter basis hn processed).index
        (nativeOuter basis hn 16808).state.potential n iterations swaps ∧
      OuterFinished finish basis hn := by
  induction remaining generalizing state processed with
  | zero =>
    have same : processed=16808 := by omega
    have done : (nativeOuter basis hn processed).index=n := by
      rw [same]
      exact nativeOuter_16808_done basis hn nle fits independent
    obtain ⟨run,finish⟩ := outer_finish state basis hn nle processed (by omega) stored done
    refine ⟨outerTest state,1,1,0,0,run,by simp [done, Nat.add_comm],?_,finish⟩
    rw [← nativeOuter_terminal_eq basis hn processed (by omega) done]
    simpa only [done] using (ProgressTrace.refl (dimension := n)
      (nativeOuter basis hn processed).state.potential (nativeOuter basis hn processed).index)
  | succ remaining ih =>
    by_cases done : (nativeOuter basis hn processed).index=n
    · obtain ⟨run,finish⟩ := outer_finish state basis hn nle processed (by omega) stored done
      refine ⟨outerTest state,1,1,0,0,run,by simp [done, Nat.add_comm],?_,finish⟩
      rw [← nativeOuter_terminal_eq basis hn processed (by omega) done]
      simpa only [done] using (ProgressTrace.refl (dimension := n)
        (nativeOuter basis hn processed).state.potential (nativeOuter basis hn processed).index)
    · have running : (nativeOuter basis hn processed).index<n :=
        Nat.lt_of_le_of_ne (nativeOuter basis hn processed).index_le done
      obtain ⟨next,t1,c1,s1,run1,cost1,trace1,nextStored⟩ :=
        step state processed (by omega) running stored
      obtain ⟨finish,t2,c2,i2,s2,run2,cost2,trace2,finishStored⟩ :=
        ih next (processed+1) (by omega) nextStored
      exact ⟨finish,t1+t2,c1+c2,1+i2,s1+s2,run1.thenDo run2,by omega,
        trace1.append trace2,finishStored⟩

end HermiteSVP.RiscvCandidate.MainExecution
