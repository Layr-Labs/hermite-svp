import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceProbeBlocks

/-! Execution of the exact native size-reduction test 2*abs(ν[k,j]) > d[j+1]. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure ProbeResult (start finish : State) (a : Int) (d : Nat) : Prop where
  doubled : StoresInt finish (workSlot 256) (2*a)
  pc : finish.pc = BitVec.ofNat 64 (4096+4*(if d < 2*a.natAbs then 196 else 288))
  effect : WorkEffect start finish [256]

theorem run_probe (state : State) (k j : Nat) (a : Int) (d : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*177))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j+1))
    (hk : k < 8) (hj : j < 8)
    (aStored : StoresInt state (coefficientSlot k j) a)
    (dStored : StoresInt state (determinantSlot (j+1)) (d:Int))
    (aBound : a.natAbs ≤ 2^reductionCoefficientBits k (j+1))
    (dBound : d ≤ 2^(35*(j+1)))
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ reductionProbeBudget k (j+1) ∧ ProbeResult state finish a d := by
  have capacity : reductionCoefficientBits k (j+1) / 32 + 1 < 256 := by
    unfold reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
    omega
  have doubledBound : (2*a).natAbs ≤ 2^(reductionCoefficientBits k (j+1)+1) := by
    simpa only [Nat.add_comm 1] using
      mul_abs_pow_bound 2 a 1 (reductionCoefficientBits k (j+1)) (by decide) aBound
  have compareD : (d:Int).natAbs ≤ 2^(reductionCoefficientBits k (j+1)+1) := by
    rw [Int.natAbs_natCast]
    apply dBound.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold reductionCoefficientBits
    omega
  have aIndex := reduceRowWork_lt true k j hk hj
  have aStored0 : StoresInt state (workSlot (reduceRowWork true k j)) a := by
    simpa only [coefficientSlot_work,reduceRowWork,ite_true] using aStored
  have dStored0 : StoresInt state (workSlot (192+(j+1))) (d:Int) := by
    simpa only [determinantSlot_work] using dStored
  let doubleStart := probeSetup .double state
  have doublePc := probeSetup_pc .double state pc
  have doubleArgs := probeDouble_arguments state k j rk rj
  have doubleSetup := probeSetup_effect .double state
  have aReady := doubleSetup.frame _ (by omega) (by simp) aStored0
  obtain ⟨doubleEnd,doubleSteps,doubleRun,doubleCost,doubleResult⟩ :=
    run_workAddSubBounded doubleStart 256 (reduceRowWork true k j) (reduceRowWork true k j) a a false
      (reductionCoefficientBits k (j+1))
      doublePc.1 doubleArgs.1 doubleArgs.2.1 doubleArgs.2.2 aReady aReady
      (by decide) (by omega) (by omega) (by omega) (by omega) aBound aBound capacity
      ((doubleSetup.main .x2 (by simp [MainRegister])).trans sp)
  have doubleEffect : WorkEffect state doubleEnd [256] := by
    simpa using doubleSetup.trans doubleResult.effect
  have comparePc : doubleEnd.pc = BitVec.ofNat 64 (4096+4*189) := by
    rw [doubleResult.pc,doublePc.2]
    decide
  let compareStart := probeSetup .compare doubleEnd
  have compareCounter := (doubleEffect.main .x24 (by simp [MainRegister])).trans rnext
  have compareFields := probeSetup_pc .compare doubleEnd comparePc
  have compareArgs := probeCompare_arguments doubleEnd (j+1) compareCounter
  have compareSetup := probeSetup_effect .compare doubleEnd
  have doubleReady : StoresInt compareStart (workSlot 256) (2*a) := by
    simpa only [two_mul,Bool.false_eq_true,ite_false] using
      compareSetup.frame 256 (by decide) (by simp) doubleResult.stored
  have dReady := compareSetup.frame (192+(j+1)) (by omega) (by simp)
    (doubleEffect.frame _ (by omega) (by simp; omega) dStored0)
  obtain ⟨compared,compareSteps,compareRun,compareCost,comparison,branchPc,compareEffect⟩ :=
    MainLovasz.run_workCompareBounded compareStart 256 (192+(j+1)) (2*a) (d:Int)
      (reductionCoefficientBits k (j+1)+1)
      compareFields.1 compareArgs.1 compareArgs.2 doubleReady dReady doubledBound compareD (by decide) (by omega)
  have branchPc' : compared.pc = BitVec.ofNat 64 (4096+4*194) := by
    rw [branchPc,compareFields.2]
    decide
  have branch := probeBranch_fields compared (2*a).natAbs d branchPc'
    (by simpa only [Int.natAbs_natCast] using comparison)
  have prefixEffect : WorkEffect state compared [256] := by
    simpa using (doubleEffect.trans compareSetup).trans compareEffect
  have finishEffect : WorkEffect state (probeBranch compared) [256] := by
    simpa using prefixEffect.trans branch.2
  have doubleCompared := compareEffect.frame 256 (by decide) (by simp) doubleReady
  have doubleFinish := branch.2.frame 256 (by decide) (by simp) doubleCompared
  have run := (((run_probeSetup .double state pc).thenDo doubleRun).thenDo
    ((run_probeSetup .compare doubleEnd comparePc).thenDo compareRun)).thenDo
      (run_probeBranch compared branchPc')
  refine ⟨probeBranch compared,12+doubleSteps+(5+compareSteps)+2,run,by unfold reductionProbeBudget; omega,
    doubleFinish,?_,finishEffect⟩
  simpa only [Int.natAbs_mul,show (2:Int).natAbs=2 by rfl] using branch.1

end HermiteSVP.RiscvCandidate.MainExecution
