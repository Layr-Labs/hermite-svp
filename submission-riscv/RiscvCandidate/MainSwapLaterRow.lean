import RiscvCandidate.MainSwapLaterPrevious
import RiscvCandidate.MainSwapLaterCurrent

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rowWritten (k i : Nat) : List Nat :=
  [275,276,256,257,258,277,280,281,256,257,258,259,280,281,64+8*i+(k-1),64+8*i+k]

/-- One complete later-row formula update, using the saved old pivot and
coefficient. Both divisions are the checked signed integer division routine. -/
theorem run_row (state : State) (n k i : Nat) (previous next B a b den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*419))
    (control : MainSwapRows.Control state n k i)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (BStored : StoresInt state (workSlot 274) B)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (denStored : StoresInt state (workSlot 273) den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (previousBound : previous.natAbs ≤ 2 ^ gramDetBits (k - 1)) (nextBound : next.natAbs ≤ 2 ^ gramDetBits (k + 1))
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (aBound : a.natAbs ≤ 2 ^ swapCoefficientBits k denBits k) (bBound : b.natAbs ≤ 2 ^ swapCoefficientBits k denBits (k- 1))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (previousQuotientBound : ((previous*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits (k-1))
    (currentQuotientBound : ((next*b-B*a)/den).natAbs ≤ 2^swapCoefficientBits k denBits k)
    (previousDivisible : den ∣ previous*a+B*b) (currentDivisible : den ∣ next*b-B*a) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapLaterPreviousBudget k denBits + swapLaterCurrentBudget k denBits + swapLaterCopyBudget k denBits ∧
      finish.pc=BitVec.ofNat 64 (4096+4*483) ∧ MainSwapRows.Control finish n k i ∧
      StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) ∧
      StoresInt finish (workSlot (64+8*i+k)) ((next*b-B*a)/den) ∧
      WorkEffect state finish (rowWritten k i) := by
  obtain ⟨s1,t1,run1,budget1,result1⟩ :=
    run_copyCall .saveCurrent state n k i a (swapCoefficientBits k denBits k) (by simp [IsCopy]) hk hi pc control aStored aBound
  have b1 : StoresInt s1 (workSlot (64+8*i+(k-1))) b :=
    result1.effect.frame _ (by omega) (by simp [destination]; omega) bStored
  obtain ⟨s2,t2,run2,budget2,result2⟩ :=
    run_copyCall .savePrevious s1 n k i b (swapCoefficientBits k denBits (k-1)) (by simp [IsCopy]) hk hi
      result1.pc (control.after result1.effect.main) b1 bBound
  have effect12 := result1.effect.trans result2.effect
  have a2 : StoresInt s2 (workSlot 275) a :=
    result2.effect.frame _ (by decide) (by simp [destination]) result1.stored
  have previous2 : StoresInt s2 (workSlot (192+(k-1))) previous :=
    effect12.frame _ (by omega) (by simp [destination]; omega) previousStored
  have B2 : StoresInt s2 (workSlot 274) B :=
    effect12.frame _ (by decide) (by simp [destination]) BStored
  have den2 : StoresInt s2 (workSlot 273) den :=
    effect12.frame _ (by decide) (by simp [destination]) denStored
  have one2 : StoresInt s2 (workSlot 282) 1 :=
    effect12.frame _ (by decide) (by simp [destination]) oneStored
  obtain ⟨s3,t3,c3,run3,budget3,pc3,control3,previous3,effect3⟩ :=
    run_previous s2 n k i previous a B b den denBits denBitsCap hk hi result2.pc
      (control.after effect12.main) previous2 a2 B2 result2.stored den2 one2
      previousBound aBound BBound bBound denBound positive previousQuotientBound previousDivisible
  have effect123 := effect12.trans effect3
  have next3 : StoresInt s3 (workSlot (192+(k+1))) next :=
    effect123.frame _ (by omega) (by simp [destination]; omega) nextStored
  have b3 : StoresInt s3 (workSlot 276) b :=
    effect3.frame _ (by decide) (by simp) result2.stored
  have a3 : StoresInt s3 (workSlot 275) a :=
    effect3.frame _ (by decide) (by simp) a2
  have B3 : StoresInt s3 (workSlot 274) B :=
    effect3.frame _ (by decide) (by simp) B2
  have den3 : StoresInt s3 (workSlot 273) den :=
    effect3.frame _ (by decide) (by simp) den2
  have one3 : StoresInt s3 (workSlot 282) 1 :=
    effect3.frame _ (by decide) (by simp) one2
  obtain ⟨s4,t4,c4,run4,budget4,pc4,control4,current4,effect4⟩ :=
    run_current s3 n k i next b B a den denBits denBitsCap hk hi pc3 control3 next3 b3 B3 a3 den3 one3
      nextBound bBound BBound aBound denBound positive currentQuotientBound currentDivisible
  have previous4 : StoresInt s4 (workSlot 277) ((previous*a+B*b)/den) :=
    effect4.frame _ (by decide) (by simp) previous3
  obtain ⟨s5,t5,run5,budget5,result5⟩ :=
    run_copyCall .storePrevious s4 n k i ((previous*a+B*b)/den) (swapCoefficientBits k denBits (k-1)) (by simp [IsCopy])
      hk hi pc4 control4 previous4 previousQuotientBound
  have current5 : StoresInt s5 (workSlot 259) ((next*b-B*a)/den) :=
    result5.effect.frame _ (by decide) (by simp [destination]; omega) current4
  obtain ⟨s6,t6,run6,budget6,result6⟩ :=
    run_copyCall .storeCurrent s5 n k i ((next*b-B*a)/den) (swapCoefficientBits k denBits k) (by simp [IsCopy])
      hk hi result5.pc (control4.after result5.effect.main) current5 currentQuotientBound
  have previous6 : StoresInt s6 (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) :=
    result6.effect.frame _ (by omega) (by simp [destination]; omega) result5.stored
  have effect := (((effect123.trans effect4).trans result5.effect).trans result6.effect)
  refine ⟨s6,t1+t2+t3+t4+t5+t6,t1+t2+c3+c4+t5+t6,
    ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6,
    by unfold swapLaterCopyBudget; omega,result6.pc,control.after effect.main,previous6,result6.stored,?_⟩
  simpa [rowWritten,destination,List.append_assoc] using effect

end HermiteSVP.RiscvCandidate.MainSwapLater
