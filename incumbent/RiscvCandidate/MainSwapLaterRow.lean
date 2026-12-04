import RiscvCandidate.MainSwapLaterPrevious
import RiscvCandidate.MainSwapLaterCurrent

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rowWritten (k i : Nat) : List Nat :=
  [256,257,258,256,257,64+8*i+(k-1),280,258,64+8*i+k,280]

/-- One complete later-row formula update, using the saved old pivot and
coefficient. Both divisions are the checked signed integer division routine. -/
theorem run_rowSlow (state : State) (n k i : Nat) (previous next B a b den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*3683))
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (BStored : StoresInt state (workSlot 274) B)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (denStored : StoresInt state (workSlot 273) den)
    (prepared : ExactDiv.Prepared state 273 den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (aBound : a.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k) (bBound : b.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (previousQuotientBound : ((previous*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1))
    (currentQuotientBound : ((next*b-B*a)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (previousDivisible : den ∣ previous*a+B*b) (currentDivisible : den ∣ next*b-B*a) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapLaterPreviousBudget k denBits pB nB + swapLaterCurrentBudget k denBits pB nB + 1 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*481) ∧ MainSwapRows.Control finish n k i ∧ Pointers finish k i ∧
      StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) ∧
      StoresInt finish (workSlot (64+8*i+k)) ((next*b-B*a)/den) ∧
      WorkEffect state finish (rowWritten k i) := by
  have prevNum := (later_numerator_bound previous a B b pB (swapCoefficientBits k denBits pB nB k) (denBits-1)
    (swapCoefficientBits k denBits pB nB (k- 1)) previousBound aBound BBound bBound).1
  have currNum := (later_numerator_bound next b B a nB (swapCoefficientBits k denBits pB nB (k- 1)) (denBits-1)
    (swapCoefficientBits k denBits pB nB k) nextBound bBound BBound aBound).2
  obtain ⟨s1,t1,c1,run1,budget1,pc1,control1,ptr1,num1,effect1⟩ :=
    run_previousSum state n k i previous a B b denBits denBitsCap hk hi pc control ptr
      previousStored aStored BStored bStored pB nB pBcap nBcap previousBound aBound BBound bBound
  have next1 : StoresInt s1 (workSlot (192+(k+1))) next :=
    effect1.frame _ (by omega) (by simp; omega) nextStored
  have b1 : StoresInt s1 (workSlot (64+8*i+(k-1))) b :=
    effect1.frame _ (by omega) (by simp; omega) bStored
  have a1 : StoresInt s1 (workSlot (64+8*i+k)) a :=
    effect1.frame _ (by omega) (by simp; omega) aStored
  have B1 : StoresInt s1 (workSlot 274) B :=
    effect1.frame _ (by decide) (by simp) BStored
  obtain ⟨s2,t2,c2,run2,budget2,pc2,control2,ptr2,first2,second2,firstBound,secondBound,effect2⟩ :=
    run_currentProducts s1 n k i next b B a denBits denBitsCap hk hi pc1 control1 ptr1 next1 b1 B1 a1
      pB nB pBcap nBcap nextBound bBound BBound aBound
  have effect12 := effect1.trans effect2
  have num2 : StoresInt s2 (workSlot 258) (previous*a+B*b) :=
    effect2.frame _ (by decide) (by simp) num1
  have den2 : StoresInt s2 (workSlot 273) den :=
    effect12.frame _ (by decide) (by simp) denStored
  have one2 : StoresInt s2 (workSlot 282) 1 :=
    effect12.frame _ (by decide) (by simp) oneStored
  have prep2 : ExactDiv.Prepared s2 273 den :=
    prepared.frame (effect12.memory 273 (by decide) (by simp)) (effect12.memory 281 (by decide) (by simp))
  obtain ⟨s3,t3,c3,run3,budget3,pc3,result3,effect3⟩ :=
    run_divCall .dividePrevious s2 n k i (previous*a+B*b) den (swapPreviousNumeratorBits k denBits pB nB) denBits
      (swapCoefficientBits k denBits pB nB (k-1)) (by simp [IsDivision]) hk hi pc2 control2 ptr2 num2 prep2 one2
      prevNum denBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
      (by unfold gramDetBits at denBitsCap; omega) positive previousQuotientBound previousDivisible
  have first3 : StoresInt s3 (workSlot 256) (next*b) :=
    effect3.frame _ (by decide) (by simp [destination]; omega) first2
  have second3 : StoresInt s3 (workSlot 257) (B*a) :=
    effect3.frame _ (by decide) (by simp [destination]; omega) second2
  obtain ⟨s4,t4,run4,budget4,result4⟩ :=
    run_addCall .difference s3 n k i (next*b) (B*a) (swapCurrentNumeratorBits k denBits pB nB) (by simp) hk hi pc3
      (control2.after effect3.main) (ptr2.after effect3.main) first3 second3 firstBound secondBound
      (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect34 := effect3.trans result4.effect
  have den4 : StoresInt s4 (workSlot 273) den :=
    effect34.frame _ (by decide) (by simp [destination]; omega) den2
  have one4 : StoresInt s4 (workSlot 282) 1 :=
    effect34.frame _ (by decide) (by simp [destination]; omega) one2
  have prep4 : ExactDiv.Prepared s4 273 den :=
    prep2.frame (effect34.memory 273 (by decide) (by simp [destination]; omega))
      (effect34.memory 281 (by decide) (by simp [destination]; omega))
  have num4 : StoresInt s4 (workSlot 258) (next*b-B*a) := by simpa [destination] using result4.stored
  obtain ⟨s5,t5,c5,run5,budget5,pc5,result5,effect5⟩ :=
    run_divCall .divideCurrent s4 n k i (next*b-B*a) den (swapCurrentNumeratorBits k denBits pB nB) denBits
      (swapCoefficientBits k denBits pB nB k) (by simp [IsDivision]) hk hi result4.pc
      ((control2.after effect3.main).after result4.effect.main)
      ((ptr2.after effect3.main).after result4.effect.main) num4 prep4 one4
      currNum denBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
      (by unfold gramDetBits at denBitsCap; omega) positive currentQuotientBound currentDivisible
  have prev5 : StoresInt s5 (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) :=
    (result4.effect.trans effect5).frame _ (by omega) (by simp [destination]; omega) (by simpa [destination] using result3)
  have effect := ((effect12.trans effect3).trans result4.effect).trans effect5
  refine ⟨s5,t1+t2+t3+t4+t5,c1+c2+c3+t4+c5,
    (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5,
    by omega,by simpa [returnIndex,callIndex,instructions] using pc5,
    ((control2.after effect3.main).after result4.effect.main).after effect5.main,
    ((ptr2.after effect3.main).after result4.effect.main).after effect5.main,prev5,
    by simpa [destination] using result5,?_⟩
  simpa [rowWritten,destination,List.append_assoc] using effect

end HermiteSVP.RiscvCandidate.MainSwapLater
