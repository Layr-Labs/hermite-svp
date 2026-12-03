import RiscvCandidate.MainSwapLaterCalls

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_previous (state : State) (n k i : Nat) (d a B b den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (hk : k<8) (hi : i<8) (pc : state.pc=BitVec.ofNat 64 (4096+4*420))
    (control : MainSwapRows.Control state n k i)
    (dStored : StoresInt state (workSlot (192+(k-1))) d)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (BStored : StoresInt state (workSlot 274) B)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (denStored : StoresInt state (workSlot 273) den)
    (prepared : ExactDiv.Prepared state 273 den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (dWidth : d.natAbs ≤ 2 ^ pB) (aBound : a.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB k))
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (bBound : b.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB (k- 1)))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (quotientBound : ((d*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1)) (divisible : den ∣ d*a+B*b) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapLaterPreviousBudget k denBits pB nB ∧
      finish.pc=BitVec.ofNat 64 (4096+4*446) ∧ MainSwapRows.Control finish n k i ∧
      StoresInt finish (workSlot 277) ((d*a+B*b)/den) ∧
      WorkEffect state finish [256,257,258,277,280] := by
  have product1 := mul_abs_pow_bound d a (pB) (swapCoefficientBits k denBits pB nB k) dWidth aBound
  have product2 := mul_abs_pow_bound B b (denBits-1) (swapCoefficientBits k denBits pB nB (k- 1)) BBound bBound
  have numerator := (later_numerator_bound d a B b (pB) (swapCoefficientBits k denBits pB nB k) (denBits-1) (swapCoefficientBits k denBits pB nB (k- 1)) dWidth aBound BBound bBound).1
  have firstBound : (d*a).natAbs ≤ 2^swapPreviousNumeratorBits k denBits pB nB :=
    product1.trans (Nat.pow_le_pow_right (by decide) (by
      unfold swapPreviousNumeratorBits swapNumeratorBits
      have bound := Nat.le_max_left (pB + swapCoefficientBits k denBits pB nB k) ((denBits-1) + swapCoefficientBits k denBits pB nB (k- 1))
      omega))
  have secondWidth : (B*b).natAbs ≤ 2^swapPreviousNumeratorBits k denBits pB nB :=
    product2.trans (Nat.pow_le_pow_right (by decide) (by
      unfold swapPreviousNumeratorBits swapNumeratorBits
      have bound := Nat.le_max_right (pB + swapCoefficientBits k denBits pB nB k) ((denBits-1) + swapCoefficientBits k denBits pB nB (k- 1))
      omega))
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .mulPrevious state n k i d a pB (swapCoefficientBits k denBits pB nB k) (by simp [IsMul]) hk hi pc
      control dStored aStored dWidth aBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have B1 : StoresInt s1 (workSlot 274) B :=
    result1.effect.frame _ (by decide) (by simp [destination]) BStored
  have b1 : StoresInt s1 (workSlot (64+8*i+(k-1))) b :=
    result1.effect.frame _ (by omega) (by simp [destination]; omega) bStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .mulCoefficient s1 n k i B b (denBits-1) (swapCoefficientBits k denBits pB nB (k- 1)) (by simp [IsMul]) hk hi
      result1.pc (control.after result1.effect.main) B1 b1 BBound bBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect12 := result1.effect.trans result2.effect
  have first2 : StoresInt s2 (workSlot 256) (d*a) :=
    result2.effect.frame _ (by decide) (by simp [destination]) result1.stored
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_addCall .sum s2 n k i (d*a) (B*b) (swapPreviousNumeratorBits k denBits pB nB) (by simp) hk hi result2.pc
      (control.after effect12.main) first2 result2.stored firstBound secondWidth (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect123 := effect12.trans result3.effect
  have den3 : StoresInt s3 (workSlot 273) den :=
    effect123.frame _ (by decide) (by simp [destination]) denStored
  have one3 : StoresInt s3 (workSlot 282) 1 :=
    effect123.frame _ (by decide) (by simp [destination]) oneStored
  have prep3 : ExactDiv.Prepared s3 273 den :=
    prepared.frame (effect123.memory 273 (by decide) (by simp [destination]))
      (effect123.memory 281 (by decide) (by simp [destination]))
  have num3 : StoresInt s3 (workSlot 258) (d*a+B*b) := by simpa [destination] using result3.stored
  obtain ⟨s4,t4,c4,run4,budget4,pc4,result4,effect4⟩ :=
    run_divCall .dividePrevious s3 n k i (d*a+B*b) den (swapPreviousNumeratorBits k denBits pB nB) denBits (swapCoefficientBits k denBits pB nB (k-1)) (by simp [IsDivision]) hk hi
      result3.pc (control.after effect123.main) num3 prep3 one3
      numerator denBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega) (by unfold gramDetBits at denBitsCap; omega) positive quotientBound divisible
  have effect := effect123.trans effect4
  refine ⟨s4,t1+t2+t3+t4,c1+c2+t3+c4,((run1.thenDo run2).thenDo run3).thenDo run4,
    by unfold swapLaterPreviousBudget swapProductBudget; omega,pc4,control.after effect.main,result4,?_⟩
  simpa [destination] using effect

end HermiteSVP.RiscvCandidate.MainSwapLater
