import RiscvCandidate.MainSwapLaterCalls

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_currentProducts (state : State) (n k i : Nat) (d a B b : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (hk : k<8) (hi : i<8) (pc : state.pc=BitVec.ofNat 64 (4096+4*460))
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i)
    (dStored : StoresInt state (workSlot (192+(k+1))) d)
    (aStored : StoresInt state (workSlot (64+8*i+(k-1))) a)
    (BStored : StoresInt state (workSlot 274) B)
    (bStored : StoresInt state (workSlot (64+8*i+k)) b)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (dWidth : d.natAbs ≤ 2 ^ nB) (aBound : a.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB (k- 1)))
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (bBound : b.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB k))
    :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles + 3 + MainExecution.addSubCallBudget (swapCurrentNumeratorBits k denBits pB nB) +
        (ExactDiv.exactDivPreBudget denBits (swapCoefficientBits k denBits pB nB k) + 4) ≤ swapLaterCurrentBudget k denBits pB nB ∧
      finish.pc=BitVec.ofNat 64 (4096+4*468) ∧ MainSwapRows.Control finish n k i ∧ Pointers finish k i ∧
      StoresInt finish (workSlot 256) (d*a) ∧ StoresInt finish (workSlot 257) (B*b) ∧
      (d*a).natAbs ≤ 2^swapCurrentNumeratorBits k denBits pB nB ∧
      (B*b).natAbs ≤ 2^swapCurrentNumeratorBits k denBits pB nB ∧
      WorkEffect state finish [256,257] := by
  have product1 := mul_abs_pow_bound d a (nB) (swapCoefficientBits k denBits pB nB (k- 1)) dWidth aBound
  have product2 := mul_abs_pow_bound B b (denBits-1) (swapCoefficientBits k denBits pB nB k) BBound bBound
  have _numerator := (later_numerator_bound d a B b (nB) (swapCoefficientBits k denBits pB nB (k- 1)) (denBits-1) (swapCoefficientBits k denBits pB nB k) dWidth aBound BBound bBound).2
  have firstBound : (d*a).natAbs ≤ 2^swapCurrentNumeratorBits k denBits pB nB :=
    product1.trans (Nat.pow_le_pow_right (by decide) (by
      unfold swapCurrentNumeratorBits swapNumeratorBits
      have bound := Nat.le_max_left (nB + swapCoefficientBits k denBits pB nB (k- 1)) ((denBits-1) + swapCoefficientBits k denBits pB nB k)
      omega))
  have secondWidth : (B*b).natAbs ≤ 2^swapCurrentNumeratorBits k denBits pB nB :=
    product2.trans (Nat.pow_le_pow_right (by decide) (by
      unfold swapCurrentNumeratorBits swapNumeratorBits
      have bound := Nat.le_max_right (nB + swapCoefficientBits k denBits pB nB (k- 1)) ((denBits-1) + swapCoefficientBits k denBits pB nB k)
      omega))
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .mulNext state n k i d a nB (swapCoefficientBits k denBits pB nB (k- 1)) (by simp [IsMul]) hk hi pc
      control ptr dStored aStored dWidth aBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have B1 : StoresInt s1 (workSlot 274) B :=
    result1.effect.frame _ (by decide) (by simp [destination]) BStored
  have b1 : StoresInt s1 (workSlot (64+8*i+k)) b :=
    result1.effect.frame _ (by omega) (by simp [destination]; omega) bStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .mulCoefficientCurrent s1 n k i B b (denBits-1) (swapCoefficientBits k denBits pB nB k) (by simp [IsMul]) hk hi
      result1.pc (control.after result1.effect.main) (ptr.after result1.effect.main) B1 b1 BBound bBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect12 := result1.effect.trans result2.effect
  have first2 : StoresInt s2 (workSlot 256) (d*a) :=
    result2.effect.frame _ (by decide) (by simp [destination]) result1.stored
  refine ⟨s2,t1+t2,c1+c2,run1.thenDo run2,
    by unfold swapLaterCurrentBudget swapProductBudget; omega,result2.pc,control.after effect12.main,ptr.after effect12.main,first2,
    result2.stored,firstBound,secondWidth,?_⟩
  simpa [destination] using effect12

end HermiteSVP.RiscvCandidate.MainSwapLater
