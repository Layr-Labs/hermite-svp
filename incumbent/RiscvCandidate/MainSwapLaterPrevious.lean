import RiscvCandidate.MainSwapLaterCalls

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_previousSum (state : State) (n k i : Nat) (d a B b : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (hk : k<8) (hi : i<8) (pc : state.pc=BitVec.ofNat 64 (4096+4*3683))
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i)
    (dStored : StoresInt state (workSlot (192+(k-1))) d)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (BStored : StoresInt state (workSlot 274) B)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (dWidth : d.natAbs ≤ 2 ^ pB) (aBound : a.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB k))
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (bBound : b.natAbs ≤ 2 ^ (swapCoefficientBits k denBits pB nB (k- 1)))
    :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles + ExactDiv.exactDivPreBudget denBits (swapCoefficientBits k denBits pB nB (k-1)) + 4 ≤ swapLaterPreviousBudget k denBits pB nB + 1 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*460) ∧ MainSwapRows.Control finish n k i ∧ Pointers finish k i ∧
      StoresInt finish (workSlot 258) (d*a+B*b) ∧
      WorkEffect state finish [256,257,258] := by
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
      control ptr dStored aStored dWidth aBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  let s1j := execInstrBr s1 (.JAL .x0 (BitVec.ofInt 21 (-12944)))
  have runJ : Runs Program.image s1 s1j 1 1 :=
    AddSubWide.run_jal s1 3687 _ (by simpa [returnIndex, callIndex, instructions] using result1.pc) (by decide) rfl
  have pcJ : s1j.pc = BitVec.ofNat 64 (4096+4*451) := by
    rw [AddSubWide.jal_pc, show s1.pc = BitVec.ofNat 64 (4096+4*3687) by
      simpa [returnIndex, callIndex, instructions] using result1.pc]; decide
  have effJ : WorkEffect s1 s1j [] := WorkEffect.of_memory
    (fun reg _ => AddSubWide.jal_regs s1 _ reg) (fun address => AddSubWide.jal_mem s1 _ address)
  have effect1 := result1.effect.trans effJ
  have B1 : StoresInt s1j (workSlot 274) B :=
    effect1.frame _ (by decide) (by simp [destination]) BStored
  have b1 : StoresInt s1j (workSlot (64+8*i+(k-1))) b :=
    effect1.frame _ (by omega) (by simp [destination]; omega) bStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .mulCoefficient s1j n k i B b (denBits-1) (swapCoefficientBits k denBits pB nB (k- 1)) (by simp [IsMul]) hk hi
      pcJ (control.after effect1.main) (ptr.after effect1.main) B1 b1 BBound bBound (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect12 := effect1.trans result2.effect
  have first2 : StoresInt s2 (workSlot 256) (d*a) :=
    result2.effect.frame _ (by decide) (by simp [destination])
      (effJ.frame _ (by decide) (by simp) result1.stored)
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_addCall .sum s2 n k i (d*a) (B*b) (swapPreviousNumeratorBits k denBits pB nB) (by simp) hk hi result2.pc
      (control.after effect12.main) (ptr.after effect12.main) first2 result2.stored firstBound secondWidth (by interval_cases k <;> simp [swapPreviousNumeratorBits,swapCurrentNumeratorBits,swapNumeratorBits,swapCoefficientBits,swapDetBits,gramDetBits] at denBitsCap pBcap nBcap ⊢ <;> omega)
  have effect123 := effect12.trans result3.effect
  have num3 : StoresInt s3 (workSlot 258) (d*a+B*b) := by simpa [destination] using result3.stored
  refine ⟨s3,t1+1+t2+t3,c1+1+c2+t3,((run1.thenDo runJ).thenDo run2).thenDo run3,
    by unfold swapLaterPreviousBudget swapProductBudget; omega,result3.pc,control.after effect123.main,ptr.after effect123.main,num3,?_⟩
  simpa [destination] using effect123

end HermiteSVP.RiscvCandidate.MainSwapLater
