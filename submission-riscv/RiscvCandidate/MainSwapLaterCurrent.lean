import RiscvCandidate.MainSwapLaterCalls

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem run_current (state : State) (n k i : Nat) (d a B b den : Int)
    (hk : k<8) (hi : i<8) (pc : state.pc=BitVec.ofNat 64 (4096+4*451))
    (control : MainSwapRows.Control state n k i)
    (dStored : StoresInt state (workSlot (192+(k+1))) d)
    (aStored : StoresInt state (workSlot 276) a)
    (BStored : StoresInt state (workSlot 274) B)
    (bStored : StoresInt state (workSlot 275) b)
    (denStored : StoresInt state (workSlot 273) den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (dBound : d.natAbs≤2^304) (aBound : a.natAbs≤2^610)
    (BBound : B.natAbs≤2^610) (bBound : b.natAbs≤2^610)
    (denBound : den.natAbs≤2^304) (positive : 0<den) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles≤112979673 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*469) ∧ MainSwapRows.Control finish n k i ∧
      StoresInt finish (workSlot 259) ((d*a-B*b)/den) ∧
      WorkEffect state finish [256,257,258,259,280,281] := by
  have product1 := mul_abs_pow_bound d a 304 610 dBound aBound
  have product2 := mul_abs_pow_bound B b 610 610 BBound bBound
  have numerator := (swap_numerator_bound d a B b dBound aBound BBound bBound).2
  have firstBound : (d*a).natAbs≤2^5506 :=
    product1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have secondBound : (B*b).natAbs≤2^5506 :=
    product2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .mulNext state n k i d a 304 610 (by simp [IsMul]) hk hi pc
      control dStored aStored dBound aBound (by decide)
  have B1 : StoresInt s1 (workSlot 274) B :=
    result1.effect.frame _ (by decide) (by simp [destination]) BStored
  have b1 : StoresInt s1 (workSlot 275) b :=
    result1.effect.frame _ (by decide) (by simp [destination]) bStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .mulCoefficientCurrent s1 n k i B b 610 610 (by simp [IsMul]) hk hi
      result1.pc (control.after result1.effect.main) B1 b1 BBound bBound (by decide)
  have effect12 := result1.effect.trans result2.effect
  have first2 : StoresInt s2 (workSlot 256) (d*a) :=
    result2.effect.frame _ (by decide) (by simp [destination]) result1.stored
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_addCall .difference s2 n k i (d*a) (B*b) (by simp) hk hi result2.pc
      (control.after effect12.main) first2 result2.stored firstBound secondBound
  have effect123 := effect12.trans result3.effect
  have den3 : StoresInt s3 (workSlot 273) den :=
    effect123.frame _ (by decide) (by simp [destination]) denStored
  have one3 : StoresInt s3 (workSlot 282) 1 :=
    effect123.frame _ (by decide) (by simp [destination]) oneStored
  have num3 : StoresInt s3 (workSlot 258) (d*a-B*b) := by simpa [destination] using result3.stored
  obtain ⟨s4,t4,run4,budget4,pc4,result4,effect4⟩ :=
    run_divCall .divideCurrent s3 n k i (d*a-B*b) den (by simp [IsDivision]) hk hi
      result3.pc (control.after effect123.main) num3 den3 one3
      (numerator.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (denBound.trans (Nat.pow_le_pow_right (by decide) (by omega))) positive
  have effect := effect123.trans effect4
  refine ⟨s4,t1+t2+t3+t4,c1+c2+t3+t4,((run1.thenDo run2).thenDo run3).thenDo run4,
    by omega,pc4,control.after effect.main,result4,?_⟩
  simpa [destination] using effect

end HermiteSVP.RiscvCandidate.MainSwapLater
