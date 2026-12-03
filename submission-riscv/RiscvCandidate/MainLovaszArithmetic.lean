import RiscvCandidate.MainLovaszNumerator

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Three concrete multiplication calls and one addition compute the numerator
`N = d_{k+1}·d_{k-1} + ν²` (slot 278) and `d_k²` (slot 256); the jump at 317 skips the
former `N·96` call. Execution stops at instruction 329, which enters the fused test block. -/
theorem run_arithmeticBits (state : State) (k : Nat) (next previous coefficient pivot : Int)
    (nB pB cB dB sB : Nat)
    (positive : 0 < k) (bound : k < 8) (control : Control state k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 293))
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (coefficientStored : StoresInt state (workSlot (64+8*k+(k-1))) coefficient)
    (pivotStored : StoresInt state (workSlot (192+k)) pivot)
    (nextBound : next.natAbs ≤ 2^nB) (previousBound : previous.natAbs ≤ 2^pB)
    (coefficientBound : coefficient.natAbs ≤ 2^cB) (pivotBound : pivot.natAbs ≤ 2^dB)
    (productBound : (next*previous).natAbs ≤ 2^sB) (squareBound : (coefficient*coefficient).natAbs ≤ 2^sB)
    (nCap : nB ≤ 300) (pCap : pB ≤ 300) (cCap : cB ≤ 300) (dCap : dB ≤ 300) (sCap : sB ≤ 7000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ lovaszMulBudget nB pB + lovaszMulBudget cB cB +
        (addSubCallBudget sB + 4) + 1 + lovaszMulBudget dB dB ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 329) ∧ Control finish k ∧
      StoresInt finish (workSlot 278) (next*previous + coefficient*coefficient) ∧
      StoresInt finish (workSlot 256) (pivot*pivot) ∧
      WorkEffect state finish [256,257,278,256] := by
  have coefficientIndex : 64+8*k+(k-1) < 288 := by omega
  have pivotIndex : 192+k < 288 := by omega
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .adjacent state k next previous nB pB (by simp [IsMul]) bound
      pc control nextStored previousStored nextBound previousBound (by omega)
  have coefficient1 : StoresInt s1 (workSlot (64+8*k+(k-1))) coefficient :=
    result1.effect.frame _ coefficientIndex (by simp [destination]; omega) coefficientStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .coefficientSquare s1 k coefficient coefficient cB cB (by simp [IsMul]) bound
      result1.pc (control.after result1.effect.main) coefficient1 coefficient1
      coefficientBound coefficientBound (by omega)
  have effect12 := result1.effect.trans result2.effect
  have product2 : StoresInt s2 (workSlot 256) (next*previous) :=
    result2.effect.frame 256 (by decide) (by simp [destination]) result1.stored
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_sumCallBits s2 k (next*previous) (coefficient*coefficient) sB bound
      result2.pc (control.after effect12.main) product2 result2.stored
      productBound squareBound sCap
  have effect123 := effect12.trans result3.effect
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 317) := by rw [result3.pc]; rfl
  have runJ := ExactDiv.run_jal0 s3 317 (16 : BitVec 21) pc3 (by decide) rfl
  set sJ := execInstrBr s3 (.JAL .x0 (16 : BitVec 21))
  have pcJ : sJ.pc = BitVec.ofNat 64 (4096 + 4 * 321) := by
    simp [sJ, execInstrBr, MachineState.setPC, pc3, signExtend21]
  have effectJ : WorkEffect s3 sJ [] :=
    WorkEffect.of_memory (fun reg _ => ExactDiv.jal0_regs s3 _ reg) (fun a => ExactDiv.jal0_mem s3 _ a)
  have effect123J := effect123.trans effectJ
  have pivot4 : StoresInt sJ (workSlot (192+k)) pivot :=
    effect123J.frame _ pivotIndex (by simp [destination]; omega) pivotStored
  obtain ⟨s5,t5,c5,run5,budget5,result5⟩ :=
    run_mulCall .pivotSquare sJ k pivot pivot dB dB (by simp [IsMul]) bound
      pcJ (control.after effect123J.main) pivot4 pivot4 pivotBound pivotBound (by omega)
  have effect := effect123J.trans result5.effect
  change c1 ≤ lovaszMulBudget nB pB at budget1
  change c2 ≤ lovaszMulBudget cB cB at budget2
  change c5 ≤ lovaszMulBudget dB dB at budget5
  have sumFinal : StoresInt s5 (workSlot 278) (next*previous+coefficient*coefficient) :=
    (effectJ.trans result5.effect).frame 278 (by decide) (by simp [destination]) result3.stored
  refine ⟨s5,t1+t2+t3+1+t5,c1+c2+t3+1+c5,
    (((run1.thenDo run2).thenDo run3).thenDo runJ).thenDo run5,
    by omega,by rw [result5.pc]; rfl,control.after effect.main,
    sumFinal,result5.stored,?_⟩
  apply (WorkEffect.mono effect)
  intro x member
  simp [destination] at member ⊢
  omega

theorem run_arithmetic (state : State) (k : Nat) (next previous coefficient pivot : Int)
    (positive : 0 < k) (bound : k < 8) (control : Control state k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 293))
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (coefficientStored : StoresInt state (workSlot (64+8*k+(k-1))) coefficient)
    (pivotStored : StoresInt state (workSlot (192+k)) pivot)
    (nextBound : next.natAbs ≤ 2^(35*(k+1))) (previousBound : previous.natAbs ≤ 2^(35*(k-1)))
    (coefficientBound : coefficient.natAbs ≤ 2^(35*k-1)) (pivotBound : pivot.natAbs ≤ 2^(35*k)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ lovaszArithmeticBudget k ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 329) ∧ Control finish k ∧
      StoresInt finish (workSlot 278) (next*previous + coefficient*coefficient) ∧
      StoresInt finish (workSlot 256) (pivot*pivot) ∧
      WorkEffect state finish [256,257,278,256] ∧
      (next*previous + coefficient*coefficient).natAbs ≤ 2 ^ (lovaszProductBits k + 1) ∧
      (pivot*pivot).natAbs ≤ 2 ^ lovaszProductBits k := by
  have coefficientIndex : 64+8*k+(k-1) < 288 := by omega
  have pivotIndex : 192+k < 288 := by omega
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .adjacent state k next previous (35*(k+1)) (35*(k-1)) (by simp [IsMul]) bound
      pc control nextStored previousStored nextBound previousBound (by omega)
  have coefficient1 : StoresInt s1 (workSlot (64+8*k+(k-1))) coefficient :=
    result1.effect.frame _ coefficientIndex (by simp [destination]; omega) coefficientStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .coefficientSquare s1 k coefficient coefficient (35*k-1) (35*k-1) (by simp [IsMul]) bound
      result1.pc (control.after result1.effect.main) coefficient1 coefficient1
      coefficientBound coefficientBound (by omega)
  have effect12 := result1.effect.trans result2.effect
  have product2 : StoresInt s2 (workSlot 256) (next*previous) :=
    result2.effect.frame 256 (by decide) (by simp [destination]) result1.stored
  have adjacentWidth : 35*(k+1) + 35*(k-1) = lovaszProductBits k := by
    unfold lovaszProductBits
    omega
  have productBound := mul_abs_pow_bound next previous (35*(k+1)) (35*(k-1)) nextBound previousBound
  rw [adjacentWidth] at productBound
  have squareBound := mul_abs_pow_bound coefficient coefficient (35*k-1) (35*k-1) coefficientBound coefficientBound
  have squareWide : (coefficient*coefficient).natAbs ≤ 2^lovaszProductBits k :=
    squareBound.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
  have sumBound := add_abs_pow_bound (next*previous) (coefficient*coefficient) (lovaszProductBits k)
    productBound squareWide
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_sumCall s2 k (next*previous) (coefficient*coefficient) bound
      result2.pc (control.after effect12.main) product2 result2.stored
      productBound squareWide
  have effect123 := effect12.trans result3.effect
  -- the jump at 317 skips the former `N·96` call
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 317) := by rw [result3.pc]; rfl
  have runJ := ExactDiv.run_jal0 s3 317 (16 : BitVec 21) pc3 (by decide) rfl
  set sJ := execInstrBr s3 (.JAL .x0 (16 : BitVec 21))
  have pcJ : sJ.pc = BitVec.ofNat 64 (4096 + 4 * 321) := by
    simp [sJ, execInstrBr, MachineState.setPC, pc3, signExtend21]
  have effectJ : WorkEffect s3 sJ [] :=
    WorkEffect.of_memory (fun reg _ => ExactDiv.jal0_regs s3 _ reg) (fun a => ExactDiv.jal0_mem s3 _ a)
  have effect123J := effect123.trans effectJ
  have pivot4 : StoresInt sJ (workSlot (192+k)) pivot :=
    effect123J.frame _ pivotIndex (by simp [destination]; omega) pivotStored
  obtain ⟨s5,t5,c5,run5,budget5,result5⟩ :=
    run_mulCall .pivotSquare sJ k pivot pivot (35*k) (35*k) (by simp [IsMul]) bound
      pcJ (control.after effect123J.main) pivot4 pivot4 pivotBound pivotBound (by omega)
  have effect := effect123J.trans result5.effect
  have pivotWidth : 35*k+35*k = lovaszProductBits k := by unfold lovaszProductBits; omega
  have pivotSquareBound := mul_abs_pow_bound pivot pivot (35*k) (35*k) pivotBound pivotBound
  rw [pivotWidth] at pivotSquareBound
  change c1 ≤ lovaszMulBudget (35*(k+1)) (35*(k-1)) at budget1
  change c2 ≤ lovaszMulBudget (35*k-1) (35*k-1) at budget2
  change c5 ≤ lovaszMulBudget (35*k) (35*k) at budget5
  have sumFinal : StoresInt s5 (workSlot 278) (next*previous+coefficient*coefficient) :=
    (effectJ.trans result5.effect).frame 278 (by decide) (by simp [destination]) result3.stored
  refine ⟨s5,t1+t2+t3+1+t5,c1+c2+t3+1+c5,
    (((run1.thenDo run2).thenDo run3).thenDo runJ).thenDo run5,
    by unfold lovaszArithmeticBudget; omega,by rw [result5.pc]; rfl,control.after effect.main,
    sumFinal,result5.stored,?_,sumBound,pivotSquareBound⟩
  apply (WorkEffect.mono effect)
  intro x member
  simp [destination] at member ⊢
  omega

end HermiteSVP.RiscvCandidate.MainLovasz
