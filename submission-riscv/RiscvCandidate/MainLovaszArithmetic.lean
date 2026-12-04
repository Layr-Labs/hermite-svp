import RiscvCandidate.MainLovaszNumerator

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Two concrete multiplication calls and one addition compute the numerator
`N = d_{k+1}·d_{k-1} + ν²` (slot 278). Execution stops at instruction 317, which points
`x12` at the cached `d_k²` and enters the fused test block. -/
theorem run_arithmeticBits (state : State) (k : Nat) (next previous coefficient : Int)
    (nB pB cB sB : Nat)
    (positive : 0 < k) (bound : k < 8) (control : Control state k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 293))
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (coefficientStored : StoresInt state (workSlot (64+8*k+(k-1))) coefficient)
    (nextBound : next.natAbs ≤ 2^nB) (previousBound : previous.natAbs ≤ 2^pB)
    (coefficientBound : coefficient.natAbs ≤ 2^cB)
    (productBound : (next*previous).natAbs ≤ 2^sB) (squareBound : (coefficient*coefficient).natAbs ≤ 2^sB)
    (nCap : nB ≤ 300) (pCap : pB ≤ 300) (cCap : cB ≤ 300) (sCap : sB ≤ 7000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ lovaszMulBudget nB pB + lovaszMulBudget cB cB + (addSubCallBudget sB + 4) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 317) ∧ Control finish k ∧
      StoresInt finish (workSlot 278) (next*previous + coefficient*coefficient) ∧
      WorkEffect state finish [256,257,278] := by
  have coefficientIndex : 64+8*k+(k-1) < 288 := by omega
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
  change c1 ≤ lovaszMulBudget nB pB at budget1
  change c2 ≤ lovaszMulBudget cB cB at budget2
  refine ⟨s3,t1+t2+t3,c1+c2+t3,(run1.thenDo run2).thenDo run3,
    by omega,by rw [result3.pc]; rfl,control.after effect123.main,result3.stored,?_⟩
  apply (WorkEffect.mono effect123)
  intro x member
  simp [destination] at member ⊢
  omega

end HermiteSVP.RiscvCandidate.MainLovasz
