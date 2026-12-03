import RiscvCandidate.MainEliminationLoop
import RiscvCandidate.ShadowIn

/-! Exact execution from the serialized input to the first LLL iteration. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem hexBasis_fits {n : Nat} (basis : Basis n)
    (fits : EntriesFit riscvEntryBits basis) :
    EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv (hexBasis basis)) := by
  have equal : HexMatrixTheory.matrixEquiv (hexBasis basis)=basis.transpose :=
    HexMatrixTheory.matrixEquiv.apply_symm_apply basis.transpose
  rw [equal]
  intro i j
  exact fits j i

theorem run_initialization {n : Nat} (basis : Basis n) (input : RiscvInput basis)
    (notOne : n ≠ 1) :
    ∃ finish steps cycles, Runs Program.image (riscvInitial Program.image basis) finish steps cycles ∧
      cycles ≤ 638215 + 751 ∧ finish.pc = BitVec.ofNat 64 (4096+4*172) ∧
      finish.getReg .x18 = BitVec.ofNat 64 n ∧ finish.getReg .x19 = 1#64 ∧
      finish.getReg .x23 = BitVec.ofNat 64 28008 ∧
      finish.getReg .x2 = BitVec.ofNat 64 Program.stackTop ∧
      NativeStored finish (LLLState.ofBasis (hexBasis basis)) ∧ ProgramConstants finish := by
  obtain ⟨t0,c0,run0,budget0,pc0,sp0,dimension0,constants0,basis0,gram0⟩ :=
    run_initialGramEnd basis input notOne
  obtain ⟨s1,t1,run1,budget1,pc1,dimension1,pivot1,sp1,stored1,constants1,_effect1⟩ :=
    Elimination.run_begin (initialGramEnd basis) (hexBasis basis) input.2.1
      pc0 dimension0 sp0 basis0 gram0 constants0
  obtain ⟨finish,t2,c2,run2,budget2,fields⟩ :=
    Elimination.run_suffix (hexBasis basis) input.2.1
      (hexBasis_independent basis input.2.2.1) (hexBasis_fits basis input.2.2.2)
      n s1 0 (by omega) input.1 pc1 dimension1 pivot1 sp1 stored1 constants1
  obtain ⟨pc2,dimension2,index2,fuel2,sp2,nativeC,constants2⟩ := fields
  have nle : n ≤ 8 := input.2.1
  let B : Nat → Nat → Int := fun r c =>
    if h : r < n ∧ c < n then (((LLLState.ofBasis (hexBasis basis)).b.getRow ⟨r,h.1⟩).get ⟨c,h.2⟩) else 0
  have storedB : ∀ r c, r < n → c < n → StoresInt finish (workSlot (8 * r + c)) (B r c) := by
    intro r c hr hc
    have entry := nativeC.basis ⟨r,hr⟩ ⟨c,hc⟩
    simpa only [B, hr, hc, and_self, dif_pos, basisSlot_work] using entry
  have smallB : ∀ r c, r < n → c < n → (B r c).natAbs < 2 ^ 32 := by
    intro r c hr hc
    have fit := input.2.2.2 ⟨c,hc⟩ ⟨r,hr⟩
    have e : B r c = basis ⟨c,hc⟩ ⟨r,hr⟩ := by
      simp only [B, hr, hc, and_self, dif_pos]
      exact hexBasis_entry basis ⟨r,hr⟩ ⟨c,hc⟩
    rw [e]
    have : (2:Nat) ^ riscvEntryBits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  obtain ⟨final,t3,run3,pc3,fuel3,regs3,shadow3,frame3⟩ :=
    ShadowIn.run_shadowIn finish n B (by have := input.1; omega) input.2.1 pc2 dimension2 fuel2 storedB smallB
  have keep (reg : Reg) (h : reg = .x18 ∨ reg = .x19 ∨ reg = .x2) : final.getReg reg = finish.getReg reg := by
    rcases h with rfl | rfl | rfl <;> exact regs3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨final,t0+t1+t2+t3,c0+t1+c2+ShadowIn.shadowInCycles n,((run0.thenDo run1).thenDo run2).thenDo run3,?_,
    pc3,(keep .x18 (by simp)).trans dimension2,(keep .x19 (by simp)).trans index2,fuel3,
    (keep .x2 (by simp)).trans sp2,?_,?_⟩
  · have elims := Elimination.eliminationCycleBudget_le input.2.1
    have conv : ShadowIn.shadowInCycles n ≤ 751 := by
      unfold ShadowIn.shadowInCycles
      have : (5 + 11 * n) * n ≤ 93 * 8 := Nat.mul_le_mul (by omega) nle
      omega
    omega
  · refine ⟨?_,?_,?_⟩
    · intro i j
      have h := shadow3 i.val j.val i.isLt j.isLt
      simpa only [B, i.isLt, j.isLt, and_self, dif_pos, basisSlot_work] using h
    · intro i j lower
      have entry := nativeC.coefficients i j lower
      rw [coefficientSlot_work] at entry ⊢
      exact entry.frame (frame3 _ (by omega) (by have := i.isLt; have := j.isLt; omega))
    · intro i
      have entry := nativeC.determinants i
      rw [determinantSlot_work] at entry ⊢
      exact entry.frame (frame3 _ (by omega) (by have := i.isLt; omega))
  · intro index
    have constant := constants2 index
    rw [temporarySlot_work] at constant ⊢
    exact constant.frame (frame3 _ (by omega) (by have := index.isLt; omega))

end HermiteSVP.RiscvCandidate.MainExecution
