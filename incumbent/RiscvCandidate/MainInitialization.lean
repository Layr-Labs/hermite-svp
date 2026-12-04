import RiscvCandidate.MainEliminationLoop
import RiscvCandidate.ShadowIn
import RiscvCandidate.SquareInit
import RiscvCandidate.GramSchmidtCap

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
      cycles ≤ 297641 + 751 + 1470 ∧ finish.pc = BitVec.ofNat 64 (4096+4*172) ∧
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
  have keep3 (reg : Reg) (h : reg = .x18 ∨ reg = .x19 ∨ reg = .x2) : final.getReg reg = finish.getReg reg := by
    rcases h with rfl | rfl | rfl <;> exact regs3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  let native := LLLState.ofBasis (hexBasis basis)
  let d : Nat → Int := fun i => if h : i < n + 1 then (native.d.get ⟨i,h⟩ : Int) else 0
  have dets : ∀ i, i < n → StoresInt final (workSlot (192+i)) (d i) := by
    intro i hi
    have entry := nativeC.determinants ⟨i, by omega⟩
    rw [determinantSlot_work] at entry
    have e : d i = (native.d.get ⟨i, by omega⟩ : Int) := by simp only [d, dif_pos (show i < n+1 by omega)]
    rw [e]
    exact entry.frame (frame3 _ (by omega) (by omega))
  have bounds : ∀ i, i < n → (d i).natAbs ≤ 2^(35*i) := by
    intro i hi
    have e : d i = (native.d.get ⟨i, by omega⟩ : Int) := by simp only [d, dif_pos (show i < n+1 by omega)]
    rw [e]
    have b : native.d.get ⟨i, by omega⟩ ≤ 2 ^ (35 * i) := by
      change (LLLState.ofBasis (hexBasis basis)).d.get ⟨i, by omega⟩ ≤ _
      rw [(HexLLLTheory.LLLState.ofBasis_valid (hexBasis basis)).d_eq]
      exact native_gramDet_hadamard input.2.1 (hexBasis basis) (hexBasis_fits basis input.2.2.2)
        (hexBasis_independent basis input.2.2.1) i (by omega)
    simpa using b
  obtain ⟨last,t4,c4,run4,budget4,pc4,squares4,frame4,regs4⟩ :=
    SquareInit.run_squareInit final n d (by have := input.1; omega) input.2.1 pc3
      ((keep3 .x18 (by simp)).trans dimension2) ((keep3 .x2 (by simp)).trans sp2) dets bounds
  have keep4 (reg : Reg) (h : reg = .x18 ∨ reg = .x19 ∨ reg = .x2 ∨ reg = .x23) :
      last.getReg reg = final.getReg reg := by
    rcases h with rfl | rfl | rfl | rfl <;> exact regs4 _ (by simp [MainRegister]) (by decide)
  have frame34 (index : Nat) (lo : 64 ≤ index) (hi : index < 288) (side : index < 210 ∨ 218 ≤ index) :
      SlotMemoryEq finish last (workSlot index) :=
    fun off ho => (frame4 index hi side off ho).trans (frame3 index lo hi off ho)
  refine ⟨last,t0+t1+t2+t3+t4,c0+t1+c2+ShadowIn.shadowInCycles n+c4,
    (((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4,?_,
    pc4,((keep4 .x18 (by simp)).trans (keep3 .x18 (by simp))).trans dimension2,
    ((keep4 .x19 (by simp)).trans (keep3 .x19 (by simp))).trans index2,(keep4 .x23 (by simp)).trans fuel3,
    ((keep4 .x2 (by simp)).trans (keep3 .x2 (by simp))).trans sp2,?_,?_⟩
  · have elims := Elimination.eliminationCycleBudget_le input.2.1
    have conv : ShadowIn.shadowInCycles n ≤ 751 := by
      unfold ShadowIn.shadowInCycles
      have : (5 + 11 * n) * n ≤ 93 * 8 := Nat.mul_le_mul (by omega) nle
      omega
    have sq : SquareInit.squareInitBudget n ≤ 1470 := (SquareInit.squareInitBudget_le nle).trans (by decide)
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · intro i j
      have h := shadow3 i.val j.val i.isLt j.isLt
      have hi : 8 * i.val + j.val < 64 := by have := i.isLt; have := j.isLt; omega
      simp only [B, i.isLt, j.isLt, and_self, dif_pos] at h
      rw [basisSlot_work, shadow_of_frame (frame4 _ (by omega) (Or.inl (by omega)))]
      exact h
    · intro i j lower
      have entry := nativeC.coefficients i j lower
      rw [coefficientSlot_work] at entry ⊢
      exact entry.frame (frame34 _ (by omega) (by have := i.isLt; have := j.isLt; omega)
        (by have := i.isLt; have := j.isLt; omega))
    · intro i
      have entry := nativeC.determinants i
      rw [determinantSlot_work] at entry ⊢
      exact entry.frame (frame34 _ (by omega) (by have := i.isLt; omega) (Or.inl (by have := i.isLt; omega)))
    · intro i
      have h := squares4 i.val i.isLt
      have e : d i.val = (native.d.get ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Int) := by
        simp only [d, dif_pos (Nat.lt_succ_of_lt i.isLt)]
      rw [e] at h
      show StoresInt last (workSlot (210+i.val)) _
      exact h
  · intro index
    have constant := constants2 index
    rw [temporarySlot_work] at constant ⊢
    exact constant.frame (frame34 _ (by omega) (by have := index.isLt; omega) (by have := index.isLt; omega))

end HermiteSVP.RiscvCandidate.MainExecution
