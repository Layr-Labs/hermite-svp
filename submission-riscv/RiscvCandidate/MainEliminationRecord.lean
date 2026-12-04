import RiscvCandidate.MainEliminationColumn

/-! Record a positive pivot and the whole coefficient column it determines. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

def currentMatrix {n : Nat} (basis : Hex.Matrix Int n n) (k : Nat) : Hex.Matrix Int n n :=
  (Hex.Matrix.noPivotLoop k (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix

def currentValues {n : Nat} (basis : Hex.Matrix Int n n) (k : Nat) : Fin n → Fin n → Int :=
  fun i j => ((currentMatrix basis k).getRow i).get j

theorem nativeDet_zero {n : Nat} (basis : Hex.Matrix Int n n) :
    (LLLState.ofBasis basis).d.get ⟨0,by omega⟩ = 1 := by
  rw [(HexLLLTheory.LLLState.ofBasis_valid basis).d_eq]
  exact GramSchmidt.Int.gramDet_zero basis

theorem nativeDet_pivot {n : Nat} (basis : Hex.Matrix Int n n)
    (independent : basis.independent) (k : Fin n) :
    currentValues basis k.val k k =
      ((LLLState.ofBasis basis).d.get ⟨k.val+1,by omega⟩ : Int) := by
  change (currentMatrix basis k.val)[k][k] = _
  rw [currentMatrix,elimination_column_eq basis independent k k (Nat.le_refl _)]
  change GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs basis) k k = _
  rw [GramSchmidt.Int.scaledCoeffs_diag basis k.val k.isLt,
    (HexLLLTheory.LLLState.ofBasis_valid basis).d_eq]
  rfl

structure RecordedColumns {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (count : Nat) : Prop where
  coefficients : ∀ i j : Fin n, j.val < count → j.val ≤ i.val →
    StoresInt state (coefficientSlot i.val j.val) (((LLLState.ofBasis basis).ν.getRow i).get j)
  determinants : ∀ i : Fin (n+1), i.val ≤ count →
    StoresInt state (determinantSlot i.val) ((LLLState.ofBasis basis).d.get i)

def recordWrites (n k : Nat) : List Nat := (192+(k+1)) :: columnWrites n k k

theorem mem_recordWrites (n k index : Nat) :
    index ∈ recordWrites n k ↔ index=192+(k+1) ∨
      ∃ i, i < n ∧ k ≤ i ∧ index=64+8*i+k := by
  simp only [recordWrites,List.mem_cons,mem_columnWrites]

theorem run_record {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (k : Nat) (nle : n≤8) (hk : k<n) (independent : basis.independent)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (pc : state.pc = BitVec.ofNat 64 (4096+4*82))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (pivot : state.getReg .x19 = BitVec.ofNat 64 k)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (stored : EliminationStored state basis k) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤(copyCallBudget (cellOperandBits k) + 18) + (copyCallBudget (cellOperandBits k) + 15)*(n-k) ∧
      finish.pc = BitVec.ofNat 64 (4096+4*113) ∧
      finish.getReg .x20 = BitVec.ofNat 64 n ∧
      BasisStored finish basis ∧ GramStored finish (currentMatrix basis k) ∧
      RecordedColumns finish basis (k+1) ∧
      LoopEffect state finish [.x20] (recordWrites n k) := by
  let value := currentValues basis k ⟨k,hk⟩ ⟨k,hk⟩
  have positive : 0<value := elimination_pivot_positive basis independent ⟨k,hk⟩
  obtain ⟨s0,t0,run0,budget0,pc0,i0,e0,frame0⟩ :=
    run_pivot state k value (by omega) pc pivot sp (stored.gram ⟨k,hk⟩ ⟨k,hk⟩) positive
      (cellOperandBits k) (elimination_trailing_bound nle basis fits independent k hk ⟨k,hk⟩ ⟨k,hk⟩
        (Nat.le_refl _) (Nat.le_refl _))
  have source : ∀ i : Fin n, StoresInt s0 (gramSlot i.val k)
      (currentValues basis k i ⟨k,hk⟩) := by
    intro i
    rw [gramSlot_work]
    apply frame0.frame _ (by have hi:=i.isLt; omega)
    · simp only [List.mem_singleton]; have hi:=i.isLt; omega
    · simpa only [gramSlot_work,currentValues,currentMatrix] using stored.gram i ⟨k,hk⟩
  obtain ⟨finish,t1,run1,budget1,pc1,i1,column,frame1⟩ :=
    run_column s0 k (fun i => currentValues basis k i ⟨k,hk⟩) nle hk pc0
      ((frame0.main .x18 (by simp [MainRegister]) (by decide)).trans dimension)
      ((frame0.main .x19 (by simp [MainRegister]) (by decide)).trans pivot) i0
      ((frame0.main .x2 (by simp [MainRegister]) (by decide)).trans sp) source
      (cellOperandBits k) (fun i hi => elimination_trailing_bound nle basis fits independent k hk i ⟨k,hk⟩
        hi (Nat.le_refl _))
  have effect : LoopEffect state finish [.x20] (recordWrites n k) := by
    apply (frame0.trans frame1).weaken
    · intro reg member; simpa using member
    · intro index member; simpa [recordWrites] using member
  have gram : GramStored finish (currentMatrix basis k) := by
    intro i j
    rw [gramSlot_work]
    apply effect.frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega)
    · rw [mem_recordWrites]
      rintro (equal | ⟨row,hr,after,equal⟩) <;>
        have hi:=i.isLt <;> have hj:=j.isLt <;> omega
    · simpa only [gramSlot_work,currentMatrix] using stored.gram i j
  refine ⟨finish,t0+t1,run0.thenDo run1,by omega,pc1,i1,?_,gram,?_,effect⟩
  · intro i j
    rw [basisSlot_work]
    apply effect.frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega)
    · rw [mem_recordWrites]
      rintro (equal | ⟨row,hr,after,equal⟩) <;>
        have hi:=i.isLt <;> have hj:=j.isLt <;> omega
    · simpa only [basisSlot_work] using stored.basis_mem i j
  · constructor
    · intro i j before below
      by_cases same : j.val=k
      · have jf : j = ⟨k,hk⟩ := Fin.ext same
        subst j
        have entry := column i (by omega)
        have equal := elimination_column_eq basis independent ⟨k,hk⟩ i (by omega)
        change currentValues basis k i ⟨k,hk⟩ = _ at equal
        rwa [equal] at entry
      · have prior : j.val<k := by omega
        rw [coefficientSlot_work]
        apply effect.frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega)
        · rw [mem_recordWrites]
          rintro (equal | ⟨row,hr,after,equal⟩) <;>
            have hi:=i.isLt <;> have hj:=j.isLt <;> omega
        · simpa only [coefficientSlot_work] using stored.coefficients i j prior below
    · intro i before
      by_cases same : i.val=k+1
      · have sameFin : i=⟨k+1,Nat.succ_lt_succ hk⟩ := Fin.ext same
        subst i
        have pivotStored : StoresInt finish (workSlot (192+(k+1))) value := by
          apply frame1.frame _ (by omega)
          · rw [mem_columnWrites]
            rintro ⟨row,hi,after,equal⟩
            omega
          · simpa only [determinantSlot_work] using e0
        rw [determinantSlot_work]
        rwa [show value = ((LLLState.ofBasis basis).d.get ⟨k+1,by omega⟩ : Int) from
          nativeDet_pivot basis independent ⟨k,hk⟩] at pivotStored
      · rw [determinantSlot_work]
        apply effect.frame _ (by have hi:=i.isLt; omega)
        · rw [mem_recordWrites]
          rintro (equal | ⟨row,hr,after,equal⟩) <;>
            have hi:=i.isLt <;> omega
        · simpa only [determinantSlot_work] using stored.determinants i (by omega)

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
