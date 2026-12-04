import RiscvCandidate.MainEliminationPivot
import RiscvCandidate.MainEliminationControl

/-! Copy a complete live elimination column into the native LLL coefficient array. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

def columnWrites (n k first : Nat) : List Nat :=
  ((List.range n).filter (fun i => first ≤ i)).map (fun i => 64 + 8*i + k)

theorem mem_columnWrites (n k first index : Nat) :
    index ∈ columnWrites n k first ↔ ∃ i, i < n ∧ first ≤ i ∧ index = 64+8*i+k := by
  simp only [columnWrites, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨inside, after⟩, equal⟩
    exact ⟨i, inside, after, equal.symm⟩
  · rintro ⟨i, inside, after, equal⟩
    exact ⟨i, ⟨inside,after⟩, equal.symm⟩

theorem run_columnSuffix {n : Nat} (k remaining : Nat) (values : Fin n → Int)
    (nle : n ≤ 8) (hk : k < n) (V : Nat) (bound : ∀ i : Fin n, k ≤ i.val → (values i).natAbs ≤ 2^V) :
    ∀ (state : State) (first : Nat), first + remaining = n → k ≤ first →
      state.pc = BitVec.ofNat 64 (4096 + 4 * if first < n then 100 else 113) →
      state.getReg .x18 = BitVec.ofNat 64 n →
      state.getReg .x19 = BitVec.ofNat 64 k →
      state.getReg .x20 = BitVec.ofNat 64 first →
      state.getReg .x2 = BitVec.ofNat 64 Program.stackTop →
      (∀ i : Fin n, StoresInt state (gramSlot i.val k) (values i)) →
      ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ (copyCallBudget V + 15)*remaining ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 113) ∧ finish.getReg .x20 = BitVec.ofNat 64 n ∧
        (∀ i : Fin n, first ≤ i.val → StoresInt finish (coefficientSlot i.val k) (values i)) ∧
        LoopEffect state finish [.x20] (columnWrites n k first) := by
  induction remaining with
  | zero =>
    intro state first total after pc dimension kreg ireg sp column
    have last : first = n := by omega
    refine ⟨state, 0, Runs.zero _ _, by omega, ?_, ?_, ?_, ?_⟩
    · simpa [last] using pc
    · simpa [last] using ireg
    · intro i outside; have hi := i.isLt; omega
    · exact (LoopEffect.refl state).weaken (by simp) (by simp)
  | succ remaining induction =>
    intro state first total after pc dimension kreg ireg sp column
    have inside : first < n := by omega
    have currentPC : state.pc = BitVec.ofNat 64 (4096+4*100) := by
      simpa [inside] using pc
    have currentStored : StoresInt state (workSlot (128+8*first+k)) (values ⟨first,inside⟩) := by
      simpa only [gramSlot_work] using column ⟨first,inside⟩
    obtain ⟨copied, copySteps, copyRun, copyBudget, copyResult⟩ :=
      run_copyStage .coefficient state k first (state.getReg .x21).toNat
        (64+8*first+k) (128+8*first+k) (values ⟨first,inside⟩)
        rfl (by decide) currentPC kreg ireg (by simp)
        (by exact coefficientSlot_work first k) (by exact gramSlot_work first k)
        currentStored (by omega) (by omega) (by omega) V (bound ⟨first,inside⟩ after) sp
    have copyDim := (copyResult.effect.main .x18 (by simp [MainRegister])).trans dimension
    have copyK := (copyResult.effect.main .x19 (by simp [MainRegister])).trans kreg
    have copyI := (copyResult.effect.main .x20 (by simp [MainRegister])).trans ireg
    have copySP := (copyResult.effect.main .x2 (by simp [MainRegister])).trans sp
    have tailRun := run_tail .coefficient copied copyResult.pc
    have tailFields := tailEnd_fields .coefficient copied n first nle (by omega)
      copyResult.pc copyDim copyI
    have nextDim := (tailFields.2.2.main .x18 (by simp [MainRegister]) (by decide)).trans copyDim
    have nextK := (tailFields.2.2.main .x19 (by simp [MainRegister]) (by decide)).trans copyK
    have nextSP := (tailFields.2.2.main .x2 (by simp [MainRegister]) (by decide)).trans copySP
    have prefixEffect : LoopEffect state (tailEnd .coefficient copied) [.x20] [64+8*first+k] := by
      simpa [counter] using copyResult.effect.loop.trans tailFields.2.2
    have nextColumn : ∀ i : Fin n,
        StoresInt (tailEnd .coefficient copied) (gramSlot i.val k) (values i) := by
      intro i
      rw [gramSlot_work]
      apply prefixEffect.frame _ (by have hi := i.isLt; omega)
      · simp only [List.mem_singleton]
        have hi := i.isLt; omega
      · simpa only [gramSlot_work] using column i
    obtain ⟨finish, laterSteps, laterRun, laterBudget, finishPC, finishI, laterStored, laterEffect⟩ :=
      induction (tailEnd .coefficient copied) (first+1) (by omega) (by omega)
        tailFields.1 nextDim nextK tailFields.2.1 nextSP nextColumn
    refine ⟨finish, copySteps + 2 + laterSteps, (copyRun.thenDo tailRun).thenDo laterRun,
      by rw [Nat.mul_succ]; omega, finishPC, finishI, ?_, ?_⟩
    · intro i inSuffix
      by_cases current : i.val = first
      · have same : i = ⟨first,inside⟩ := Fin.ext current
        subst i
        rw [coefficientSlot_work]
        apply laterEffect.frame _ (by omega)
        · rw [mem_columnWrites]
          rintro ⟨j, jBound, jAfter, equal⟩
          omega
        · exact copyResult.stored.frame (tailFields.2.2.memory _ (by omega) (by simp))
      · exact laterStored i (by omega)
    · apply (prefixEffect.trans laterEffect).weaken
      · intro reg member; simpa using member
      · intro index member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with equal | suffix
        · subst index
          exact (mem_columnWrites n k first _).mpr ⟨first,inside,Nat.le_refl _,rfl⟩
        · rcases (mem_columnWrites n k (first+1) index).mp suffix with ⟨i, hi, afterI, equal⟩
          exact (mem_columnWrites n k first index).mpr ⟨i,hi,by omega,equal⟩

theorem run_column {n : Nat} (state : State) (k : Nat) (values : Fin n → Int)
    (nle : n ≤ 8) (hk : k < n)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*100))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (kreg : state.getReg .x19 = BitVec.ofNat 64 k)
    (ireg : state.getReg .x20 = BitVec.ofNat 64 k)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (column : ∀ i : Fin n, StoresInt state (gramSlot i.val k) (values i))
    (V : Nat) (bound : ∀ i : Fin n, k ≤ i.val → (values i).natAbs ≤ 2^V) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ (copyCallBudget V + 15)*(n-k) ∧
      finish.pc = BitVec.ofNat 64 (4096+4*113) ∧ finish.getReg .x20 = BitVec.ofNat 64 n ∧
      (∀ i : Fin n, k ≤ i.val → StoresInt finish (coefficientSlot i.val k) (values i)) ∧
      LoopEffect state finish [.x20] (columnWrites n k k) := by
  obtain ⟨finish, steps, run, budget, result⟩ :=
    run_columnSuffix k (n-k) values nle hk V bound state k (by omega) (Nat.le_refl _)
      (by simpa [hk] using pc) dimension kreg ireg sp column
  exact ⟨finish,steps,run,budget,result⟩

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
