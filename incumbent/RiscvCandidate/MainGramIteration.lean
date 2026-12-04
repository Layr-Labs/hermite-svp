import RiscvCandidate.MainGramTail
import RiscvCandidate.MainWorkspace

/-! One complete Gram entry plus its row/column control and workspace frame. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def GramControl (state : State) (n count : Nat) : Prop :=
  state.getReg .x18 = BitVec.ofNat 64 n ∧
  state.pc = BitVec.ofNat 64 (4096 + 4 * if count < n*n then 43 else 78) ∧
  (count < n*n →
    state.getReg .x19 = BitVec.ofNat 64 (count/n) ∧ state.getReg .x20 = BitVec.ofNat 64 (count%n))

def gramIterationEnd (state : State) (n count : Nat) : State :=
  gramTailEnd (gramCellEnd state n) (decide (count%n+1<n)) (decide (count/n+1<n))

theorem run_gramIteration {n : Nat} (state : State) (basis : Basis n) (count : Nat)
    (hn : 0 < n) (nle : n ≤ 8) (before : count < n*n)
    (control : GramControl state n count)
    (words : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i))
    (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles, Runs Program.image state (gramIterationEnd state n count) steps cycles ∧
      cycles ≤ 232 ∧ GramControl (gramIterationEnd state n count) n (count+1) ∧
      StoresInt (gramIterationEnd state n count) (gramSlot (count/n) (count%n))
        (gramPartial basis ⟨count/n,Nat.div_lt_of_lt_mul before⟩ ⟨count%n,Nat.mod_lt count hn⟩ n) ∧
      (gramIterationEnd state n count).getReg .x2 = state.getReg .x2 ∧
      (∀ index < 288, index ≠ 128 + 8 * (count/n) + count%n →
        SlotMemoryEq state (gramIterationEnd state n count) (workSlot index)) := by
  have rowBound : count/n < n := Nat.div_lt_of_lt_mul before
  have colBound : count%n < n := Nat.mod_lt count hn
  have pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 43) := by
    simpa [before] using control.2.1
  have rowReg := (control.2.2 before).1
  have colReg := (control.2.2 before).2
  obtain ⟨steps, cycles, cellRun, budget, cellPC, stored, registers, memory⟩ :=
    run_gramCell state basis ⟨count/n,rowBound⟩ ⟨count%n,colBound⟩ hn nle pc control.1 rowReg colReg words fits
  have nextDim := (registers .x18 (by simp)).trans control.1
  have nextRow := (registers .x19 (by simp)).trans rowReg
  have nextCol := (registers .x20 (by simp)).trans colReg
  have tailRun := run_gramTail (gramCellEnd state n) n (count/n) (count%n) _ _
    cellPC nextDim nextRow nextCol nle rowBound colBound rfl rfl
  have tailFields := gramTailEnd_fields (gramCellEnd state n) n (count/n) (count%n) _ _
    cellPC nextDim nextRow nextCol nle rowBound colBound rfl rfl
  have tailBudget : (gramTailInstructions (decide (count%n+1<n)) (decide (count/n+1<n))).length ≤ 5 := by
    unfold gramTailInstructions
    split_ifs <;> simp
  have indices := inputIndex_next n count hn before
  refine ⟨_, _, cellRun.thenDo tailRun, by omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨(tailFields.2.2.2.2 .x18 (by decide) (by decide)).trans nextDim, ?_, ?_⟩
    · rw [gramIterationEnd, tailFields.1]
      congr 2
      simp only [Bool.or_eq_true, decide_eq_true_eq, indices.2.2]
    · intro after
      constructor
      · rw [gramIterationEnd, tailFields.2.1, indices.1]
        simp only [decide_eq_true_eq]
      · rw [gramIterationEnd, tailFields.2.2.1, indices.2.1]
        by_cases more : count%n+1<n
        · simp [more]
        · have rows : count/n+1<n := (indices.2.2.mpr after).resolve_left more
          simp [more,rows]
  · exact stored.frame (fun offset inside => tailFields.2.2.2.1 _)
  · exact (tailFields.2.2.2.2 .x2 (by decide) (by decide)).trans (registers .x2 (by simp))
  · intro index inside different offset within
    rw [gramIterationEnd, tailFields.2.2.2.1]
    apply memory
    intro targetOffset targetWithin
    rw [gramSlot_work]
    have targetBound : 128 + 8*(count/n) + count%n < 288 := by omega
    exact wordAddress_separate (workSlot_safe index inside) (workSlot_safe _ targetBound)
      (workSlot_disjoint index _ inside targetBound different) offset targetOffset within targetWithin

attribute [irreducible] gramIterationEnd

end HermiteSVP.RiscvCandidate.MainExecution
