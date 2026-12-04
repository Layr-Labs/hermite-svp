import RiscvCandidate.MainGramDot

/-! The complete initial Gram dot-product loop, with an exact partial-sum invariant. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramTerm {n : Nat} (basis : Basis n) (row col : Fin n) (index : Nat) : Int :=
  if h : index < n then basis ⟨index,h⟩ row * basis ⟨index,h⟩ col else 0
def gramPartial {n : Nat} (basis : Basis n) (row col : Fin n) (count : Nat) : Int :=
  ∑ index ∈ Finset.range count, gramTerm basis row col index

theorem gramPartial_zero {n : Nat} (basis : Basis n) (row col : Fin n) :
    gramPartial basis row col 0 = 0 := by simp [gramPartial]
theorem gramPartial_succ {n : Nat} (basis : Basis n) (row col : Fin n)
    (count : Nat) (inside : count < n) :
    gramPartial basis row col (count + 1) =
      gramPartial basis row col count + basis ⟨count,inside⟩ row * basis ⟨count,inside⟩ col := by
  simp [gramPartial, Finset.sum_range_succ, gramTerm, inside]

theorem gramPartial_bound {n : Nat} (basis : Basis n) (row col : Fin n)
    (count : Nat) (fits : EntriesFit riscvEntryBits basis) :
    (gramPartial basis row col count).natAbs ≤ count * 2^32 := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    (∑ index ∈ Finset.range count, (gramTerm basis row col index).natAbs) ≤
        ∑ _index ∈ Finset.range count, 2^32 := by
      apply Finset.sum_le_sum
      intro index inside
      unfold gramTerm
      split
      · rename_i within
        have l := fits ⟨index,within⟩ row
        have r := fits ⟨index,within⟩ col
        rw [Int.natAbs_mul]
        change (basis ⟨index,within⟩ row).natAbs < 2^16 at l
        change (basis ⟨index,within⟩ col).natAbs < 2^16 at r
        exact (Nat.mul_le_mul (Nat.le_of_lt l) (Nat.le_of_lt r)).trans (by decide)
      · simp
    _ = count * 2^32 := by simp

def GramDotPreserved (start finish : State) : Prop :=
  ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x15 →
    reg ≠ .x21 → reg ≠ .x22 → finish.getReg reg = start.getReg reg

theorem GramDotPreserved.refl (state : State) : GramDotPreserved state state := by
  intro reg h5 h6 h7 h8 h15 h21 h22
  rfl
theorem GramDotPreserved.trans {a b c : State}
    (first : GramDotPreserved a b) (second : GramDotPreserved b c) : GramDotPreserved a c := by
  intro reg h5 h6 h7 h8 h15 h21 h22
  exact (second reg h5 h6 h7 h8 h15 h21 h22).trans (first reg h5 h6 h7 h8 h15 h21 h22)

def gramDotLoopEnd (state : State) (count : Nat) : State := (gramDotEnd^[count]) state

theorem gramDotLoopEnd_zero (state : State) : gramDotLoopEnd state 0 = state := rfl
theorem gramDotLoopEnd_succ (state : State) (count : Nat) :
    gramDotLoopEnd state (count + 1) = gramDotEnd (gramDotLoopEnd state count) := by
  exact Function.iterate_succ_apply' gramDotEnd count state

def GramDotInvariant {n : Nat} (initial current : State) (basis : Basis n) (row col : Fin n)
    (count : Nat) : Prop :=
  current.pc = BitVec.ofNat 64 (4096 + 4 * if count < n then 45 else 67) ∧
  current.getReg .x21 = BitVec.ofNat 64 count ∧
  current.getReg .x22 = BitVec.ofInt 64 (gramPartial basis row col count) ∧
  GramDotPreserved initial current ∧
  ∀ address, current.getMem address = initial.getMem address

theorem run_gramDotPrefix {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (count : Nat) (hn : 0 < n) (dimensionBound : n ≤ 8) (countBound : count ≤ n)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 45))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col.val)
    (counter : state.getReg .x21 = 0#64) (sumReg : state.getReg .x22 = 0#64)
    (initialWords : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i)) :
    ∃ steps cycles, Runs Program.image state (gramDotLoopEnd state count) steps cycles ∧
      cycles ≤ 25 * count ∧ GramDotInvariant state (gramDotLoopEnd state count) basis row col count := by
  induction count with
  | zero =>
    refine ⟨0, 0, Runs.zero _ state, by omega, ?_⟩
    refine ⟨?_, counter, ?_, GramDotPreserved.refl state, ?_⟩
    · simpa [gramDotLoopEnd_zero, hn] using pc
    · simpa [gramDotLoopEnd_zero, gramPartial_zero] using sumReg
    · intro address; rfl
  | succ count induction =>
    obtain ⟨steps, cycles, priorRun, budget, invariant⟩ := induction (by omega)
    have inside : count < n := by omega
    have currentPC : (gramDotLoopEnd state count).pc = BitVec.ofNat 64 (4096 + 4 * 45) := by
      simpa [inside] using invariant.1
    have currentDim := (invariant.2.2.2.1 .x18 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans dimension
    have currentRow := (invariant.2.2.2.1 .x19 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans rowReg
    have currentCol := (invariant.2.2.2.1 .x20 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans colReg
    have leftStored : InitialWordStored (gramDotLoopEnd state count)
        (basisSlot row.val count) (basis ⟨count,inside⟩ row) :=
      (initialWords row ⟨count,inside⟩).frame (fun offset inSlot => invariant.2.2.2.2 _)
    have rightStored : InitialWordStored (gramDotLoopEnd state count)
        (basisSlot col.val count) (basis ⟨count,inside⟩ col) :=
      (initialWords col ⟨count,inside⟩).frame (fun offset inSlot => invariant.2.2.2.2 _)
    obtain ⟨nextSteps, nextCycles, nextRun, nextBudget⟩ := run_gramDot (gramDotLoopEnd state count)
      row.val col.val count (basis ⟨count,inside⟩ row) (basis ⟨count,inside⟩ col)
      currentPC currentRow currentCol invariant.2.1
      (by have h := row.isLt; omega) (by have h := col.isLt; omega) (by omega) leftStored rightStored
    have fields := gramDotEnd_fields (gramDotLoopEnd state count) n row.val col.val count
      (basis ⟨count,inside⟩ row) (basis ⟨count,inside⟩ col) (gramPartial basis row col count)
      currentPC currentDim currentRow currentCol invariant.2.1 invariant.2.2.1
      leftStored rightStored dimensionBound inside
    rw [gramDotLoopEnd_succ]
    refine ⟨steps + nextSteps, cycles + nextCycles, priorRun.thenDo nextRun, by omega, ?_⟩
    refine ⟨fields.1, fields.2.1, ?_, invariant.2.2.2.1.trans fields.2.2.2.2, ?_⟩
    · rw [gramPartial_succ basis row col count inside]
      exact fields.2.2.1
    · intro address
      exact (fields.2.2.2.1 address).trans (invariant.2.2.2.2 address)

attribute [irreducible] gramDotLoopEnd

end HermiteSVP.RiscvCandidate.MainExecution
