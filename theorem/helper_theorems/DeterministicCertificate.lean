import Challenge
import RandomizedExecution

/-! Lift a deterministic solver proof to the randomized Hermite-SVP certificate. -/

namespace HermiteSVP

/-- A successful deterministic solver's output has probability one. -/
theorem riscvDimensionSolvesWithin_of_deterministic {n : Nat} {image : Riscv.Image}
    {cycleBound deltaNumerator deltaDenominator : Nat}
    (h : ∀ (basis : Basis n), RiscvDimensionInput basis →
      let result := Riscv.execute image cycleBound (riscvDimensionInitial image basis)
      result.exit = .success ∧
        ScaledShortVector deltaNumerator deltaDenominator basis
          (riscvOutputAt (riscvDimensionOutputBase n) result.state) ∧ result.cycles ≤ cycleBound) :
    RiscvDimensionSolvesWithin n image cycleBound deltaNumerator deltaDenominator := by
  classical
  intro basis input
  obtain ⟨halted, short, within⟩ := h basis input
  dsimp only
  rw [Riscv.executeRandomized_eq_pure_of_success _ _ _ halted]
  constructor
  · intro result hr
    obtain rfl := eq_of_mem_support_pure hr
    rw [halted]
    exact ⟨by decide, within⟩
  · simp only [probEvent_pure, halted, short, true_and, if_true]
    rw [ENNReal.div_le_iff_le_mul (by simp) (by simp)]
    norm_num

end HermiteSVP
