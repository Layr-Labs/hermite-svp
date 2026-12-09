import Challenge
import RandomizedExecution

/-! Lift a deterministic solver proof to the randomized Hermite-SVP certificate. -/

namespace HermiteSVP

theorem riscvDimensionSolvesWithin_of_deterministic {p k : Nat} {image : Riscv.Image}
    {W S a b : Nat}
    (h : ∀ (basis : Basis k), RiscvDimensionInput p basis →
      let result := Riscv.execute image W (riscvDimensionInitial p image basis S a b)
        (some (dimensionRegions p k image S a b))
      result.exit = .success ∧ HermiteShortVector a b basis
          (riscvDimensionOutput p k a b result.state) ∧ result.cycles ≤ W) :
    RiscvDimensionSolvesWithin p k image W S a b := by
  classical
  intro basis input
  obtain ⟨halted, short, within⟩ := h basis input
  dsimp only
  rw [Riscv.executeRandomized_eq_pure_of_success _ _ _ halted (regions := some _)]
  constructor
  · intro result hr
    obtain rfl := eq_of_mem_support_pure hr
    exact ⟨Or.inl halted, within⟩
  · simp only [probEvent_pure, halted, short, true_and, if_true, REQUIRED_SUCCESS_PROBABILITY]
    rw [ENNReal.div_le_iff_le_mul (by simp) (by simp)]
    norm_num

end HermiteSVP
