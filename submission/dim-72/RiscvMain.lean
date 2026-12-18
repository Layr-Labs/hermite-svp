import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 72

def cycleBound : Nat := 508

def spaceBound : Nat := 343520

def gammaNumerator : Nat := 2388394377056211

def gammaDenominator : Nat := 16384

/-- Certified 1-to-2 limb first-column copy through dimension 72. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide, by decide,
    by unfold cycleBound MAX_CYCLES; decide,
    by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hb : 0 < gammaDenominator := by unfold gammaDenominator; decide
  have hlo : gammaDenominator * (2 ^ 36 - 1) < gammaNumerator := by
    unfold gammaNumerator gammaDenominator; decide
  have hhi : gammaNumerator ≤ gammaDenominator * (2 ^ 60 - 1) := by
    unfold gammaNumerator gammaDenominator; decide
  have himg : image = FirstColumnCopy.image := rfl
  constructor
  · rw [himg]
    exact FirstColumnCopy.layoutValid hk hkp hpn (by decide : 72 ≤ 160) hb hlo hhi
      (by unfold spaceBound; decide) (by unfold spaceBound; decide)
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 7 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    have hp160 : p ≤ 160 := hpn.trans (by decide : 72 ≤ 160)
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run (S := spaceBound) basis hk hkp hp160 hb hlo hhi fuel input
    rw [himg]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [output]
    simpa only [gammaNumerator, gammaDenominator] using firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
