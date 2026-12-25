import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn
import Submission.Layout

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 452

def spaceBound : Nat := 272864

def gammaNumerator : Nat := 68719476736

def gammaDenominator : Nat := 1

/-- The claimed space budget covers every layout through cutoff 64: input entries
take one limb and output coordinates two, so the fixed charge peaks at
`k = p = 64` with exactly `S` bits and no scratch. -/
theorem layoutValid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 64) :
    DimensionLayoutValid p k FirstColumnCopy.image 272864 68719476736 1 := by
  have hil : inputLimbs p = 1 := inputLimbs_eq_one hp
  have hol : outputLimbs p 68719476736 1 = 2 := outputLimbs_eq_two (by omega) hp
  have hk64 : k ≤ 64 := by omega
  simp only [DimensionLayoutValid, dimensionRegions, fixedSpaceBits, inputBytes, outputBytes,
    riscvDimensionOutputBase, hil, hol]
  interval_cases k <;> decide

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hp64 : p ≤ 64 := by omega
  constructor
  · rw [show image = FirstColumnCopy.image by rfl]
    simp only [spaceBound, gammaNumerator, gammaDenominator]
    exact layoutValid hk hkp hp64
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have fuel : 7 * k + 4 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis hk hkp hp64 spaceBound fuel input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le.trans fuel⟩
    rw [show gammaNumerator = 68719476736 by rfl, show gammaDenominator = 1 by rfl, output]
    exact firstColumn_short hk hkp hp64 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
