import DeterministicCertificate
import RiscvArtifact
import Submission.Solver

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 512
def cycleBound : Nat := 19977
def spaceBound : Nat := 50498592
def gammaNumerator : Nat := 2^149
def gammaDenominator : Nat := 1

/-- One deterministic column-gathering image covers every admitted layout through 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have image_eq : image = FirstColumn.program := by rfl
  refine ⟨by unfold SupportedDimension n; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  change p ≤ 512 at hpn
  rw [image_eq]
  constructor
  · exact FirstColumn.layoutValid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ := FirstColumn.run basis hk hkp hpn input
    refine ⟨halted, ?_, cycles⟩
    have short := firstColumn_short hk hkp hpn basis input
    exact (congrArg (HermiteShortVector (2^149) 1 basis) output).mpr short

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
