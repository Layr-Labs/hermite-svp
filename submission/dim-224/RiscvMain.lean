import PrefixCertificate
import DeterministicCertificate
import RiscvArtifact
import Submission.SourceMain

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 224

def cycleBound : Nat := 5182

def spaceBound : Nat := 6526112

def gammaNumerator : Nat := 141670994486089356410865

def gammaDenominator : Nat := 1

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have hs : RiscvPrefixCertificate 225 Source.image Source.cycleBound Source.spaceBound
      Source.gammaNumerator Source.gammaDenominator := Source.certificate
  have himg : Source.image = image := rfl
  have hW : Source.cycleBound = cycleBound := rfl
  have hS : Source.spaceBound = spaceBound := rfl
  have ha : Source.gammaNumerator = gammaNumerator := rfl
  have hb : Source.gammaDenominator = gammaDenominator := rfl
  rw [himg, hW, hS, ha, hb] at hs
  exact RiscvPrefixCertificate.of_le hs (by unfold SupportedDimension; decide) (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
