import DeterministicCertificate
import InputLayout
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 1024

def cycleBound : Nat := 6148

def deltaNumerator : Nat := 4294967295

def deltaDenominator : Nat := 1

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have supported : SupportedDimension n := ⟨hn, hmax⟩
  refine ⟨supported, by decide, riscvDimensionBuffers_valid hmax (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have enough : 6 * n + 4 ≤ cycleBound := by
    change n ≤ 1024 at hmax
    change 6 * n + 4 ≤ 6148
    omega
  obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis supported input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [show image = FirstColumnCopy.image from rfl, output]
  exact firstColumn_short (by omega) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
