import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 512

def cycleBound : Nat := 1548

def deltaNumerator : Nat := 9007199252639745

def deltaDenominator : Nat := 2097152

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  unfold image
  rw [← FirstColumnCopy.image_eq_artifact]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have dimensionBound : n ≤ 512 := hmax
  have supported : SupportedDimension n := ⟨hn, by omega⟩
  have codeLength : FirstColumnCopy.image.code.length = 3084 := by
    change (FirstColumnCopy.header ++ (FirstColumnCopy.table ++ _)).length = _
    simp only [List.length_append, FirstColumnCopy.table, List.length_ofFn]; rfl
  have small : FirstColumnCopy.image.byteSize < Riscv.MAX_PROGRAM_BYTES := by
    unfold Riscv.Image.byteSize
    rw [codeLength]; decide
  refine ⟨supported, by omega, riscvDimensionBuffers_valid supported.2 small,
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  have enough : 3 * n + 12 ≤ cycleBound := by
    change n ≤ 512 at hmax
    change 3 * n + 12 ≤ 1548
    omega
  obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis supported input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [output]
  exact firstColumn_short (by omega) hmax basis input

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
