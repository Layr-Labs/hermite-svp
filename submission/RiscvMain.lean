import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 1024

def cycleBound : Nat := 3082

def deltaNumerator : Nat := 70373039128559

def deltaDenominator : Nat := 16385

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  unfold image
  rw [← FirstColumnCopy.image_eq_artifact]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have supported : SupportedDimension n := ⟨hn, hmax⟩
  have codeLength : FirstColumnCopy.image.code.length = 3085 := by
    change (FirstColumnCopy.header ++ (FirstColumnCopy.table ++ _)).length = _
    simp only [List.length_append, FirstColumnCopy.table, List.length_ofFn]; rfl
  have small : FirstColumnCopy.image.byteSize < Riscv.MAX_PROGRAM_BYTES := by
    unfold Riscv.Image.byteSize
    rw [codeLength]; decide
  refine ⟨supported, by omega, riscvDimensionBuffers_valid hmax small,
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  have enough : 3 * n + 2 + FirstColumnCopy.setupCost n ≤ cycleBound := by
    change n ≤ 1024 at hmax
    change 3 * n + 2 + (5 + (if n = 1024 then 2 else 6)) ≤ 3082
    split <;> omega
  obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis supported input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [output]
  exact firstColumn_short (by omega) hmax basis input

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
