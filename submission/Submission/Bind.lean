import Submission.BindAssemble

namespace HermiteSVP.FirstColumnCopy

/-- Each chunk has been compared against the immutable artifact by the kernel. -/
theorem image_eq_artifact : image = RiscvArtifact.image :=
  congrArg (fun code => Riscv.Image.mk code RiscvArtifact.image.data) PairBinding.assembled

end HermiteSVP.FirstColumnCopy
