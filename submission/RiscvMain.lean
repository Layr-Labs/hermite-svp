import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 128

def cycleBound : Nat := 295

def deltaNumerator : Nat := 9007199252627457

def deltaDenominator : Nat := 2097152

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro n hn hmax
  have bound : maxDimension ≤ 1024 := by decide
  have supported : SupportedDimension n := ⟨hn,hmax.trans bound⟩
  have codeLen : image.code.length=18267 := by change ((_: List Nat).map (BitVec.ofNat 32)).length = _;rw [List.length_map];rfl
  have dataLen : image.data.length=1032 := by change ((_: List Nat).map (BitVec.ofNat 8)).length = _;rw [List.length_map];rfl
  have small : image.byteSize<Riscv.MAX_PROGRAM_BYTES := by unfold Riscv.Image.byteSize;rw [codeLen,dataLen];decide
  refine ⟨supported,by omega,riscvDimensionBuffers_valid supported.2 small,
    by decide,by decide,by decide,by decide,?_⟩
  intro basis input
  have enough : 2*n+FirstColumnCopy.afterPages n+7 ≤ cycleBound := FirstColumnCopy.cycleBound hmax
  obtain ⟨halted,output,cycles⟩ := FirstColumnCopy.run basis hn hmax input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [show image = FirstColumnCopy.image from rfl, output]
  exact firstColumn_short (by omega) hmax basis input

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
