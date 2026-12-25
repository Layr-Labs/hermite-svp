import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim640

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg640 : W6Config := W6Config.cfg_dim640

def gammaNum640 : Nat := 4587
def gammaDen640 : Nat := 10

def cycleBound640 : Nat := w6TotalCycles cfg640 640

def spaceBound640 : Nat :=
  fixedSpaceBits 640 640 (w6Image cfg640) gammaNum640 gammaDen640 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound640_le : cycleBound640 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim640.le

private theorem cycleBound640_pos : 0 < cycleBound640 := by
  unfold cycleBound640 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim640 : W6SpaceOk 640 cfg640 spaceBound640 gammaNum640 gammaDen640 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg640 W6Config.cfg_dim640 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound640 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum640 gammaDen640
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim640 :
    RiscvPrefixCertificate 640 (w6Image cfg640) cycleBound640 spaceBound640 gammaNum640 gammaDen640 :=
  w6_prefix_certificate cfg640
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound640_pos)
    (hW_max := cycleBound640_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen640; decide)
    (hnum_ge := by unfold gammaNum640 gammaDen640; decide)
    (hs := spaceOk_dim640)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim640_all_k)

#print axioms cert_w6_dim640

end HermiteSVP.W6.TargetDim640
