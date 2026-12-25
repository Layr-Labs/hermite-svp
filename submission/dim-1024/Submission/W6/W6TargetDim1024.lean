import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim1024

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg1024 : W6Config := W6Config.cfg_dim1024

def gammaNum1024 : Nat := 17645
def gammaDen1024 : Nat := 1

def cycleBound1024 : Nat := w6TotalCycles cfg1024 1024

def spaceBound1024 : Nat :=
  fixedSpaceBits 1024 1024 (w6Image cfg1024) gammaNum1024 gammaDen1024 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1024_le : cycleBound1024 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim1024.le

private theorem cycleBound1024_pos : 0 < cycleBound1024 := by
  unfold cycleBound1024 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1024 : W6SpaceOk 1024 cfg1024 spaceBound1024 gammaNum1024 gammaDen1024 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg1024 W6Config.cfg_dim1024 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1024 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum1024 gammaDen1024
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim1024 :
    RiscvPrefixCertificate 1024 (w6Image cfg1024) cycleBound1024 spaceBound1024 gammaNum1024 gammaDen1024 :=
  w6_prefix_certificate cfg1024
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1024_pos)
    (hW_max := cycleBound1024_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen1024; decide)
    (hnum_ge := by unfold gammaNum1024 gammaDen1024; decide)
    (hs := spaceOk_dim1024)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1024_all_k)

#print axioms cert_w6_dim1024

end HermiteSVP.W6.TargetDim1024
