import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1008

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 67`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1008` Global `#1` Target (`gamma = 85675617/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1008

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1008

def cfg1008 : W6Config :=
  { maxDim := 1008, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 67, tInner := 25 }

def gammaNum1008 : Nat := 85675617
def gammaDen1008 : Nat := 10000

def cycleBound1008 : Nat := w6TotalCycles cfg1008 1008

def spaceBound1008 : Nat :=
  fixedSpaceBits 1008 1008 (w6Image cfg1008) gammaNum1008 gammaDen1008 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1008_le : cycleBound1008 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1008 MAX_CYCLES = true)

private theorem cycleBound1008_pos : 0 < cycleBound1008 := by
  unfold cycleBound1008 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1008 : W6SpaceOk 1008 cfg1008 spaceBound1008 gammaNum1008 gammaDen1008 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1008 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1008 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1008 gammaDen1008
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1008 :
    RiscvPrefixCertificate 1008 (w6Image cfg1008) cycleBound1008 spaceBound1008 gammaNum1008 gammaDen1008 :=
  w6_prefix_certificate cfg1008
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1008_pos)
    (hW_max := cycleBound1008_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1008)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1008_all_k)

#print axioms cert_w6_dim1008

end HermiteSVP.W6.TargetDim1008
