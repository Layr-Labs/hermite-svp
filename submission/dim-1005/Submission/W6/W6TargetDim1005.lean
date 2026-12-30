import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1005

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 67`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1005` Global `#1` Target (`gamma = 83374013/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1005

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1005

def cfg1005 : W6Config :=
  { maxDim := 1005, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 67, tInner := 25 }

def gammaNum1005 : Nat := 83374013
def gammaDen1005 : Nat := 10000

def cycleBound1005 : Nat := w6TotalCycles cfg1005 1005

def spaceBound1005 : Nat :=
  fixedSpaceBits 1005 1005 (w6Image cfg1005) gammaNum1005 gammaDen1005 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1005_le : cycleBound1005 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1005 MAX_CYCLES = true)

private theorem cycleBound1005_pos : 0 < cycleBound1005 := by
  unfold cycleBound1005 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1005 : W6SpaceOk 1005 cfg1005 spaceBound1005 gammaNum1005 gammaDen1005 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1005 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1005 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1005 gammaDen1005
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1005 :
    RiscvPrefixCertificate 1005 (w6Image cfg1005) cycleBound1005 spaceBound1005 gammaNum1005 gammaDen1005 :=
  w6_prefix_certificate cfg1005
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1005_pos)
    (hW_max := cycleBound1005_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1005)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1005_all_k)

#print axioms cert_w6_dim1005

end HermiteSVP.W6.TargetDim1005
