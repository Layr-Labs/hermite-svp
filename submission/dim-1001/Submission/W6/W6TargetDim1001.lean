import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1001

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 67`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1001` Global `#1` Target (`gamma = 80405998/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1001

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1001

def cfg1001 : W6Config :=
  { maxDim := 1001, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 67, tInner := 25 }

def gammaNum1001 : Nat := 80405998
def gammaDen1001 : Nat := 10000

def cycleBound1001 : Nat := w6TotalCycles cfg1001 1001

def spaceBound1001 : Nat :=
  fixedSpaceBits 1001 1001 (w6Image cfg1001) gammaNum1001 gammaDen1001 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1001_le : cycleBound1001 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1001 MAX_CYCLES = true)

private theorem cycleBound1001_pos : 0 < cycleBound1001 := by
  unfold cycleBound1001 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1001 : W6SpaceOk 1001 cfg1001 spaceBound1001 gammaNum1001 gammaDen1001 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1001 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1001 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1001 gammaDen1001
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1001 :
    RiscvPrefixCertificate 1001 (w6Image cfg1001) cycleBound1001 spaceBound1001 gammaNum1001 gammaDen1001 :=
  w6_prefix_certificate cfg1001
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1001_pos)
    (hW_max := cycleBound1001_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1001)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1001_all_k)

#print axioms cert_w6_dim1001

end HermiteSVP.W6.TargetDim1001
