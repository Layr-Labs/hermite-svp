import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1000

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 67`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1000` Global `#1` Target (`gamma = 79680291/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1000

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1000

def cfg1000 : W6Config :=
  { maxDim := 1000, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 67, tInner := 25 }

def gammaNum1000 : Nat := 79680291
def gammaDen1000 : Nat := 10000

def cycleBound1000 : Nat := w6TotalCycles cfg1000 1000

def spaceBound1000 : Nat :=
  fixedSpaceBits 1000 1000 (w6Image cfg1000) gammaNum1000 gammaDen1000 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1000_le : cycleBound1000 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1000 MAX_CYCLES = true)

private theorem cycleBound1000_pos : 0 < cycleBound1000 := by
  unfold cycleBound1000 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1000 : W6SpaceOk 1000 cfg1000 spaceBound1000 gammaNum1000 gammaDen1000 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1000 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1000 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1000 gammaDen1000
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1000 :
    RiscvPrefixCertificate 1000 (w6Image cfg1000) cycleBound1000 spaceBound1000 gammaNum1000 gammaDen1000 :=
  w6_prefix_certificate cfg1000
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1000_pos)
    (hW_max := cycleBound1000_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1000)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1000_all_k)

#print axioms cert_w6_dim1000

end HermiteSVP.W6.TargetDim1000
