import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1010

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 66`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1010` Global `#1` Target (`gamma = 87346824/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1010

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1010

def cfg1010 : W6Config :=
  { maxDim := 1010, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 66, tInner := 25 }

def gammaNum1010 : Nat := 87346824
def gammaDen1010 : Nat := 10000

def cycleBound1010 : Nat := w6TotalCycles cfg1010 1010

def spaceBound1010 : Nat :=
  fixedSpaceBits 1010 1010 (w6Image cfg1010) gammaNum1010 gammaDen1010 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1010_le : cycleBound1010 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1010 MAX_CYCLES = true)

private theorem cycleBound1010_pos : 0 < cycleBound1010 := by
  unfold cycleBound1010 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1010 : W6SpaceOk 1010 cfg1010 spaceBound1010 gammaNum1010 gammaDen1010 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1010 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1010 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1010 gammaDen1010
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1010 :
    RiscvPrefixCertificate 1010 (w6Image cfg1010) cycleBound1010 spaceBound1010 gammaNum1010 gammaDen1010 :=
  w6_prefix_certificate cfg1010
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1010_pos)
    (hW_max := cycleBound1010_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1010)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1010_all_k)

#print axioms cert_w6_dim1010

end HermiteSVP.W6.TargetDim1010
