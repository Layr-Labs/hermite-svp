import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim691

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 106`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-691` Global `#1` Target (`gamma = 5022008/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim691

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim691

def cfg691 : W6Config :=
  { maxDim := 691, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 106, tInner := 25 }

def gammaNum691 : Nat := 5022008
def gammaDen691 : Nat := 10000

def cycleBound691 : Nat := w6TotalCycles cfg691 691

def spaceBound691 : Nat :=
  fixedSpaceBits 691 691 (w6Image cfg691) gammaNum691 gammaDen691 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound691_le : cycleBound691 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound691 MAX_CYCLES = true)

private theorem cycleBound691_pos : 0 < cycleBound691 := by
  unfold cycleBound691 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim691 : W6SpaceOk 691 cfg691 spaceBound691 gammaNum691 gammaDen691 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg691 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound691 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum691 gammaDen691
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim691 :
    RiscvPrefixCertificate 691 (w6Image cfg691) cycleBound691 spaceBound691 gammaNum691 gammaDen691 :=
  w6_prefix_certificate cfg691
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound691_pos)
    (hW_max := cycleBound691_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim691)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim691_all_k)

#print axioms cert_w6_dim691

end HermiteSVP.W6.TargetDim691
