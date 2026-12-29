import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim735

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 98`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-735` Global `#1` Target (`gamma = 7432523/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim735

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim735

def cfg735 : W6Config :=
  { maxDim := 735, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 98, tInner := 25 }

def gammaNum735 : Nat := 7432523
def gammaDen735 : Nat := 10000

def cycleBound735 : Nat := w6TotalCycles cfg735 735

def spaceBound735 : Nat :=
  fixedSpaceBits 735 735 (w6Image cfg735) gammaNum735 gammaDen735 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound735_le : cycleBound735 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound735 MAX_CYCLES = true)

private theorem cycleBound735_pos : 0 < cycleBound735 := by
  unfold cycleBound735 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim735 : W6SpaceOk 735 cfg735 spaceBound735 gammaNum735 gammaDen735 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg735 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound735 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum735 gammaDen735
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim735 :
    RiscvPrefixCertificate 735 (w6Image cfg735) cycleBound735 spaceBound735 gammaNum735 gammaDen735 :=
  w6_prefix_certificate cfg735
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound735_pos)
    (hW_max := cycleBound735_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim735)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim735_all_k)

#print axioms cert_w6_dim735

end HermiteSVP.W6.TargetDim735
