import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim685

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 43`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-685` Global `#1` Target (`gamma = 4642608/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim685

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim685

def cfg685 : W6Config :=
  { maxDim := 685, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 43, tInner := 25 }

def gammaNum685 : Nat := 4642608
def gammaDen685 : Nat := 10000

def cycleBound685 : Nat := w6TotalCycles cfg685 685

def spaceBound685 : Nat :=
  fixedSpaceBits 685 685 (w6Image cfg685) gammaNum685 gammaDen685 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound685_le : cycleBound685 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound685 MAX_CYCLES = true)

private theorem cycleBound685_pos : 0 < cycleBound685 := by
  unfold cycleBound685 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim685 : W6SpaceOk 685 cfg685 spaceBound685 gammaNum685 gammaDen685 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg685 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound685 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum685 gammaDen685
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim685 :
    RiscvPrefixCertificate 685 (w6Image cfg685) cycleBound685 spaceBound685 gammaNum685 gammaDen685 :=
  w6_prefix_certificate cfg685
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound685_pos)
    (hW_max := cycleBound685_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim685)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim685_all_k)

#print axioms cert_w6_dim685

end HermiteSVP.W6.TargetDim685
