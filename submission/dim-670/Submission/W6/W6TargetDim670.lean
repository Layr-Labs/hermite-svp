import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim670

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 45`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-670` Global `#1` Target (`gamma = 4064273/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim670

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim670

def cfg670 : W6Config :=
  { maxDim := 670, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 45, tInner := 25 }

def gammaNum670 : Nat := 4064273
def gammaDen670 : Nat := 10000

def cycleBound670 : Nat := w6TotalCycles cfg670 670

def spaceBound670 : Nat :=
  fixedSpaceBits 670 670 (w6Image cfg670) gammaNum670 gammaDen670 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound670_le : cycleBound670 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound670 MAX_CYCLES = true)

private theorem cycleBound670_pos : 0 < cycleBound670 := by
  unfold cycleBound670 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim670 : W6SpaceOk 670 cfg670 spaceBound670 gammaNum670 gammaDen670 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg670 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound670 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum670 gammaDen670
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim670 :
    RiscvPrefixCertificate 670 (w6Image cfg670) cycleBound670 spaceBound670 gammaNum670 gammaDen670 :=
  w6_prefix_certificate cfg670
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound670_pos)
    (hW_max := cycleBound670_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim670)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim670_all_k)

#print axioms cert_w6_dim670

end HermiteSVP.W6.TargetDim670
