import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim796

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 89`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-796` Global `#1` Target (`gamma = 12806641/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim796

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim796

def cfg796 : W6Config :=
  { maxDim := 796, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 89, tInner := 25 }

def gammaNum796 : Nat := 12806641
def gammaDen796 : Nat := 10000

def cycleBound796 : Nat := w6TotalCycles cfg796 796

def spaceBound796 : Nat :=
  fixedSpaceBits 796 796 (w6Image cfg796) gammaNum796 gammaDen796 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound796_le : cycleBound796 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound796 MAX_CYCLES = true)

private theorem cycleBound796_pos : 0 < cycleBound796 := by
  unfold cycleBound796 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim796 : W6SpaceOk 796 cfg796 spaceBound796 gammaNum796 gammaDen796 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg796 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound796 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum796 gammaDen796
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim796 :
    RiscvPrefixCertificate 796 (w6Image cfg796) cycleBound796 spaceBound796 gammaNum796 gammaDen796 :=
  w6_prefix_certificate cfg796
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound796_pos)
    (hW_max := cycleBound796_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim796)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim796_all_k)

#print axioms cert_w6_dim796

end HermiteSVP.W6.TargetDim796
