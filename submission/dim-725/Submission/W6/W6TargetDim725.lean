import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim725

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 100`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-725` Global `#1` Target (`gamma = 6798617/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim725

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim725

def cfg725 : W6Config :=
  { maxDim := 725, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 100, tInner := 25 }

def gammaNum725 : Nat := 6798617
def gammaDen725 : Nat := 10000

def cycleBound725 : Nat := w6TotalCycles cfg725 725

def spaceBound725 : Nat :=
  fixedSpaceBits 725 725 (w6Image cfg725) gammaNum725 gammaDen725 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound725_le : cycleBound725 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound725 MAX_CYCLES = true)

private theorem cycleBound725_pos : 0 < cycleBound725 := by
  unfold cycleBound725 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim725 : W6SpaceOk 725 cfg725 spaceBound725 gammaNum725 gammaDen725 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg725 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound725 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum725 gammaDen725
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim725 :
    RiscvPrefixCertificate 725 (w6Image cfg725) cycleBound725 spaceBound725 gammaNum725 gammaDen725 :=
  w6_prefix_certificate cfg725
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound725_pos)
    (hW_max := cycleBound725_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim725)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim725_all_k)

#print axioms cert_w6_dim725

end HermiteSVP.W6.TargetDim725
