import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim671

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-671` Global `#1` Target (`gamma = 4100520/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim671

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim671

def cfg671 : W6Config :=
  { maxDim := 671, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum671 : Nat := 4100520
def gammaDen671 : Nat := 10000

def cycleBound671 : Nat := w6TotalCycles cfg671 671

def spaceBound671 : Nat :=
  fixedSpaceBits 671 671 (w6Image cfg671) gammaNum671 gammaDen671 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound671_le : cycleBound671 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound671 MAX_CYCLES = true)

private theorem cycleBound671_pos : 0 < cycleBound671 := by
  unfold cycleBound671 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim671 : W6SpaceOk 671 cfg671 spaceBound671 gammaNum671 gammaDen671 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg671 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound671 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum671 gammaDen671
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim671 :
    RiscvPrefixCertificate 671 (w6Image cfg671) cycleBound671 spaceBound671 gammaNum671 gammaDen671 :=
  w6_prefix_certificate cfg671
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound671_pos)
    (hW_max := cycleBound671_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim671)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim671_all_k)

#print axioms cert_w6_dim671

end HermiteSVP.W6.TargetDim671
