import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim996

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-996` Global `#1` Target (`gamma = 76783902/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim996

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim996

def cfg996 : W6Config :=
  { maxDim := 996, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum996 : Nat := 76783902
def gammaDen996 : Nat := 10000

def cycleBound996 : Nat := w6TotalCycles cfg996 996

def spaceBound996 : Nat :=
  fixedSpaceBits 996 996 (w6Image cfg996) gammaNum996 gammaDen996 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound996_le : cycleBound996 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound996 MAX_CYCLES = true)

private theorem cycleBound996_pos : 0 < cycleBound996 := by
  unfold cycleBound996 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim996 : W6SpaceOk 996 cfg996 spaceBound996 gammaNum996 gammaDen996 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg996 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound996 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum996 gammaDen996
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim996 :
    RiscvPrefixCertificate 996 (w6Image cfg996) cycleBound996 spaceBound996 gammaNum996 gammaDen996 :=
  w6_prefix_certificate cfg996
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound996_pos)
    (hW_max := cycleBound996_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim996)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim996_all_k)

#print axioms cert_w6_dim996

end HermiteSVP.W6.TargetDim996
