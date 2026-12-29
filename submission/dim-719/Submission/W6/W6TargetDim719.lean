import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim719

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 101`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-719` Global `#1` Target (`gamma = 6444744/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim719

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim719

def cfg719 : W6Config :=
  { maxDim := 719, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 101, tInner := 25 }

def gammaNum719 : Nat := 6444744
def gammaDen719 : Nat := 10000

def cycleBound719 : Nat := w6TotalCycles cfg719 719

def spaceBound719 : Nat :=
  fixedSpaceBits 719 719 (w6Image cfg719) gammaNum719 gammaDen719 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound719_le : cycleBound719 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound719 MAX_CYCLES = true)

private theorem cycleBound719_pos : 0 < cycleBound719 := by
  unfold cycleBound719 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim719 : W6SpaceOk 719 cfg719 spaceBound719 gammaNum719 gammaDen719 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg719 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound719 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum719 gammaDen719
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim719 :
    RiscvPrefixCertificate 719 (w6Image cfg719) cycleBound719 spaceBound719 gammaNum719 gammaDen719 :=
  w6_prefix_certificate cfg719
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound719_pos)
    (hW_max := cycleBound719_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim719)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim719_all_k)

#print axioms cert_w6_dim719

end HermiteSVP.W6.TargetDim719
