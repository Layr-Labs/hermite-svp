import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim157

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 157`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-157` Global `#1` Target (`gamma = 4357488/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim157

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim157

def cfg157 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 157, tours := 2, tInner := 25 }

def gammaNum157 : Nat := 4357488
def gammaDen157 : Nat := 1000000

def cycleBound157 : Nat := w6TotalCycles cfg157 157

def spaceBound157 : Nat :=
  fixedSpaceBits 157 157 (w6Image cfg157) gammaNum157 gammaDen157 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound157_le : cycleBound157 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound157 MAX_CYCLES = true)

private theorem cycleBound157_pos : 0 < cycleBound157 := by
  unfold cycleBound157 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim157 : W6SpaceOk 157 cfg157 spaceBound157 gammaNum157 gammaDen157 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg157 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound157 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim157 :
    RiscvPrefixCertificate 157 (w6Image cfg157) cycleBound157 spaceBound157 gammaNum157 gammaDen157 :=
  w6_prefix_certificate cfg157
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound157_pos)
    (hW_max := cycleBound157_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim157)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim157_all_k)

#print axioms cert_w6_dim157

end HermiteSVP.W6.TargetDim157
