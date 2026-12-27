import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim102

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-102` Global `#1` Target (`gamma = 3576964/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim102

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim102

def cfg102 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum102 : Nat := 3576964
def gammaDen102 : Nat := 1000000

def cycleBound102 : Nat := w6TotalCycles cfg102 102

def spaceBound102 : Nat :=
  fixedSpaceBits 102 102 (w6Image cfg102) gammaNum102 gammaDen102 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound102_le : cycleBound102 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound102 MAX_CYCLES = true)

private theorem cycleBound102_pos : 0 < cycleBound102 := by
  unfold cycleBound102 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim102 : W6SpaceOk 102 cfg102 spaceBound102 gammaNum102 gammaDen102 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg102 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound102 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim102 :
    RiscvPrefixCertificate 102 (w6Image cfg102) cycleBound102 spaceBound102 gammaNum102 gammaDen102 :=
  w6_prefix_certificate cfg102
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound102_pos)
    (hW_max := cycleBound102_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim102)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim102_all_k)

#print axioms cert_w6_dim102

end HermiteSVP.W6.TargetDim102
