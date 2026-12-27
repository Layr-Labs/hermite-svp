import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim71

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-71` Global `#1` Target (`gamma = 3062447/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim71

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim71

def cfg71 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum71 : Nat := 3062447
def gammaDen71 : Nat := 1000000

def cycleBound71 : Nat := w6TotalCycles cfg71 71

def spaceBound71 : Nat :=
  fixedSpaceBits 71 71 (w6Image cfg71) gammaNum71 gammaDen71 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound71_le : cycleBound71 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound71 MAX_CYCLES = true)

private theorem cycleBound71_pos : 0 < cycleBound71 := by
  unfold cycleBound71 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim71 : W6SpaceOk 71 cfg71 spaceBound71 gammaNum71 gammaDen71 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg71 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound71 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim71 :
    RiscvPrefixCertificate 71 (w6Image cfg71) cycleBound71 spaceBound71 gammaNum71 gammaDen71 :=
  w6_prefix_certificate cfg71
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound71_pos)
    (hW_max := cycleBound71_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim71)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim71_all_k)

#print axioms cert_w6_dim71

end HermiteSVP.W6.TargetDim71
