import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim125

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-125` Global `#1` Target (`gamma = 3912725/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim125

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim125

def cfg125 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum125 : Nat := 3912725
def gammaDen125 : Nat := 1000000

def cycleBound125 : Nat := w6TotalCycles cfg125 125

def spaceBound125 : Nat :=
  fixedSpaceBits 125 125 (w6Image cfg125) gammaNum125 gammaDen125 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound125_le : cycleBound125 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound125 MAX_CYCLES = true)

private theorem cycleBound125_pos : 0 < cycleBound125 := by
  unfold cycleBound125 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim125 : W6SpaceOk 125 cfg125 spaceBound125 gammaNum125 gammaDen125 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg125 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound125 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim125 :
    RiscvPrefixCertificate 125 (w6Image cfg125) cycleBound125 spaceBound125 gammaNum125 gammaDen125 :=
  w6_prefix_certificate cfg125
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound125_pos)
    (hW_max := cycleBound125_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim125)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim125_all_k)

#print axioms cert_w6_dim125

end HermiteSVP.W6.TargetDim125
