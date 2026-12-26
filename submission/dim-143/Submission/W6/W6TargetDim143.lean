import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim143

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 143`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-143` Global `#1` Target (`gamma = 4165370/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim143

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim143

def cfg143 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 143, tours := 2, tInner := 25 }

def gammaNum143 : Nat := 4165370
def gammaDen143 : Nat := 1000000

def cycleBound143 : Nat := w6TotalCycles cfg143 143

def spaceBound143 : Nat :=
  fixedSpaceBits 143 143 (w6Image cfg143) gammaNum143 gammaDen143 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound143_le : cycleBound143 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound143 MAX_CYCLES = true)

private theorem cycleBound143_pos : 0 < cycleBound143 := by
  unfold cycleBound143 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim143 : W6SpaceOk 143 cfg143 spaceBound143 gammaNum143 gammaDen143 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg143 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound143 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim143 :
    RiscvPrefixCertificate 143 (w6Image cfg143) cycleBound143 spaceBound143 gammaNum143 gammaDen143 :=
  w6_prefix_certificate cfg143
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound143_pos)
    (hW_max := cycleBound143_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim143)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim143_all_k)

#print axioms cert_w6_dim143

end HermiteSVP.W6.TargetDim143
