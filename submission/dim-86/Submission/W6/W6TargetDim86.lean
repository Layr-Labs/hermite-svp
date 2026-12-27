import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim86

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-86` Global `#1` Target (`gamma = 3322423/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim86

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim86

def cfg86 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum86 : Nat := 3322423
def gammaDen86 : Nat := 1000000

def cycleBound86 : Nat := w6TotalCycles cfg86 86

def spaceBound86 : Nat :=
  fixedSpaceBits 86 86 (w6Image cfg86) gammaNum86 gammaDen86 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound86_le : cycleBound86 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound86 MAX_CYCLES = true)

private theorem cycleBound86_pos : 0 < cycleBound86 := by
  unfold cycleBound86 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim86 : W6SpaceOk 86 cfg86 spaceBound86 gammaNum86 gammaDen86 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg86 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound86 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim86 :
    RiscvPrefixCertificate 86 (w6Image cfg86) cycleBound86 spaceBound86 gammaNum86 gammaDen86 :=
  w6_prefix_certificate cfg86
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound86_pos)
    (hW_max := cycleBound86_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim86)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim86_all_k)

#print axioms cert_w6_dim86

end HermiteSVP.W6.TargetDim86
