import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim75

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-75` Global `#1` Target (`gamma = 3134134/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim75

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim75

def cfg75 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum75 : Nat := 3134134
def gammaDen75 : Nat := 1000000

def cycleBound75 : Nat := w6TotalCycles cfg75 75

def spaceBound75 : Nat :=
  fixedSpaceBits 75 75 (w6Image cfg75) gammaNum75 gammaDen75 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound75_le : cycleBound75 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound75 MAX_CYCLES = true)

private theorem cycleBound75_pos : 0 < cycleBound75 := by
  unfold cycleBound75 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim75 : W6SpaceOk 75 cfg75 spaceBound75 gammaNum75 gammaDen75 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg75 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound75 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim75 :
    RiscvPrefixCertificate 75 (w6Image cfg75) cycleBound75 spaceBound75 gammaNum75 gammaDen75 :=
  w6_prefix_certificate cfg75
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound75_pos)
    (hW_max := cycleBound75_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim75)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim75_all_k)

#print axioms cert_w6_dim75

end HermiteSVP.W6.TargetDim75
