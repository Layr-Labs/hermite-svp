import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim175

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-175` Global `#1` Target (`gamma = 5676781/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim175

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim175

def cfg175 : W6Config :=
  { maxDim := 175, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum175 : Nat := 5676781
def gammaDen175 : Nat := 1000000

def cycleBound175 : Nat := w6TotalCycles cfg175 175

def spaceBound175 : Nat :=
  fixedSpaceBits 175 175 (w6Image cfg175) gammaNum175 gammaDen175 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound175_le : cycleBound175 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound175 MAX_CYCLES = true)

private theorem cycleBound175_pos : 0 < cycleBound175 := by
  unfold cycleBound175 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim175 : W6SpaceOk 175 cfg175 spaceBound175 gammaNum175 gammaDen175 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg175 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound175 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim175 :
    RiscvPrefixCertificate 175 (w6Image cfg175) cycleBound175 spaceBound175 gammaNum175 gammaDen175 :=
  w6_prefix_certificate cfg175
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound175_pos)
    (hW_max := cycleBound175_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim175)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim175_all_k)

#print axioms cert_w6_dim175

end HermiteSVP.W6.TargetDim175
