import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim222

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-222` Global `#1` Target (`gamma = 9040821/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim222

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim222

def cfg222 : W6Config :=
  { maxDim := 222, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum222 : Nat := 9040821
def gammaDen222 : Nat := 1000000

def cycleBound222 : Nat := w6TotalCycles cfg222 222

def spaceBound222 : Nat :=
  fixedSpaceBits 222 222 (w6Image cfg222) gammaNum222 gammaDen222 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound222_le : cycleBound222 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound222 MAX_CYCLES = true)

private theorem cycleBound222_pos : 0 < cycleBound222 := by
  unfold cycleBound222 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim222 : W6SpaceOk 222 cfg222 spaceBound222 gammaNum222 gammaDen222 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg222 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound222 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim222 :
    RiscvPrefixCertificate 222 (w6Image cfg222) cycleBound222 spaceBound222 gammaNum222 gammaDen222 :=
  w6_prefix_certificate cfg222
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound222_pos)
    (hW_max := cycleBound222_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim222)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim222_all_k)

#print axioms cert_w6_dim222

end HermiteSVP.W6.TargetDim222
