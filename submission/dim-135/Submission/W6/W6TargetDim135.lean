import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim135

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 135`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-135` Global `#1` Target (`gamma = 4053859/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim135

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim135

def cfg135 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 135, tours := 2, tInner := 25 }

def gammaNum135 : Nat := 4053859
def gammaDen135 : Nat := 1000000

def cycleBound135 : Nat := w6TotalCycles cfg135 135

def spaceBound135 : Nat :=
  fixedSpaceBits 135 135 (w6Image cfg135) gammaNum135 gammaDen135 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound135_le : cycleBound135 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound135 MAX_CYCLES = true)

private theorem cycleBound135_pos : 0 < cycleBound135 := by
  unfold cycleBound135 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim135 : W6SpaceOk 135 cfg135 spaceBound135 gammaNum135 gammaDen135 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg135 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound135 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim135 :
    RiscvPrefixCertificate 135 (w6Image cfg135) cycleBound135 spaceBound135 gammaNum135 gammaDen135 :=
  w6_prefix_certificate cfg135
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound135_pos)
    (hW_max := cycleBound135_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim135)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim135_all_k)

#print axioms cert_w6_dim135

end HermiteSVP.W6.TargetDim135
