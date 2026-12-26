import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim219

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-219` Global `#1` Target (`gamma = 8811971/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim219

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim219

def cfg219 : W6Config :=
  { maxDim := 219, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum219 : Nat := 8811971
def gammaDen219 : Nat := 1000000

def cycleBound219 : Nat := w6TotalCycles cfg219 219

def spaceBound219 : Nat :=
  fixedSpaceBits 219 219 (w6Image cfg219) gammaNum219 gammaDen219 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound219_le : cycleBound219 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound219 MAX_CYCLES = true)

private theorem cycleBound219_pos : 0 < cycleBound219 := by
  unfold cycleBound219 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim219 : W6SpaceOk 219 cfg219 spaceBound219 gammaNum219 gammaDen219 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg219 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound219 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim219 :
    RiscvPrefixCertificate 219 (w6Image cfg219) cycleBound219 spaceBound219 gammaNum219 gammaDen219 :=
  w6_prefix_certificate cfg219
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound219_pos)
    (hW_max := cycleBound219_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim219)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim219_all_k)

#print axioms cert_w6_dim219

end HermiteSVP.W6.TargetDim219
