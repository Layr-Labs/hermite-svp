import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim92

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-92` Global `#1` Target (`gamma = 3420316/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim92

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim92

def cfg92 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum92 : Nat := 3420316
def gammaDen92 : Nat := 1000000

def cycleBound92 : Nat := w6TotalCycles cfg92 92

def spaceBound92 : Nat :=
  fixedSpaceBits 92 92 (w6Image cfg92) gammaNum92 gammaDen92 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound92_le : cycleBound92 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound92 MAX_CYCLES = true)

private theorem cycleBound92_pos : 0 < cycleBound92 := by
  unfold cycleBound92 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim92 : W6SpaceOk 92 cfg92 spaceBound92 gammaNum92 gammaDen92 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg92 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound92 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim92 :
    RiscvPrefixCertificate 92 (w6Image cfg92) cycleBound92 spaceBound92 gammaNum92 gammaDen92 :=
  w6_prefix_certificate cfg92
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound92_pos)
    (hW_max := cycleBound92_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim92)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim92_all_k)

#print axioms cert_w6_dim92

end HermiteSVP.W6.TargetDim92
