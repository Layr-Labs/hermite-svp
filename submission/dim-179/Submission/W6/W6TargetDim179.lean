import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim179

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-179` Global `#1` Target (`gamma = 5961715/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim179

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim179

def cfg179 : W6Config :=
  { maxDim := 179, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum179 : Nat := 5961715
def gammaDen179 : Nat := 1000000

def cycleBound179 : Nat := w6TotalCycles cfg179 179

def spaceBound179 : Nat :=
  fixedSpaceBits 179 179 (w6Image cfg179) gammaNum179 gammaDen179 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound179_le : cycleBound179 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound179 MAX_CYCLES = true)

private theorem cycleBound179_pos : 0 < cycleBound179 := by
  unfold cycleBound179 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim179 : W6SpaceOk 179 cfg179 spaceBound179 gammaNum179 gammaDen179 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg179 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound179 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim179 :
    RiscvPrefixCertificate 179 (w6Image cfg179) cycleBound179 spaceBound179 gammaNum179 gammaDen179 :=
  w6_prefix_certificate cfg179
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound179_pos)
    (hW_max := cycleBound179_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim179)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim179_all_k)

#print axioms cert_w6_dim179

end HermiteSVP.W6.TargetDim179
