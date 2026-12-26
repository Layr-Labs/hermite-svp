import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim158

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-158` Global `#1` Target (`gamma = 4371072/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim158

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim158

def cfg158 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 2, tInner := 25 }

def gammaNum158 : Nat := 4371072
def gammaDen158 : Nat := 1000000

def cycleBound158 : Nat := w6TotalCycles cfg158 158

def spaceBound158 : Nat :=
  fixedSpaceBits 158 158 (w6Image cfg158) gammaNum158 gammaDen158 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound158_le : cycleBound158 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound158 MAX_CYCLES = true)

private theorem cycleBound158_pos : 0 < cycleBound158 := by
  unfold cycleBound158 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim158 : W6SpaceOk 158 cfg158 spaceBound158 gammaNum158 gammaDen158 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg158 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound158 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim158 :
    RiscvPrefixCertificate 158 (w6Image cfg158) cycleBound158 spaceBound158 gammaNum158 gammaDen158 :=
  w6_prefix_certificate cfg158
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound158_pos)
    (hW_max := cycleBound158_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim158)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim158_all_k)

#print axioms cert_w6_dim158

end HermiteSVP.W6.TargetDim158
