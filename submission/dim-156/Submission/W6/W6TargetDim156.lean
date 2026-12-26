import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim156

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 156`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-156` Global `#1` Target (`gamma = 4344121/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim156

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim156

def cfg156 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 156, tours := 2, tInner := 25 }

def gammaNum156 : Nat := 4344121
def gammaDen156 : Nat := 1000000

def cycleBound156 : Nat := w6TotalCycles cfg156 156

def spaceBound156 : Nat :=
  fixedSpaceBits 156 156 (w6Image cfg156) gammaNum156 gammaDen156 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound156_le : cycleBound156 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound156 MAX_CYCLES = true)

private theorem cycleBound156_pos : 0 < cycleBound156 := by
  unfold cycleBound156 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim156 : W6SpaceOk 156 cfg156 spaceBound156 gammaNum156 gammaDen156 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg156 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound156 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim156 :
    RiscvPrefixCertificate 156 (w6Image cfg156) cycleBound156 spaceBound156 gammaNum156 gammaDen156 :=
  w6_prefix_certificate cfg156
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound156_pos)
    (hW_max := cycleBound156_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim156)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim156_all_k)

#print axioms cert_w6_dim156

end HermiteSVP.W6.TargetDim156
