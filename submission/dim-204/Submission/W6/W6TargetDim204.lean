import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim204

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-204` Global `#1` Target (`gamma = 7714397/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim204

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim204

def cfg204 : W6Config :=
  { maxDim := 204, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum204 : Nat := 7714397
def gammaDen204 : Nat := 1000000

def cycleBound204 : Nat := w6TotalCycles cfg204 204

def spaceBound204 : Nat :=
  fixedSpaceBits 204 204 (w6Image cfg204) gammaNum204 gammaDen204 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound204_le : cycleBound204 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound204 MAX_CYCLES = true)

private theorem cycleBound204_pos : 0 < cycleBound204 := by
  unfold cycleBound204 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim204 : W6SpaceOk 204 cfg204 spaceBound204 gammaNum204 gammaDen204 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg204 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound204 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim204 :
    RiscvPrefixCertificate 204 (w6Image cfg204) cycleBound204 spaceBound204 gammaNum204 gammaDen204 :=
  w6_prefix_certificate cfg204
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound204_pos)
    (hW_max := cycleBound204_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim204)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim204_all_k)

#print axioms cert_w6_dim204

end HermiteSVP.W6.TargetDim204
