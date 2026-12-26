import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim190

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-190` Global `#1` Target (`gamma = 6732252/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim190

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim190

def cfg190 : W6Config :=
  { maxDim := 190, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum190 : Nat := 6732252
def gammaDen190 : Nat := 1000000

def cycleBound190 : Nat := w6TotalCycles cfg190 190

def spaceBound190 : Nat :=
  fixedSpaceBits 190 190 (w6Image cfg190) gammaNum190 gammaDen190 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound190_le : cycleBound190 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound190 MAX_CYCLES = true)

private theorem cycleBound190_pos : 0 < cycleBound190 := by
  unfold cycleBound190 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim190 : W6SpaceOk 190 cfg190 spaceBound190 gammaNum190 gammaDen190 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg190 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound190 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim190 :
    RiscvPrefixCertificate 190 (w6Image cfg190) cycleBound190 spaceBound190 gammaNum190 gammaDen190 :=
  w6_prefix_certificate cfg190
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound190_pos)
    (hW_max := cycleBound190_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim190)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim190_all_k)

#print axioms cert_w6_dim190

end HermiteSVP.W6.TargetDim190
