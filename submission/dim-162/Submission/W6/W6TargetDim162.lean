import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim162

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-162` Global `#1` Target (`gamma = 4702226/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim162

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim162

def cfg162 : W6Config :=
  { maxDim := 162, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum162 : Nat := 4702226
def gammaDen162 : Nat := 1000000

def cycleBound162 : Nat := w6TotalCycles cfg162 162

def spaceBound162 : Nat :=
  fixedSpaceBits 162 162 (w6Image cfg162) gammaNum162 gammaDen162 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound162_le : cycleBound162 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound162 MAX_CYCLES = true)

private theorem cycleBound162_pos : 0 < cycleBound162 := by
  unfold cycleBound162 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim162 : W6SpaceOk 162 cfg162 spaceBound162 gammaNum162 gammaDen162 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg162 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound162 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim162 :
    RiscvPrefixCertificate 162 (w6Image cfg162) cycleBound162 spaceBound162 gammaNum162 gammaDen162 :=
  w6_prefix_certificate cfg162
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound162_pos)
    (hW_max := cycleBound162_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim162)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim162_all_k)

#print axioms cert_w6_dim162

end HermiteSVP.W6.TargetDim162
