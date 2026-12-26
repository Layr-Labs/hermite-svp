import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim210

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-210` Global `#1` Target (`gamma = 8145328/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim210

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim210

def cfg210 : W6Config :=
  { maxDim := 210, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum210 : Nat := 8145328
def gammaDen210 : Nat := 1000000

def cycleBound210 : Nat := w6TotalCycles cfg210 210

def spaceBound210 : Nat :=
  fixedSpaceBits 210 210 (w6Image cfg210) gammaNum210 gammaDen210 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound210_le : cycleBound210 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound210 MAX_CYCLES = true)

private theorem cycleBound210_pos : 0 < cycleBound210 := by
  unfold cycleBound210 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim210 : W6SpaceOk 210 cfg210 spaceBound210 gammaNum210 gammaDen210 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg210 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound210 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim210 :
    RiscvPrefixCertificate 210 (w6Image cfg210) cycleBound210 spaceBound210 gammaNum210 gammaDen210 :=
  w6_prefix_certificate cfg210
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound210_pos)
    (hW_max := cycleBound210_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim210)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim210_all_k)

#print axioms cert_w6_dim210

end HermiteSVP.W6.TargetDim210
