import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim203

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-203` Global `#1` Target (`gamma = 7643450/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim203

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim203

def cfg203 : W6Config :=
  { maxDim := 203, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum203 : Nat := 7643450
def gammaDen203 : Nat := 1000000

def cycleBound203 : Nat := w6TotalCycles cfg203 203

def spaceBound203 : Nat :=
  fixedSpaceBits 203 203 (w6Image cfg203) gammaNum203 gammaDen203 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound203_le : cycleBound203 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound203 MAX_CYCLES = true)

private theorem cycleBound203_pos : 0 < cycleBound203 := by
  unfold cycleBound203 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim203 : W6SpaceOk 203 cfg203 spaceBound203 gammaNum203 gammaDen203 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg203 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound203 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim203 :
    RiscvPrefixCertificate 203 (w6Image cfg203) cycleBound203 spaceBound203 gammaNum203 gammaDen203 :=
  w6_prefix_certificate cfg203
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound203_pos)
    (hW_max := cycleBound203_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim203)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim203_all_k)

#print axioms cert_w6_dim203

end HermiteSVP.W6.TargetDim203
