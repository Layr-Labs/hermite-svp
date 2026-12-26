import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim196

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-196` Global `#1` Target (`gamma = 7151085/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim196

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim196

def cfg196 : W6Config :=
  { maxDim := 196, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum196 : Nat := 7151085
def gammaDen196 : Nat := 1000000

def cycleBound196 : Nat := w6TotalCycles cfg196 196

def spaceBound196 : Nat :=
  fixedSpaceBits 196 196 (w6Image cfg196) gammaNum196 gammaDen196 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound196_le : cycleBound196 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound196 MAX_CYCLES = true)

private theorem cycleBound196_pos : 0 < cycleBound196 := by
  unfold cycleBound196 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim196 : W6SpaceOk 196 cfg196 spaceBound196 gammaNum196 gammaDen196 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg196 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound196 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim196 :
    RiscvPrefixCertificate 196 (w6Image cfg196) cycleBound196 spaceBound196 gammaNum196 gammaDen196 :=
  w6_prefix_certificate cfg196
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound196_pos)
    (hW_max := cycleBound196_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim196)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim196_all_k)

#print axioms cert_w6_dim196

end HermiteSVP.W6.TargetDim196
