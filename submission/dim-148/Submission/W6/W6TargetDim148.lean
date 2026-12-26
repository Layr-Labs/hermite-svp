import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim148

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 148`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-148` Global `#1` Target (`gamma = 4235366/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim148

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim148

def cfg148 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 148, tours := 2, tInner := 25 }

def gammaNum148 : Nat := 4235366
def gammaDen148 : Nat := 1000000

def cycleBound148 : Nat := w6TotalCycles cfg148 148

def spaceBound148 : Nat :=
  fixedSpaceBits 148 148 (w6Image cfg148) gammaNum148 gammaDen148 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound148_le : cycleBound148 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound148 MAX_CYCLES = true)

private theorem cycleBound148_pos : 0 < cycleBound148 := by
  unfold cycleBound148 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim148 : W6SpaceOk 148 cfg148 spaceBound148 gammaNum148 gammaDen148 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg148 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound148 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim148 :
    RiscvPrefixCertificate 148 (w6Image cfg148) cycleBound148 spaceBound148 gammaNum148 gammaDen148 :=
  w6_prefix_certificate cfg148
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound148_pos)
    (hW_max := cycleBound148_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim148)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim148_all_k)

#print axioms cert_w6_dim148

end HermiteSVP.W6.TargetDim148
