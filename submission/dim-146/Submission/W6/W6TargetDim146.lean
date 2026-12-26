import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim146

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 146`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-146` Global `#1` Target (`gamma = 4208096/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim146

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim146

def cfg146 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 146, tours := 2, tInner := 25 }

def gammaNum146 : Nat := 4208096
def gammaDen146 : Nat := 1000000

def cycleBound146 : Nat := w6TotalCycles cfg146 146

def spaceBound146 : Nat :=
  fixedSpaceBits 146 146 (w6Image cfg146) gammaNum146 gammaDen146 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound146_le : cycleBound146 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound146 MAX_CYCLES = true)

private theorem cycleBound146_pos : 0 < cycleBound146 := by
  unfold cycleBound146 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim146 : W6SpaceOk 146 cfg146 spaceBound146 gammaNum146 gammaDen146 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg146 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound146 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim146 :
    RiscvPrefixCertificate 146 (w6Image cfg146) cycleBound146 spaceBound146 gammaNum146 gammaDen146 :=
  w6_prefix_certificate cfg146
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound146_pos)
    (hW_max := cycleBound146_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim146)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim146_all_k)

#print axioms cert_w6_dim146

end HermiteSVP.W6.TargetDim146
