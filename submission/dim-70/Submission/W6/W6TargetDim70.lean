import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim70

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-70` Global `#1` Target (`gamma = 3044233/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim70

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim70

def cfg70 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum70 : Nat := 3044233
def gammaDen70 : Nat := 1000000

def cycleBound70 : Nat := w6TotalCycles cfg70 70

def spaceBound70 : Nat :=
  fixedSpaceBits 70 70 (w6Image cfg70) gammaNum70 gammaDen70 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound70_le : cycleBound70 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound70 MAX_CYCLES = true)

private theorem cycleBound70_pos : 0 < cycleBound70 := by
  unfold cycleBound70 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim70 : W6SpaceOk 70 cfg70 spaceBound70 gammaNum70 gammaDen70 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg70 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound70 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim70 :
    RiscvPrefixCertificate 70 (w6Image cfg70) cycleBound70 spaceBound70 gammaNum70 gammaDen70 :=
  w6_prefix_certificate cfg70
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound70_pos)
    (hW_max := cycleBound70_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim70)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim70_all_k)

#print axioms cert_w6_dim70

end HermiteSVP.W6.TargetDim70
