import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim106

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-106` Global `#1` Target (`gamma = 3637570/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim106

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim106

def cfg106 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum106 : Nat := 3637570
def gammaDen106 : Nat := 1000000

def cycleBound106 : Nat := w6TotalCycles cfg106 106

def spaceBound106 : Nat :=
  fixedSpaceBits 106 106 (w6Image cfg106) gammaNum106 gammaDen106 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound106_le : cycleBound106 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound106 MAX_CYCLES = true)

private theorem cycleBound106_pos : 0 < cycleBound106 := by
  unfold cycleBound106 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim106 : W6SpaceOk 106 cfg106 spaceBound106 gammaNum106 gammaDen106 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg106 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound106 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim106 :
    RiscvPrefixCertificate 106 (w6Image cfg106) cycleBound106 spaceBound106 gammaNum106 gammaDen106 :=
  w6_prefix_certificate cfg106
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound106_pos)
    (hW_max := cycleBound106_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim106)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim106_all_k)

#print axioms cert_w6_dim106

end HermiteSVP.W6.TargetDim106
