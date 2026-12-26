import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim76

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-76` Global `#1` Target (`gamma = 3151774/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim76

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim76

def cfg76 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum76 : Nat := 3151774
def gammaDen76 : Nat := 1000000

def cycleBound76 : Nat := w6TotalCycles cfg76 76

def spaceBound76 : Nat :=
  fixedSpaceBits 76 76 (w6Image cfg76) gammaNum76 gammaDen76 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound76_le : cycleBound76 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound76 MAX_CYCLES = true)

private theorem cycleBound76_pos : 0 < cycleBound76 := by
  unfold cycleBound76 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim76 : W6SpaceOk 76 cfg76 spaceBound76 gammaNum76 gammaDen76 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg76 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound76 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim76 :
    RiscvPrefixCertificate 76 (w6Image cfg76) cycleBound76 spaceBound76 gammaNum76 gammaDen76 :=
  w6_prefix_certificate cfg76
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound76_pos)
    (hW_max := cycleBound76_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim76)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim76_all_k)

#print axioms cert_w6_dim76

end HermiteSVP.W6.TargetDim76
