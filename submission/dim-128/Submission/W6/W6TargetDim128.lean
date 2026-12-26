import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim128

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 128`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-128` Global `#1` Target (`gamma = 3954111/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim128

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim128

def cfg128 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 128, tours := 2, tInner := 25 }

def gammaNum128 : Nat := 3954111
def gammaDen128 : Nat := 1000000

def cycleBound128 : Nat := w6TotalCycles cfg128 128

def spaceBound128 : Nat :=
  fixedSpaceBits 128 128 (w6Image cfg128) gammaNum128 gammaDen128 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound128_le : cycleBound128 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound128 MAX_CYCLES = true)

private theorem cycleBound128_pos : 0 < cycleBound128 := by
  unfold cycleBound128 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim128 : W6SpaceOk 128 cfg128 spaceBound128 gammaNum128 gammaDen128 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg128 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound128 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim128 :
    RiscvPrefixCertificate 128 (w6Image cfg128) cycleBound128 spaceBound128 gammaNum128 gammaDen128 :=
  w6_prefix_certificate cfg128
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound128_pos)
    (hW_max := cycleBound128_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim128)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim128_all_k)

#print axioms cert_w6_dim128

end HermiteSVP.W6.TargetDim128
