import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim111

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-111` Global `#1` Target (`gamma = 3711802/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim111

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim111

def cfg111 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum111 : Nat := 3711802
def gammaDen111 : Nat := 1000000

def cycleBound111 : Nat := w6TotalCycles cfg111 111

def spaceBound111 : Nat :=
  fixedSpaceBits 111 111 (w6Image cfg111) gammaNum111 gammaDen111 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound111_le : cycleBound111 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound111 MAX_CYCLES = true)

private theorem cycleBound111_pos : 0 < cycleBound111 := by
  unfold cycleBound111 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim111 : W6SpaceOk 111 cfg111 spaceBound111 gammaNum111 gammaDen111 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg111 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound111 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim111 :
    RiscvPrefixCertificate 111 (w6Image cfg111) cycleBound111 spaceBound111 gammaNum111 gammaDen111 :=
  w6_prefix_certificate cfg111
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound111_pos)
    (hW_max := cycleBound111_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim111)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim111_all_k)

#print axioms cert_w6_dim111

end HermiteSVP.W6.TargetDim111
