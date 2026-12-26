import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim150

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 150`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-150` Global `#1` Target (`gamma = 4262417/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim150

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim150

def cfg150 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 150, tours := 2, tInner := 25 }

def gammaNum150 : Nat := 4262417
def gammaDen150 : Nat := 1000000

def cycleBound150 : Nat := w6TotalCycles cfg150 150

def spaceBound150 : Nat :=
  fixedSpaceBits 150 150 (w6Image cfg150) gammaNum150 gammaDen150 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound150_le : cycleBound150 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound150 MAX_CYCLES = true)

private theorem cycleBound150_pos : 0 < cycleBound150 := by
  unfold cycleBound150 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim150 : W6SpaceOk 150 cfg150 spaceBound150 gammaNum150 gammaDen150 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg150 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound150 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim150 :
    RiscvPrefixCertificate 150 (w6Image cfg150) cycleBound150 spaceBound150 gammaNum150 gammaDen150 :=
  w6_prefix_certificate cfg150
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound150_pos)
    (hW_max := cycleBound150_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim150)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim150_all_k)

#print axioms cert_w6_dim150

end HermiteSVP.W6.TargetDim150
