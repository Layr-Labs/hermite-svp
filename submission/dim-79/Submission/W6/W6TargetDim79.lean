import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim79

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-79` Global `#1` Target (`gamma = 3204040/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim79

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim79

def cfg79 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum79 : Nat := 3204040
def gammaDen79 : Nat := 1000000

def cycleBound79 : Nat := w6TotalCycles cfg79 79

def spaceBound79 : Nat :=
  fixedSpaceBits 79 79 (w6Image cfg79) gammaNum79 gammaDen79 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound79_le : cycleBound79 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound79 MAX_CYCLES = true)

private theorem cycleBound79_pos : 0 < cycleBound79 := by
  unfold cycleBound79 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim79 : W6SpaceOk 79 cfg79 spaceBound79 gammaNum79 gammaDen79 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg79 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound79 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim79 :
    RiscvPrefixCertificate 79 (w6Image cfg79) cycleBound79 spaceBound79 gammaNum79 gammaDen79 :=
  w6_prefix_certificate cfg79
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound79_pos)
    (hW_max := cycleBound79_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim79)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim79_all_k)

#print axioms cert_w6_dim79

end HermiteSVP.W6.TargetDim79
