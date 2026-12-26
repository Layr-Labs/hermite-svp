import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1000

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 66`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-1000` Global `#1` Target (`gamma = 12430/1`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1000

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1000

def cfg1000 : W6Config :=
  { maxDim := 1000, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 66, tInner := 25 }

def gammaNum1000 : Nat := 12430
def gammaDen1000 : Nat := 1

def cycleBound1000 : Nat := w6TotalCycles cfg1000 1000

def spaceBound1000 : Nat :=
  fixedSpaceBits 1000 1000 (w6Image cfg1000) gammaNum1000 gammaDen1000 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1000_le : cycleBound1000 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1000 MAX_CYCLES = true)

private theorem cycleBound1000_pos : 0 < cycleBound1000 := by
  unfold cycleBound1000 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1000 : W6SpaceOk 1000 cfg1000 spaceBound1000 gammaNum1000 gammaDen1000 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1000 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1000 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1000 :
    RiscvPrefixCertificate 1000 (w6Image cfg1000) cycleBound1000 spaceBound1000 gammaNum1000 gammaDen1000 :=
  w6_prefix_certificate cfg1000
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1000_pos)
    (hW_max := cycleBound1000_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1000)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1000_all_k)

#print axioms cert_w6_dim1000

end HermiteSVP.W6.TargetDim1000
