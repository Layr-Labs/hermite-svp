import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1020

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 65`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-1020` Global `#1` Target (`gamma = 15168/1`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1020

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1020

def cfg1020 : W6Config :=
  { maxDim := 1020, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 65, tInner := 25 }

def gammaNum1020 : Nat := 15168
def gammaDen1020 : Nat := 1

def cycleBound1020 : Nat := w6TotalCycles cfg1020 1020

def spaceBound1020 : Nat :=
  fixedSpaceBits 1020 1020 (w6Image cfg1020) gammaNum1020 gammaDen1020 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1020_le : cycleBound1020 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1020 MAX_CYCLES = true)

private theorem cycleBound1020_pos : 0 < cycleBound1020 := by
  unfold cycleBound1020 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1020 : W6SpaceOk 1020 cfg1020 spaceBound1020 gammaNum1020 gammaDen1020 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1020 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1020 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1020 :
    RiscvPrefixCertificate 1020 (w6Image cfg1020) cycleBound1020 spaceBound1020 gammaNum1020 gammaDen1020 :=
  w6_prefix_certificate cfg1020
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1020_pos)
    (hW_max := cycleBound1020_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1020)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1020_all_k)

#print axioms cert_w6_dim1020

end HermiteSVP.W6.TargetDim1020
