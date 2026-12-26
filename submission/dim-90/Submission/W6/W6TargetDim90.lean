import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim90

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-90` Global `#1` Target (`gamma = 3388029/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim90

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim90

def cfg90 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum90 : Nat := 3388029
def gammaDen90 : Nat := 1000000

def cycleBound90 : Nat := w6TotalCycles cfg90 90

def spaceBound90 : Nat :=
  fixedSpaceBits 90 90 (w6Image cfg90) gammaNum90 gammaDen90 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound90_le : cycleBound90 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound90 MAX_CYCLES = true)

private theorem cycleBound90_pos : 0 < cycleBound90 := by
  unfold cycleBound90 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim90 : W6SpaceOk 90 cfg90 spaceBound90 gammaNum90 gammaDen90 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg90 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound90 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim90 :
    RiscvPrefixCertificate 90 (w6Image cfg90) cycleBound90 spaceBound90 gammaNum90 gammaDen90 :=
  w6_prefix_certificate cfg90
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound90_pos)
    (hW_max := cycleBound90_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim90)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim90_all_k)

#print axioms cert_w6_dim90

end HermiteSVP.W6.TargetDim90
