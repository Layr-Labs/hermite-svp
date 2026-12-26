import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim199

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-199` Global `#1` Target (`gamma = 7361460/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim199

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim199

def cfg199 : W6Config :=
  { maxDim := 199, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum199 : Nat := 7361460
def gammaDen199 : Nat := 1000000

def cycleBound199 : Nat := w6TotalCycles cfg199 199

def spaceBound199 : Nat :=
  fixedSpaceBits 199 199 (w6Image cfg199) gammaNum199 gammaDen199 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound199_le : cycleBound199 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound199 MAX_CYCLES = true)

private theorem cycleBound199_pos : 0 < cycleBound199 := by
  unfold cycleBound199 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim199 : W6SpaceOk 199 cfg199 spaceBound199 gammaNum199 gammaDen199 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg199 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound199 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim199 :
    RiscvPrefixCertificate 199 (w6Image cfg199) cycleBound199 spaceBound199 gammaNum199 gammaDen199 :=
  w6_prefix_certificate cfg199
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound199_pos)
    (hW_max := cycleBound199_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim199)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim199_all_k)

#print axioms cert_w6_dim199

end HermiteSVP.W6.TargetDim199
