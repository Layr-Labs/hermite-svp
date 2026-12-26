import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim188

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-188` Global `#1` Target (`gamma = 6592787/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim188

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim188

def cfg188 : W6Config :=
  { maxDim := 188, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum188 : Nat := 6592787
def gammaDen188 : Nat := 1000000

def cycleBound188 : Nat := w6TotalCycles cfg188 188

def spaceBound188 : Nat :=
  fixedSpaceBits 188 188 (w6Image cfg188) gammaNum188 gammaDen188 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound188_le : cycleBound188 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound188 MAX_CYCLES = true)

private theorem cycleBound188_pos : 0 < cycleBound188 := by
  unfold cycleBound188 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim188 : W6SpaceOk 188 cfg188 spaceBound188 gammaNum188 gammaDen188 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg188 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound188 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim188 :
    RiscvPrefixCertificate 188 (w6Image cfg188) cycleBound188 spaceBound188 gammaNum188 gammaDen188 :=
  w6_prefix_certificate cfg188
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound188_pos)
    (hW_max := cycleBound188_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim188)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim188_all_k)

#print axioms cert_w6_dim188

end HermiteSVP.W6.TargetDim188
