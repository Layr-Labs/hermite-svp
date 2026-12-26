import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim218

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-218` Global `#1` Target (`gamma = 8736496/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim218

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim218

def cfg218 : W6Config :=
  { maxDim := 218, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum218 : Nat := 8736496
def gammaDen218 : Nat := 1000000

def cycleBound218 : Nat := w6TotalCycles cfg218 218

def spaceBound218 : Nat :=
  fixedSpaceBits 218 218 (w6Image cfg218) gammaNum218 gammaDen218 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound218_le : cycleBound218 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound218 MAX_CYCLES = true)

private theorem cycleBound218_pos : 0 < cycleBound218 := by
  unfold cycleBound218 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim218 : W6SpaceOk 218 cfg218 spaceBound218 gammaNum218 gammaDen218 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg218 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound218 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim218 :
    RiscvPrefixCertificate 218 (w6Image cfg218) cycleBound218 spaceBound218 gammaNum218 gammaDen218 :=
  w6_prefix_certificate cfg218
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound218_pos)
    (hW_max := cycleBound218_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim218)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim218_all_k)

#print axioms cert_w6_dim218

end HermiteSVP.W6.TargetDim218
