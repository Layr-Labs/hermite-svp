import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim215

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-215` Global `#1` Target (`gamma = 8512302/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim215

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim215

def cfg215 : W6Config :=
  { maxDim := 215, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum215 : Nat := 8512302
def gammaDen215 : Nat := 1000000

def cycleBound215 : Nat := w6TotalCycles cfg215 215

def spaceBound215 : Nat :=
  fixedSpaceBits 215 215 (w6Image cfg215) gammaNum215 gammaDen215 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound215_le : cycleBound215 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound215 MAX_CYCLES = true)

private theorem cycleBound215_pos : 0 < cycleBound215 := by
  unfold cycleBound215 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim215 : W6SpaceOk 215 cfg215 spaceBound215 gammaNum215 gammaDen215 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg215 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound215 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim215 :
    RiscvPrefixCertificate 215 (w6Image cfg215) cycleBound215 spaceBound215 gammaNum215 gammaDen215 :=
  w6_prefix_certificate cfg215
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound215_pos)
    (hW_max := cycleBound215_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim215)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim215_all_k)

#print axioms cert_w6_dim215

end HermiteSVP.W6.TargetDim215
