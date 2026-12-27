import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim98

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-98` Global `#1` Target (`gamma = 3515220/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim98

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim98

def cfg98 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum98 : Nat := 3515220
def gammaDen98 : Nat := 1000000

def cycleBound98 : Nat := w6TotalCycles cfg98 98

def spaceBound98 : Nat :=
  fixedSpaceBits 98 98 (w6Image cfg98) gammaNum98 gammaDen98 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound98_le : cycleBound98 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound98 MAX_CYCLES = true)

private theorem cycleBound98_pos : 0 < cycleBound98 := by
  unfold cycleBound98 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim98 : W6SpaceOk 98 cfg98 spaceBound98 gammaNum98 gammaDen98 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg98 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound98 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim98 :
    RiscvPrefixCertificate 98 (w6Image cfg98) cycleBound98 spaceBound98 gammaNum98 gammaDen98 :=
  w6_prefix_certificate cfg98
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound98_pos)
    (hW_max := cycleBound98_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim98)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim98_all_k)

#print axioms cert_w6_dim98

end HermiteSVP.W6.TargetDim98
