import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim212

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-212` Global `#1` Target (`gamma = 8291192/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim212

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim212

def cfg212 : W6Config :=
  { maxDim := 212, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum212 : Nat := 8291192
def gammaDen212 : Nat := 1000000

def cycleBound212 : Nat := w6TotalCycles cfg212 212

def spaceBound212 : Nat :=
  fixedSpaceBits 212 212 (w6Image cfg212) gammaNum212 gammaDen212 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound212_le : cycleBound212 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound212 MAX_CYCLES = true)

private theorem cycleBound212_pos : 0 < cycleBound212 := by
  unfold cycleBound212 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim212 : W6SpaceOk 212 cfg212 spaceBound212 gammaNum212 gammaDen212 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg212 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound212 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim212 :
    RiscvPrefixCertificate 212 (w6Image cfg212) cycleBound212 spaceBound212 gammaNum212 gammaDen212 :=
  w6_prefix_certificate cfg212
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound212_pos)
    (hW_max := cycleBound212_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim212)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim212_all_k)

#print axioms cert_w6_dim212

end HermiteSVP.W6.TargetDim212
