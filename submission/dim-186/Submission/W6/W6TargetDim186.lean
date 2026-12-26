import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim186

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-186` Global `#1` Target (`gamma = 6453197/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim186

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim186

def cfg186 : W6Config :=
  { maxDim := 186, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum186 : Nat := 6453197
def gammaDen186 : Nat := 1000000

def cycleBound186 : Nat := w6TotalCycles cfg186 186

def spaceBound186 : Nat :=
  fixedSpaceBits 186 186 (w6Image cfg186) gammaNum186 gammaDen186 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound186_le : cycleBound186 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound186 MAX_CYCLES = true)

private theorem cycleBound186_pos : 0 < cycleBound186 := by
  unfold cycleBound186 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim186 : W6SpaceOk 186 cfg186 spaceBound186 gammaNum186 gammaDen186 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg186 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound186 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim186 :
    RiscvPrefixCertificate 186 (w6Image cfg186) cycleBound186 spaceBound186 gammaNum186 gammaDen186 :=
  w6_prefix_certificate cfg186
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound186_pos)
    (hW_max := cycleBound186_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim186)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim186_all_k)

#print axioms cert_w6_dim186

end HermiteSVP.W6.TargetDim186
