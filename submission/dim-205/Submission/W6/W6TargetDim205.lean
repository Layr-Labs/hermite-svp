import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim205

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-205` Global `#1` Target (`gamma = 7785552/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim205

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim205

def cfg205 : W6Config :=
  { maxDim := 205, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum205 : Nat := 7785552
def gammaDen205 : Nat := 1000000

def cycleBound205 : Nat := w6TotalCycles cfg205 205

def spaceBound205 : Nat :=
  fixedSpaceBits 205 205 (w6Image cfg205) gammaNum205 gammaDen205 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound205_le : cycleBound205 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound205 MAX_CYCLES = true)

private theorem cycleBound205_pos : 0 < cycleBound205 := by
  unfold cycleBound205 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim205 : W6SpaceOk 205 cfg205 spaceBound205 gammaNum205 gammaDen205 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg205 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound205 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim205 :
    RiscvPrefixCertificate 205 (w6Image cfg205) cycleBound205 spaceBound205 gammaNum205 gammaDen205 :=
  w6_prefix_certificate cfg205
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound205_pos)
    (hW_max := cycleBound205_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim205)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim205_all_k)

#print axioms cert_w6_dim205

end HermiteSVP.W6.TargetDim205
