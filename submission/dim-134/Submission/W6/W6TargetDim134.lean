import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim134

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 134`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-134` Global `#1` Target (`gamma = 4039564/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim134

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim134

def cfg134 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 134, tours := 2, tInner := 25 }

def gammaNum134 : Nat := 4039564
def gammaDen134 : Nat := 1000000

def cycleBound134 : Nat := w6TotalCycles cfg134 134

def spaceBound134 : Nat :=
  fixedSpaceBits 134 134 (w6Image cfg134) gammaNum134 gammaDen134 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound134_le : cycleBound134 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound134 MAX_CYCLES = true)

private theorem cycleBound134_pos : 0 < cycleBound134 := by
  unfold cycleBound134 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim134 : W6SpaceOk 134 cfg134 spaceBound134 gammaNum134 gammaDen134 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg134 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound134 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim134 :
    RiscvPrefixCertificate 134 (w6Image cfg134) cycleBound134 spaceBound134 gammaNum134 gammaDen134 :=
  w6_prefix_certificate cfg134
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound134_pos)
    (hW_max := cycleBound134_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim134)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim134_all_k)

#print axioms cert_w6_dim134

end HermiteSVP.W6.TargetDim134
