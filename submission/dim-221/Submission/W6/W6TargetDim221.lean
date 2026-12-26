import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim221

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-221` Global `#1` Target (`gamma = 8964118/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim221

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim221

def cfg221 : W6Config :=
  { maxDim := 221, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum221 : Nat := 8964118
def gammaDen221 : Nat := 1000000

def cycleBound221 : Nat := w6TotalCycles cfg221 221

def spaceBound221 : Nat :=
  fixedSpaceBits 221 221 (w6Image cfg221) gammaNum221 gammaDen221 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound221_le : cycleBound221 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound221 MAX_CYCLES = true)

private theorem cycleBound221_pos : 0 < cycleBound221 := by
  unfold cycleBound221 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim221 : W6SpaceOk 221 cfg221 spaceBound221 gammaNum221 gammaDen221 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg221 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound221 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim221 :
    RiscvPrefixCertificate 221 (w6Image cfg221) cycleBound221 spaceBound221 gammaNum221 gammaDen221 :=
  w6_prefix_certificate cfg221
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound221_pos)
    (hW_max := cycleBound221_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim221)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim221_all_k)

#print axioms cert_w6_dim221

end HermiteSVP.W6.TargetDim221
