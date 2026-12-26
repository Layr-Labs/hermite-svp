import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim164

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-164` Global `#1` Target (`gamma = 4859836/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim164

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim164

def cfg164 : W6Config :=
  { maxDim := 164, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum164 : Nat := 4859836
def gammaDen164 : Nat := 1000000

def cycleBound164 : Nat := w6TotalCycles cfg164 164

def spaceBound164 : Nat :=
  fixedSpaceBits 164 164 (w6Image cfg164) gammaNum164 gammaDen164 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound164_le : cycleBound164 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound164 MAX_CYCLES = true)

private theorem cycleBound164_pos : 0 < cycleBound164 := by
  unfold cycleBound164 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim164 : W6SpaceOk 164 cfg164 spaceBound164 gammaNum164 gammaDen164 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg164 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound164 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim164 :
    RiscvPrefixCertificate 164 (w6Image cfg164) cycleBound164 spaceBound164 gammaNum164 gammaDen164 :=
  w6_prefix_certificate cfg164
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound164_pos)
    (hW_max := cycleBound164_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim164)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim164_all_k)

#print axioms cert_w6_dim164

end HermiteSVP.W6.TargetDim164
