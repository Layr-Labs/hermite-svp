import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim182

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-182` Global `#1` Target (`gamma = 6173169/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim182

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim182

def cfg182 : W6Config :=
  { maxDim := 182, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum182 : Nat := 6173169
def gammaDen182 : Nat := 1000000

def cycleBound182 : Nat := w6TotalCycles cfg182 182

def spaceBound182 : Nat :=
  fixedSpaceBits 182 182 (w6Image cfg182) gammaNum182 gammaDen182 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound182_le : cycleBound182 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound182 MAX_CYCLES = true)

private theorem cycleBound182_pos : 0 < cycleBound182 := by
  unfold cycleBound182 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim182 : W6SpaceOk 182 cfg182 spaceBound182 gammaNum182 gammaDen182 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg182 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound182 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim182 :
    RiscvPrefixCertificate 182 (w6Image cfg182) cycleBound182 spaceBound182 gammaNum182 gammaDen182 :=
  w6_prefix_certificate cfg182
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound182_pos)
    (hW_max := cycleBound182_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim182)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim182_all_k)

#print axioms cert_w6_dim182

end HermiteSVP.W6.TargetDim182
