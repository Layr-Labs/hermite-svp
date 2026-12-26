import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim127

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 127`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-127` Global `#1` Target (`gamma = 3939811/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim127

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim127

def cfg127 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 127, tours := 2, tInner := 25 }

def gammaNum127 : Nat := 3939811
def gammaDen127 : Nat := 1000000

def cycleBound127 : Nat := w6TotalCycles cfg127 127

def spaceBound127 : Nat :=
  fixedSpaceBits 127 127 (w6Image cfg127) gammaNum127 gammaDen127 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound127_le : cycleBound127 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound127 MAX_CYCLES = true)

private theorem cycleBound127_pos : 0 < cycleBound127 := by
  unfold cycleBound127 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim127 : W6SpaceOk 127 cfg127 spaceBound127 gammaNum127 gammaDen127 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg127 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound127 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim127 :
    RiscvPrefixCertificate 127 (w6Image cfg127) cycleBound127 spaceBound127 gammaNum127 gammaDen127 :=
  w6_prefix_certificate cfg127
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound127_pos)
    (hW_max := cycleBound127_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim127)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim127_all_k)

#print axioms cert_w6_dim127

end HermiteSVP.W6.TargetDim127
