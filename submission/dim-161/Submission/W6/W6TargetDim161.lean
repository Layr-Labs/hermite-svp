import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim161

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-161` Global `#1` Target (`gamma = 4621727/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim161

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim161

def cfg161 : W6Config :=
  { maxDim := 161, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum161 : Nat := 4621727
def gammaDen161 : Nat := 1000000

def cycleBound161 : Nat := w6TotalCycles cfg161 161

def spaceBound161 : Nat :=
  fixedSpaceBits 161 161 (w6Image cfg161) gammaNum161 gammaDen161 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound161_le : cycleBound161 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound161 MAX_CYCLES = true)

private theorem cycleBound161_pos : 0 < cycleBound161 := by
  unfold cycleBound161 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim161 : W6SpaceOk 161 cfg161 spaceBound161 gammaNum161 gammaDen161 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg161 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound161 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim161 :
    RiscvPrefixCertificate 161 (w6Image cfg161) cycleBound161 spaceBound161 gammaNum161 gammaDen161 :=
  w6_prefix_certificate cfg161
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound161_pos)
    (hW_max := cycleBound161_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim161)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim161_all_k)

#print axioms cert_w6_dim161

end HermiteSVP.W6.TargetDim161
