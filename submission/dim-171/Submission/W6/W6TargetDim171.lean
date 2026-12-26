import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim171

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-171` Global `#1` Target (`gamma = 5386847/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim171

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim171

def cfg171 : W6Config :=
  { maxDim := 171, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum171 : Nat := 5386847
def gammaDen171 : Nat := 1000000

def cycleBound171 : Nat := w6TotalCycles cfg171 171

def spaceBound171 : Nat :=
  fixedSpaceBits 171 171 (w6Image cfg171) gammaNum171 gammaDen171 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound171_le : cycleBound171 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound171 MAX_CYCLES = true)

private theorem cycleBound171_pos : 0 < cycleBound171 := by
  unfold cycleBound171 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim171 : W6SpaceOk 171 cfg171 spaceBound171 gammaNum171 gammaDen171 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg171 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound171 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim171 :
    RiscvPrefixCertificate 171 (w6Image cfg171) cycleBound171 spaceBound171 gammaNum171 gammaDen171 :=
  w6_prefix_certificate cfg171
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound171_pos)
    (hW_max := cycleBound171_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim171)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim171_all_k)

#print axioms cert_w6_dim171

end HermiteSVP.W6.TargetDim171
