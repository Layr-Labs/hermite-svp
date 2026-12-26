import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim197

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-197` Global `#1` Target (`gamma = 7221109/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim197

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim197

def cfg197 : W6Config :=
  { maxDim := 197, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum197 : Nat := 7221109
def gammaDen197 : Nat := 1000000

def cycleBound197 : Nat := w6TotalCycles cfg197 197

def spaceBound197 : Nat :=
  fixedSpaceBits 197 197 (w6Image cfg197) gammaNum197 gammaDen197 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound197_le : cycleBound197 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound197 MAX_CYCLES = true)

private theorem cycleBound197_pos : 0 < cycleBound197 := by
  unfold cycleBound197 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim197 : W6SpaceOk 197 cfg197 spaceBound197 gammaNum197 gammaDen197 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg197 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound197 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim197 :
    RiscvPrefixCertificate 197 (w6Image cfg197) cycleBound197 spaceBound197 gammaNum197 gammaDen197 :=
  w6_prefix_certificate cfg197
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound197_pos)
    (hW_max := cycleBound197_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim197)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim197_all_k)

#print axioms cert_w6_dim197

end HermiteSVP.W6.TargetDim197
