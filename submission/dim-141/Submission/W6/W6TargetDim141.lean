import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim141

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 141`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-141` Global `#1` Target (`gamma = 4137818/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim141

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim141

def cfg141 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 141, tours := 2, tInner := 25 }

def gammaNum141 : Nat := 4137818
def gammaDen141 : Nat := 1000000

def cycleBound141 : Nat := w6TotalCycles cfg141 141

def spaceBound141 : Nat :=
  fixedSpaceBits 141 141 (w6Image cfg141) gammaNum141 gammaDen141 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound141_le : cycleBound141 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound141 MAX_CYCLES = true)

private theorem cycleBound141_pos : 0 < cycleBound141 := by
  unfold cycleBound141 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim141 : W6SpaceOk 141 cfg141 spaceBound141 gammaNum141 gammaDen141 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg141 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound141 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim141 :
    RiscvPrefixCertificate 141 (w6Image cfg141) cycleBound141 spaceBound141 gammaNum141 gammaDen141 :=
  w6_prefix_certificate cfg141
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound141_pos)
    (hW_max := cycleBound141_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim141)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim141_all_k)

#print axioms cert_w6_dim141

end HermiteSVP.W6.TargetDim141
