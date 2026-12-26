import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim512

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 155`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-512` Global `#1` Target (`gamma = 127028/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim512

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim512

def cfg512 : W6Config :=
  { maxDim := 512, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 155, tInner := 25 }

def gammaNum512 : Nat := 127028
def gammaDen512 : Nat := 1000

def cycleBound512 : Nat := w6TotalCycles cfg512 512

def spaceBound512 : Nat :=
  fixedSpaceBits 512 512 (w6Image cfg512) gammaNum512 gammaDen512 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound512_le : cycleBound512 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound512 MAX_CYCLES = true)

private theorem cycleBound512_pos : 0 < cycleBound512 := by
  unfold cycleBound512 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim512 : W6SpaceOk 512 cfg512 spaceBound512 gammaNum512 gammaDen512 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg512 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound512 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim512 :
    RiscvPrefixCertificate 512 (w6Image cfg512) cycleBound512 spaceBound512 gammaNum512 gammaDen512 :=
  w6_prefix_certificate cfg512
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound512_pos)
    (hW_max := cycleBound512_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim512)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim512_all_k)

#print axioms cert_w6_dim512

end HermiteSVP.W6.TargetDim512
