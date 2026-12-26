import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim198

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-198` Global `#1` Target (`gamma = 7291248/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim198

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim198

def cfg198 : W6Config :=
  { maxDim := 198, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum198 : Nat := 7291248
def gammaDen198 : Nat := 1000000

def cycleBound198 : Nat := w6TotalCycles cfg198 198

def spaceBound198 : Nat :=
  fixedSpaceBits 198 198 (w6Image cfg198) gammaNum198 gammaDen198 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound198_le : cycleBound198 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound198 MAX_CYCLES = true)

private theorem cycleBound198_pos : 0 < cycleBound198 := by
  unfold cycleBound198 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim198 : W6SpaceOk 198 cfg198 spaceBound198 gammaNum198 gammaDen198 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg198 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound198 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim198 :
    RiscvPrefixCertificate 198 (w6Image cfg198) cycleBound198 spaceBound198 gammaNum198 gammaDen198 :=
  w6_prefix_certificate cfg198
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound198_pos)
    (hW_max := cycleBound198_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim198)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim198_all_k)

#print axioms cert_w6_dim198

end HermiteSVP.W6.TargetDim198
