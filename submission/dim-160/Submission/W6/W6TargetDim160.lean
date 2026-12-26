import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim160

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-160` Global `#1` Target (`gamma = 4539868/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim160

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim160

def cfg160 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum160 : Nat := 4539868
def gammaDen160 : Nat := 1000000

def cycleBound160 : Nat := w6TotalCycles cfg160 160

def spaceBound160 : Nat :=
  fixedSpaceBits 160 160 (w6Image cfg160) gammaNum160 gammaDen160 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound160_le : cycleBound160 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound160 MAX_CYCLES = true)

private theorem cycleBound160_pos : 0 < cycleBound160 := by
  unfold cycleBound160 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim160 : W6SpaceOk 160 cfg160 spaceBound160 gammaNum160 gammaDen160 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg160 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound160 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim160 :
    RiscvPrefixCertificate 160 (w6Image cfg160) cycleBound160 spaceBound160 gammaNum160 gammaDen160 :=
  w6_prefix_certificate cfg160
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound160_pos)
    (hW_max := cycleBound160_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim160)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim160_all_k)

#print axioms cert_w6_dim160

end HermiteSVP.W6.TargetDim160
