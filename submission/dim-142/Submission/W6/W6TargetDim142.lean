import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim142

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 142`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-142` Global `#1` Target (`gamma = 4151237/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim142

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim142

def cfg142 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 142, tours := 2, tInner := 25 }

def gammaNum142 : Nat := 4151237
def gammaDen142 : Nat := 1000000

def cycleBound142 : Nat := w6TotalCycles cfg142 142

def spaceBound142 : Nat :=
  fixedSpaceBits 142 142 (w6Image cfg142) gammaNum142 gammaDen142 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound142_le : cycleBound142 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound142 MAX_CYCLES = true)

private theorem cycleBound142_pos : 0 < cycleBound142 := by
  unfold cycleBound142 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim142 : W6SpaceOk 142 cfg142 spaceBound142 gammaNum142 gammaDen142 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg142 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound142 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim142 :
    RiscvPrefixCertificate 142 (w6Image cfg142) cycleBound142 spaceBound142 gammaNum142 gammaDen142 :=
  w6_prefix_certificate cfg142
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound142_pos)
    (hW_max := cycleBound142_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim142)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim142_all_k)

#print axioms cert_w6_dim142

end HermiteSVP.W6.TargetDim142
