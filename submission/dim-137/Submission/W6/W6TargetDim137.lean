import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim137

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 137`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-137` Global `#1` Target (`gamma = 4081984/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim137

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim137

def cfg137 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 137, tours := 2, tInner := 25 }

def gammaNum137 : Nat := 4081984
def gammaDen137 : Nat := 1000000

def cycleBound137 : Nat := w6TotalCycles cfg137 137

def spaceBound137 : Nat :=
  fixedSpaceBits 137 137 (w6Image cfg137) gammaNum137 gammaDen137 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound137_le : cycleBound137 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound137 MAX_CYCLES = true)

private theorem cycleBound137_pos : 0 < cycleBound137 := by
  unfold cycleBound137 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim137 : W6SpaceOk 137 cfg137 spaceBound137 gammaNum137 gammaDen137 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg137 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound137 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim137 :
    RiscvPrefixCertificate 137 (w6Image cfg137) cycleBound137 spaceBound137 gammaNum137 gammaDen137 :=
  w6_prefix_certificate cfg137
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound137_pos)
    (hW_max := cycleBound137_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim137)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim137_all_k)

#print axioms cert_w6_dim137

end HermiteSVP.W6.TargetDim137
