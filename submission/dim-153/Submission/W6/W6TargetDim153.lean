import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim153

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 153`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-153` Global `#1` Target (`gamma = 4302993/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim153

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim153

def cfg153 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 153, tours := 2, tInner := 25 }

def gammaNum153 : Nat := 4302993
def gammaDen153 : Nat := 1000000

def cycleBound153 : Nat := w6TotalCycles cfg153 153

def spaceBound153 : Nat :=
  fixedSpaceBits 153 153 (w6Image cfg153) gammaNum153 gammaDen153 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound153_le : cycleBound153 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound153 MAX_CYCLES = true)

private theorem cycleBound153_pos : 0 < cycleBound153 := by
  unfold cycleBound153 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim153 : W6SpaceOk 153 cfg153 spaceBound153 gammaNum153 gammaDen153 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg153 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound153 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim153 :
    RiscvPrefixCertificate 153 (w6Image cfg153) cycleBound153 spaceBound153 gammaNum153 gammaDen153 :=
  w6_prefix_certificate cfg153
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound153_pos)
    (hW_max := cycleBound153_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim153)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim153_all_k)

#print axioms cert_w6_dim153

end HermiteSVP.W6.TargetDim153
