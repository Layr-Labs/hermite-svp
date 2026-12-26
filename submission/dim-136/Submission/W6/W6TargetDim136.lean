import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim136

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 136`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-136` Global `#1` Target (`gamma = 4067853/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim136

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim136

def cfg136 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 136, tours := 2, tInner := 25 }

def gammaNum136 : Nat := 4067853
def gammaDen136 : Nat := 1000000

def cycleBound136 : Nat := w6TotalCycles cfg136 136

def spaceBound136 : Nat :=
  fixedSpaceBits 136 136 (w6Image cfg136) gammaNum136 gammaDen136 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound136_le : cycleBound136 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound136 MAX_CYCLES = true)

private theorem cycleBound136_pos : 0 < cycleBound136 := by
  unfold cycleBound136 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim136 : W6SpaceOk 136 cfg136 spaceBound136 gammaNum136 gammaDen136 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg136 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound136 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim136 :
    RiscvPrefixCertificate 136 (w6Image cfg136) cycleBound136 spaceBound136 gammaNum136 gammaDen136 :=
  w6_prefix_certificate cfg136
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound136_pos)
    (hW_max := cycleBound136_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim136)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim136_all_k)

#print axioms cert_w6_dim136

end HermiteSVP.W6.TargetDim136
