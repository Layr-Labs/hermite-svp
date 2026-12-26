import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim145

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 145`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-145` Global `#1` Target (`gamma = 4193400/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim145

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim145

def cfg145 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 145, tours := 2, tInner := 25 }

def gammaNum145 : Nat := 4193400
def gammaDen145 : Nat := 1000000

def cycleBound145 : Nat := w6TotalCycles cfg145 145

def spaceBound145 : Nat :=
  fixedSpaceBits 145 145 (w6Image cfg145) gammaNum145 gammaDen145 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound145_le : cycleBound145 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound145 MAX_CYCLES = true)

private theorem cycleBound145_pos : 0 < cycleBound145 := by
  unfold cycleBound145 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim145 : W6SpaceOk 145 cfg145 spaceBound145 gammaNum145 gammaDen145 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg145 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound145 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim145 :
    RiscvPrefixCertificate 145 (w6Image cfg145) cycleBound145 spaceBound145 gammaNum145 gammaDen145 :=
  w6_prefix_certificate cfg145
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound145_pos)
    (hW_max := cycleBound145_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim145)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim145_all_k)

#print axioms cert_w6_dim145

end HermiteSVP.W6.TargetDim145
