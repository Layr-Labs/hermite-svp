import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim147

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 147`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-147` Global `#1` Target (`gamma = 4221832/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim147

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim147

def cfg147 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 147, tours := 2, tInner := 25 }

def gammaNum147 : Nat := 4221832
def gammaDen147 : Nat := 1000000

def cycleBound147 : Nat := w6TotalCycles cfg147 147

def spaceBound147 : Nat :=
  fixedSpaceBits 147 147 (w6Image cfg147) gammaNum147 gammaDen147 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound147_le : cycleBound147 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound147 MAX_CYCLES = true)

private theorem cycleBound147_pos : 0 < cycleBound147 := by
  unfold cycleBound147 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim147 : W6SpaceOk 147 cfg147 spaceBound147 gammaNum147 gammaDen147 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg147 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound147 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim147 :
    RiscvPrefixCertificate 147 (w6Image cfg147) cycleBound147 spaceBound147 gammaNum147 gammaDen147 :=
  w6_prefix_certificate cfg147
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound147_pos)
    (hW_max := cycleBound147_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim147)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim147_all_k)

#print axioms cert_w6_dim147

end HermiteSVP.W6.TargetDim147
