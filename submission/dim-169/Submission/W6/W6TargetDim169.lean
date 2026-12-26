import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim169

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-169` Global `#1` Target (`gamma = 5239309/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim169

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim169

def cfg169 : W6Config :=
  { maxDim := 169, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum169 : Nat := 5239309
def gammaDen169 : Nat := 1000000

def cycleBound169 : Nat := w6TotalCycles cfg169 169

def spaceBound169 : Nat :=
  fixedSpaceBits 169 169 (w6Image cfg169) gammaNum169 gammaDen169 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound169_le : cycleBound169 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound169 MAX_CYCLES = true)

private theorem cycleBound169_pos : 0 < cycleBound169 := by
  unfold cycleBound169 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim169 : W6SpaceOk 169 cfg169 spaceBound169 gammaNum169 gammaDen169 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg169 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound169 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim169 :
    RiscvPrefixCertificate 169 (w6Image cfg169) cycleBound169 spaceBound169 gammaNum169 gammaDen169 :=
  w6_prefix_certificate cfg169
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound169_pos)
    (hW_max := cycleBound169_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim169)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim169_all_k)

#print axioms cert_w6_dim169

end HermiteSVP.W6.TargetDim169
