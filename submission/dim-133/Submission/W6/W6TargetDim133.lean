import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim133

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 133`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-133` Global `#1` Target (`gamma = 4025735/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim133

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim133

def cfg133 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 133, tours := 2, tInner := 25 }

def gammaNum133 : Nat := 4025735
def gammaDen133 : Nat := 1000000

def cycleBound133 : Nat := w6TotalCycles cfg133 133

def spaceBound133 : Nat :=
  fixedSpaceBits 133 133 (w6Image cfg133) gammaNum133 gammaDen133 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound133_le : cycleBound133 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound133 MAX_CYCLES = true)

private theorem cycleBound133_pos : 0 < cycleBound133 := by
  unfold cycleBound133 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim133 : W6SpaceOk 133 cfg133 spaceBound133 gammaNum133 gammaDen133 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg133 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound133 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim133 :
    RiscvPrefixCertificate 133 (w6Image cfg133) cycleBound133 spaceBound133 gammaNum133 gammaDen133 :=
  w6_prefix_certificate cfg133
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound133_pos)
    (hW_max := cycleBound133_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim133)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim133_all_k)

#print axioms cert_w6_dim133

end HermiteSVP.W6.TargetDim133
