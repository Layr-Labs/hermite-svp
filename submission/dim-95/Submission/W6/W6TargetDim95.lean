import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim95

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-95` Global `#1` Target (`gamma = 3468126/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim95

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim95

def cfg95 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum95 : Nat := 3468126
def gammaDen95 : Nat := 1000000

def cycleBound95 : Nat := w6TotalCycles cfg95 95

def spaceBound95 : Nat :=
  fixedSpaceBits 95 95 (w6Image cfg95) gammaNum95 gammaDen95 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound95_le : cycleBound95 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound95 MAX_CYCLES = true)

private theorem cycleBound95_pos : 0 < cycleBound95 := by
  unfold cycleBound95 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim95 : W6SpaceOk 95 cfg95 spaceBound95 gammaNum95 gammaDen95 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg95 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound95 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim95 :
    RiscvPrefixCertificate 95 (w6Image cfg95) cycleBound95 spaceBound95 gammaNum95 gammaDen95 :=
  w6_prefix_certificate cfg95
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound95_pos)
    (hW_max := cycleBound95_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim95)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim95_all_k)

#print axioms cert_w6_dim95

end HermiteSVP.W6.TargetDim95
