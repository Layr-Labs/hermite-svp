import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim129

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 129`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-129` Global `#1` Target (`gamma = 3967809/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim129

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim129

def cfg129 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 129, tours := 2, tInner := 25 }

def gammaNum129 : Nat := 3967809
def gammaDen129 : Nat := 1000000

def cycleBound129 : Nat := w6TotalCycles cfg129 129

def spaceBound129 : Nat :=
  fixedSpaceBits 129 129 (w6Image cfg129) gammaNum129 gammaDen129 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound129_le : cycleBound129 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound129 MAX_CYCLES = true)

private theorem cycleBound129_pos : 0 < cycleBound129 := by
  unfold cycleBound129 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim129 : W6SpaceOk 129 cfg129 spaceBound129 gammaNum129 gammaDen129 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg129 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound129 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim129 :
    RiscvPrefixCertificate 129 (w6Image cfg129) cycleBound129 spaceBound129 gammaNum129 gammaDen129 :=
  w6_prefix_certificate cfg129
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound129_pos)
    (hW_max := cycleBound129_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim129)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim129_all_k)

#print axioms cert_w6_dim129

end HermiteSVP.W6.TargetDim129
