import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim208

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-208` Global `#1` Target (`gamma = 8000581/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim208

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim208

def cfg208 : W6Config :=
  { maxDim := 208, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum208 : Nat := 8000581
def gammaDen208 : Nat := 1000000

def cycleBound208 : Nat := w6TotalCycles cfg208 208

def spaceBound208 : Nat :=
  fixedSpaceBits 208 208 (w6Image cfg208) gammaNum208 gammaDen208 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound208_le : cycleBound208 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound208 MAX_CYCLES = true)

private theorem cycleBound208_pos : 0 < cycleBound208 := by
  unfold cycleBound208 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim208 : W6SpaceOk 208 cfg208 spaceBound208 gammaNum208 gammaDen208 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg208 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound208 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim208 :
    RiscvPrefixCertificate 208 (w6Image cfg208) cycleBound208 spaceBound208 gammaNum208 gammaDen208 :=
  w6_prefix_certificate cfg208
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound208_pos)
    (hW_max := cycleBound208_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim208)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim208_all_k)

#print axioms cert_w6_dim208

end HermiteSVP.W6.TargetDim208
