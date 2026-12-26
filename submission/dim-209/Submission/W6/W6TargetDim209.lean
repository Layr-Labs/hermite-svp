import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim209

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-209` Global `#1` Target (`gamma = 8072821/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim209

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim209

def cfg209 : W6Config :=
  { maxDim := 209, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum209 : Nat := 8072821
def gammaDen209 : Nat := 1000000

def cycleBound209 : Nat := w6TotalCycles cfg209 209

def spaceBound209 : Nat :=
  fixedSpaceBits 209 209 (w6Image cfg209) gammaNum209 gammaDen209 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound209_le : cycleBound209 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound209 MAX_CYCLES = true)

private theorem cycleBound209_pos : 0 < cycleBound209 := by
  unfold cycleBound209 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim209 : W6SpaceOk 209 cfg209 spaceBound209 gammaNum209 gammaDen209 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg209 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound209 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim209 :
    RiscvPrefixCertificate 209 (w6Image cfg209) cycleBound209 spaceBound209 gammaNum209 gammaDen209 :=
  w6_prefix_certificate cfg209
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound209_pos)
    (hW_max := cycleBound209_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim209)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim209_all_k)

#print axioms cert_w6_dim209

end HermiteSVP.W6.TargetDim209
