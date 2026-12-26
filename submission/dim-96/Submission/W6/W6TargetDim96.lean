import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim96

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-96` Global `#1` Target (`gamma = 3483628/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim96

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim96

def cfg96 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum96 : Nat := 3483628
def gammaDen96 : Nat := 1000000

def cycleBound96 : Nat := w6TotalCycles cfg96 96

def spaceBound96 : Nat :=
  fixedSpaceBits 96 96 (w6Image cfg96) gammaNum96 gammaDen96 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound96_le : cycleBound96 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound96 MAX_CYCLES = true)

private theorem cycleBound96_pos : 0 < cycleBound96 := by
  unfold cycleBound96 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim96 : W6SpaceOk 96 cfg96 spaceBound96 gammaNum96 gammaDen96 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg96 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound96 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim96 :
    RiscvPrefixCertificate 96 (w6Image cfg96) cycleBound96 spaceBound96 gammaNum96 gammaDen96 :=
  w6_prefix_certificate cfg96
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound96_pos)
    (hW_max := cycleBound96_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim96)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim96_all_k)

#print axioms cert_w6_dim96

end HermiteSVP.W6.TargetDim96
