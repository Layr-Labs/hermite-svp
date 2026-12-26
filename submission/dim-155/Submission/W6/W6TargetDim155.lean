import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim155

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 155`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-155` Global `#1` Target (`gamma = 4330024/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim155

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim155

def cfg155 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 155, tours := 2, tInner := 25 }

def gammaNum155 : Nat := 4330024
def gammaDen155 : Nat := 1000000

def cycleBound155 : Nat := w6TotalCycles cfg155 155

def spaceBound155 : Nat :=
  fixedSpaceBits 155 155 (w6Image cfg155) gammaNum155 gammaDen155 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound155_le : cycleBound155 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound155 MAX_CYCLES = true)

private theorem cycleBound155_pos : 0 < cycleBound155 := by
  unfold cycleBound155 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim155 : W6SpaceOk 155 cfg155 spaceBound155 gammaNum155 gammaDen155 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg155 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound155 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim155 :
    RiscvPrefixCertificate 155 (w6Image cfg155) cycleBound155 spaceBound155 gammaNum155 gammaDen155 :=
  w6_prefix_certificate cfg155
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound155_pos)
    (hW_max := cycleBound155_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim155)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim155_all_k)

#print axioms cert_w6_dim155

end HermiteSVP.W6.TargetDim155
