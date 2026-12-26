import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim132

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 132`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-132` Global `#1` Target (`gamma = 4010968/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim132

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim132

def cfg132 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 132, tours := 2, tInner := 25 }

def gammaNum132 : Nat := 4010968
def gammaDen132 : Nat := 1000000

def cycleBound132 : Nat := w6TotalCycles cfg132 132

def spaceBound132 : Nat :=
  fixedSpaceBits 132 132 (w6Image cfg132) gammaNum132 gammaDen132 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound132_le : cycleBound132 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound132 MAX_CYCLES = true)

private theorem cycleBound132_pos : 0 < cycleBound132 := by
  unfold cycleBound132 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim132 : W6SpaceOk 132 cfg132 spaceBound132 gammaNum132 gammaDen132 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg132 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound132 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim132 :
    RiscvPrefixCertificate 132 (w6Image cfg132) cycleBound132 spaceBound132 gammaNum132 gammaDen132 :=
  w6_prefix_certificate cfg132
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound132_pos)
    (hW_max := cycleBound132_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim132)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim132_all_k)

#print axioms cert_w6_dim132

end HermiteSVP.W6.TargetDim132
