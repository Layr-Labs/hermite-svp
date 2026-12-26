import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim185

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-185` Global `#1` Target (`gamma = 6383337/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim185

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim185

def cfg185 : W6Config :=
  { maxDim := 185, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum185 : Nat := 6383337
def gammaDen185 : Nat := 1000000

def cycleBound185 : Nat := w6TotalCycles cfg185 185

def spaceBound185 : Nat :=
  fixedSpaceBits 185 185 (w6Image cfg185) gammaNum185 gammaDen185 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound185_le : cycleBound185 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound185 MAX_CYCLES = true)

private theorem cycleBound185_pos : 0 < cycleBound185 := by
  unfold cycleBound185 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim185 : W6SpaceOk 185 cfg185 spaceBound185 gammaNum185 gammaDen185 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg185 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound185 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim185 :
    RiscvPrefixCertificate 185 (w6Image cfg185) cycleBound185 spaceBound185 gammaNum185 gammaDen185 :=
  w6_prefix_certificate cfg185
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound185_pos)
    (hW_max := cycleBound185_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim185)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim185_all_k)

#print axioms cert_w6_dim185

end HermiteSVP.W6.TargetDim185
