import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim139

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 139`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-139` Global `#1` Target (`gamma = 4109753/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim139

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim139

def cfg139 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 139, tours := 2, tInner := 25 }

def gammaNum139 : Nat := 4109753
def gammaDen139 : Nat := 1000000

def cycleBound139 : Nat := w6TotalCycles cfg139 139

def spaceBound139 : Nat :=
  fixedSpaceBits 139 139 (w6Image cfg139) gammaNum139 gammaDen139 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound139_le : cycleBound139 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound139 MAX_CYCLES = true)

private theorem cycleBound139_pos : 0 < cycleBound139 := by
  unfold cycleBound139 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim139 : W6SpaceOk 139 cfg139 spaceBound139 gammaNum139 gammaDen139 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg139 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound139 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim139 :
    RiscvPrefixCertificate 139 (w6Image cfg139) cycleBound139 spaceBound139 gammaNum139 gammaDen139 :=
  w6_prefix_certificate cfg139
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound139_pos)
    (hW_max := cycleBound139_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim139)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim139_all_k)

#print axioms cert_w6_dim139

end HermiteSVP.W6.TargetDim139
