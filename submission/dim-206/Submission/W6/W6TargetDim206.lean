import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim206

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-206` Global `#1` Target (`gamma = 7856848/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim206

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim206

def cfg206 : W6Config :=
  { maxDim := 206, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum206 : Nat := 7856848
def gammaDen206 : Nat := 1000000

def cycleBound206 : Nat := w6TotalCycles cfg206 206

def spaceBound206 : Nat :=
  fixedSpaceBits 206 206 (w6Image cfg206) gammaNum206 gammaDen206 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound206_le : cycleBound206 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound206 MAX_CYCLES = true)

private theorem cycleBound206_pos : 0 < cycleBound206 := by
  unfold cycleBound206 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim206 : W6SpaceOk 206 cfg206 spaceBound206 gammaNum206 gammaDen206 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg206 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound206 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim206 :
    RiscvPrefixCertificate 206 (w6Image cfg206) cycleBound206 spaceBound206 gammaNum206 gammaDen206 :=
  w6_prefix_certificate cfg206
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound206_pos)
    (hW_max := cycleBound206_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim206)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim206_all_k)

#print axioms cert_w6_dim206

end HermiteSVP.W6.TargetDim206
