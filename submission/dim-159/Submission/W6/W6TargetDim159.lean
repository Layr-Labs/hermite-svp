import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim159

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-159` Global `#1` Target (`gamma = 4456545/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim159

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim159

def cfg159 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum159 : Nat := 4456545
def gammaDen159 : Nat := 1000000

def cycleBound159 : Nat := w6TotalCycles cfg159 159

def spaceBound159 : Nat :=
  fixedSpaceBits 159 159 (w6Image cfg159) gammaNum159 gammaDen159 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound159_le : cycleBound159 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound159 MAX_CYCLES = true)

private theorem cycleBound159_pos : 0 < cycleBound159 := by
  unfold cycleBound159 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim159 : W6SpaceOk 159 cfg159 spaceBound159 gammaNum159 gammaDen159 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg159 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound159 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim159 :
    RiscvPrefixCertificate 159 (w6Image cfg159) cycleBound159 spaceBound159 gammaNum159 gammaDen159 :=
  w6_prefix_certificate cfg159
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound159_pos)
    (hW_max := cycleBound159_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim159)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim159_all_k)

#print axioms cert_w6_dim159

end HermiteSVP.W6.TargetDim159
