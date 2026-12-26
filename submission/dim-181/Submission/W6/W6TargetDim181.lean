import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim181

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-181` Global `#1` Target (`gamma = 6102854/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim181

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim181

def cfg181 : W6Config :=
  { maxDim := 181, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum181 : Nat := 6102854
def gammaDen181 : Nat := 1000000

def cycleBound181 : Nat := w6TotalCycles cfg181 181

def spaceBound181 : Nat :=
  fixedSpaceBits 181 181 (w6Image cfg181) gammaNum181 gammaDen181 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound181_le : cycleBound181 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound181 MAX_CYCLES = true)

private theorem cycleBound181_pos : 0 < cycleBound181 := by
  unfold cycleBound181 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim181 : W6SpaceOk 181 cfg181 spaceBound181 gammaNum181 gammaDen181 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg181 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound181 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim181 :
    RiscvPrefixCertificate 181 (w6Image cfg181) cycleBound181 spaceBound181 gammaNum181 gammaDen181 :=
  w6_prefix_certificate cfg181
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound181_pos)
    (hW_max := cycleBound181_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim181)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim181_all_k)

#print axioms cert_w6_dim181

end HermiteSVP.W6.TargetDim181
