import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim192

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 200`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-192` Global `#1` Target (`gamma = 6254971/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim192

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim192

def cfg192 : W6Config :=
  { maxDim := 192, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 200, tInner := 25 }

def gammaNum192 : Nat := 6254971
def gammaDen192 : Nat := 1000000

def cycleBound192 : Nat := w6TotalCycles cfg192 192

def spaceBound192 : Nat :=
  fixedSpaceBits 192 192 (w6Image cfg192) gammaNum192 gammaDen192 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound192_le : cycleBound192 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound192 MAX_CYCLES = true)

private theorem cycleBound192_pos : 0 < cycleBound192 := by
  unfold cycleBound192 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim192 : W6SpaceOk 192 cfg192 spaceBound192 gammaNum192 gammaDen192 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg192 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound192 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum192 gammaDen192
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim192 :
    RiscvPrefixCertificate 192 (w6Image cfg192) cycleBound192 spaceBound192 gammaNum192 gammaDen192 :=
  w6_prefix_certificate cfg192
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound192_pos)
    (hW_max := cycleBound192_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim192)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim192_all_k)

#print axioms cert_w6_dim192

end HermiteSVP.W6.TargetDim192
