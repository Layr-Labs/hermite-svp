import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim987

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-987` Global `#1` Target (`gamma = 70788505/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim987

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim987

def cfg987 : W6Config :=
  { maxDim := 987, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum987 : Nat := 70788505
def gammaDen987 : Nat := 10000

def cycleBound987 : Nat := w6TotalCycles cfg987 987

def spaceBound987 : Nat :=
  fixedSpaceBits 987 987 (w6Image cfg987) gammaNum987 gammaDen987 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound987_le : cycleBound987 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound987 MAX_CYCLES = true)

private theorem cycleBound987_pos : 0 < cycleBound987 := by
  unfold cycleBound987 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim987 : W6SpaceOk 987 cfg987 spaceBound987 gammaNum987 gammaDen987 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg987 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound987 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum987 gammaDen987
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim987 :
    RiscvPrefixCertificate 987 (w6Image cfg987) cycleBound987 spaceBound987 gammaNum987 gammaDen987 :=
  w6_prefix_certificate cfg987
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound987_pos)
    (hW_max := cycleBound987_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim987)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim987_all_k)

#print axioms cert_w6_dim987

end HermiteSVP.W6.TargetDim987
