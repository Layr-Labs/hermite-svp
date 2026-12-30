import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim915

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 75`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-915` Global `#1` Target (`gamma = 37056865/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim915

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim915

def cfg915 : W6Config :=
  { maxDim := 915, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 75, tInner := 25 }

def gammaNum915 : Nat := 37056865
def gammaDen915 : Nat := 10000

def cycleBound915 : Nat := w6TotalCycles cfg915 915

def spaceBound915 : Nat :=
  fixedSpaceBits 915 915 (w6Image cfg915) gammaNum915 gammaDen915 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound915_le : cycleBound915 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound915 MAX_CYCLES = true)

private theorem cycleBound915_pos : 0 < cycleBound915 := by
  unfold cycleBound915 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim915 : W6SpaceOk 915 cfg915 spaceBound915 gammaNum915 gammaDen915 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg915 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound915 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum915 gammaDen915
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim915 :
    RiscvPrefixCertificate 915 (w6Image cfg915) cycleBound915 spaceBound915 gammaNum915 gammaDen915 :=
  w6_prefix_certificate cfg915
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound915_pos)
    (hW_max := cycleBound915_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim915)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim915_all_k)

#print axioms cert_w6_dim915

end HermiteSVP.W6.TargetDim915
