import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim757

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 95`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-757` Global `#1` Target (`gamma = 9043598/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim757

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim757

def cfg757 : W6Config :=
  { maxDim := 757, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 95, tInner := 25 }

def gammaNum757 : Nat := 9043598
def gammaDen757 : Nat := 10000

def cycleBound757 : Nat := w6TotalCycles cfg757 757

def spaceBound757 : Nat :=
  fixedSpaceBits 757 757 (w6Image cfg757) gammaNum757 gammaDen757 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound757_le : cycleBound757 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound757 MAX_CYCLES = true)

private theorem cycleBound757_pos : 0 < cycleBound757 := by
  unfold cycleBound757 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim757 : W6SpaceOk 757 cfg757 spaceBound757 gammaNum757 gammaDen757 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg757 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound757 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum757 gammaDen757
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim757 :
    RiscvPrefixCertificate 757 (w6Image cfg757) cycleBound757 spaceBound757 gammaNum757 gammaDen757 :=
  w6_prefix_certificate cfg757
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound757_pos)
    (hW_max := cycleBound757_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim757)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim757_all_k)

#print axioms cert_w6_dim757

end HermiteSVP.W6.TargetDim757
