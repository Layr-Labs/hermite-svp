import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim818

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 86`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-818` Global `#1` Target (`gamma = 15584160/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim818

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim818

def cfg818 : W6Config :=
  { maxDim := 818, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 86, tInner := 25 }

def gammaNum818 : Nat := 15584160
def gammaDen818 : Nat := 10000

def cycleBound818 : Nat := w6TotalCycles cfg818 818

def spaceBound818 : Nat :=
  fixedSpaceBits 818 818 (w6Image cfg818) gammaNum818 gammaDen818 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound818_le : cycleBound818 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound818 MAX_CYCLES = true)

private theorem cycleBound818_pos : 0 < cycleBound818 := by
  unfold cycleBound818 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim818 : W6SpaceOk 818 cfg818 spaceBound818 gammaNum818 gammaDen818 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg818 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound818 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum818 gammaDen818
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim818 :
    RiscvPrefixCertificate 818 (w6Image cfg818) cycleBound818 spaceBound818 gammaNum818 gammaDen818 :=
  w6_prefix_certificate cfg818
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound818_pos)
    (hW_max := cycleBound818_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim818)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim818_all_k)

#print axioms cert_w6_dim818

end HermiteSVP.W6.TargetDim818
