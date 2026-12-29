import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim830

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 84`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-830` Global `#1` Target (`gamma = 17345791/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim830

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim830

def cfg830 : W6Config :=
  { maxDim := 830, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 84, tInner := 25 }

def gammaNum830 : Nat := 17345791
def gammaDen830 : Nat := 10000

def cycleBound830 : Nat := w6TotalCycles cfg830 830

def spaceBound830 : Nat :=
  fixedSpaceBits 830 830 (w6Image cfg830) gammaNum830 gammaDen830 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound830_le : cycleBound830 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound830 MAX_CYCLES = true)

private theorem cycleBound830_pos : 0 < cycleBound830 := by
  unfold cycleBound830 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim830 : W6SpaceOk 830 cfg830 spaceBound830 gammaNum830 gammaDen830 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg830 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound830 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum830 gammaDen830
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim830 :
    RiscvPrefixCertificate 830 (w6Image cfg830) cycleBound830 spaceBound830 gammaNum830 gammaDen830 :=
  w6_prefix_certificate cfg830
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound830_pos)
    (hW_max := cycleBound830_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim830)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim830_all_k)

#print axioms cert_w6_dim830

end HermiteSVP.W6.TargetDim830
