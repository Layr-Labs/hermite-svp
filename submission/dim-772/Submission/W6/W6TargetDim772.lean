import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim772

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 92`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-772` Global `#1` Target (`gamma = 10338459/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim772

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim772

def cfg772 : W6Config :=
  { maxDim := 772, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 92, tInner := 25 }

def gammaNum772 : Nat := 10338459
def gammaDen772 : Nat := 10000

def cycleBound772 : Nat := w6TotalCycles cfg772 772

def spaceBound772 : Nat :=
  fixedSpaceBits 772 772 (w6Image cfg772) gammaNum772 gammaDen772 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound772_le : cycleBound772 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound772 MAX_CYCLES = true)

private theorem cycleBound772_pos : 0 < cycleBound772 := by
  unfold cycleBound772 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim772 : W6SpaceOk 772 cfg772 spaceBound772 gammaNum772 gammaDen772 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg772 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound772 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum772 gammaDen772
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim772 :
    RiscvPrefixCertificate 772 (w6Image cfg772) cycleBound772 spaceBound772 gammaNum772 gammaDen772 :=
  w6_prefix_certificate cfg772
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound772_pos)
    (hW_max := cycleBound772_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim772)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim772_all_k)

#print axioms cert_w6_dim772

end HermiteSVP.W6.TargetDim772
