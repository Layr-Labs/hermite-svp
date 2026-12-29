import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim826

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-826` Global `#1` Target (`gamma = 16737434/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim826

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim826

def cfg826 : W6Config :=
  { maxDim := 826, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum826 : Nat := 16737434
def gammaDen826 : Nat := 10000

def cycleBound826 : Nat := w6TotalCycles cfg826 826

def spaceBound826 : Nat :=
  fixedSpaceBits 826 826 (w6Image cfg826) gammaNum826 gammaDen826 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound826_le : cycleBound826 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound826 MAX_CYCLES = true)

private theorem cycleBound826_pos : 0 < cycleBound826 := by
  unfold cycleBound826 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim826 : W6SpaceOk 826 cfg826 spaceBound826 gammaNum826 gammaDen826 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg826 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound826 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum826 gammaDen826
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim826 :
    RiscvPrefixCertificate 826 (w6Image cfg826) cycleBound826 spaceBound826 gammaNum826 gammaDen826 :=
  w6_prefix_certificate cfg826
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound826_pos)
    (hW_max := cycleBound826_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim826)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim826_all_k)

#print axioms cert_w6_dim826

end HermiteSVP.W6.TargetDim826
