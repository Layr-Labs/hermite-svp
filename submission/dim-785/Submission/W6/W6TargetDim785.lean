import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim785

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 90`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-785` Global `#1` Target (`gamma = 11609549/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim785

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim785

def cfg785 : W6Config :=
  { maxDim := 785, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 90, tInner := 25 }

def gammaNum785 : Nat := 11609549
def gammaDen785 : Nat := 10000

def cycleBound785 : Nat := w6TotalCycles cfg785 785

def spaceBound785 : Nat :=
  fixedSpaceBits 785 785 (w6Image cfg785) gammaNum785 gammaDen785 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound785_le : cycleBound785 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound785 MAX_CYCLES = true)

private theorem cycleBound785_pos : 0 < cycleBound785 := by
  unfold cycleBound785 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim785 : W6SpaceOk 785 cfg785 spaceBound785 gammaNum785 gammaDen785 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg785 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound785 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum785 gammaDen785
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim785 :
    RiscvPrefixCertificate 785 (w6Image cfg785) cycleBound785 spaceBound785 gammaNum785 gammaDen785 :=
  w6_prefix_certificate cfg785
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound785_pos)
    (hW_max := cycleBound785_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim785)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim785_all_k)

#print axioms cert_w6_dim785

end HermiteSVP.W6.TargetDim785
