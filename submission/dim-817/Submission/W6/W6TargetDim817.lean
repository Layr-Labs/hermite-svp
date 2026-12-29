import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim817

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 86`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-817` Global `#1` Target (`gamma = 15445717/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim817

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim817

def cfg817 : W6Config :=
  { maxDim := 817, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 86, tInner := 25 }

def gammaNum817 : Nat := 15445717
def gammaDen817 : Nat := 10000

def cycleBound817 : Nat := w6TotalCycles cfg817 817

def spaceBound817 : Nat :=
  fixedSpaceBits 817 817 (w6Image cfg817) gammaNum817 gammaDen817 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound817_le : cycleBound817 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound817 MAX_CYCLES = true)

private theorem cycleBound817_pos : 0 < cycleBound817 := by
  unfold cycleBound817 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim817 : W6SpaceOk 817 cfg817 spaceBound817 gammaNum817 gammaDen817 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg817 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound817 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum817 gammaDen817
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim817 :
    RiscvPrefixCertificate 817 (w6Image cfg817) cycleBound817 spaceBound817 gammaNum817 gammaDen817 :=
  w6_prefix_certificate cfg817
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound817_pos)
    (hW_max := cycleBound817_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim817)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim817_all_k)

#print axioms cert_w6_dim817

end HermiteSVP.W6.TargetDim817
