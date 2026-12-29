import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim824

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-824` Global `#1` Target (`gamma = 16441333/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim824

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim824

def cfg824 : W6Config :=
  { maxDim := 824, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum824 : Nat := 16441333
def gammaDen824 : Nat := 10000

def cycleBound824 : Nat := w6TotalCycles cfg824 824

def spaceBound824 : Nat :=
  fixedSpaceBits 824 824 (w6Image cfg824) gammaNum824 gammaDen824 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound824_le : cycleBound824 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound824 MAX_CYCLES = true)

private theorem cycleBound824_pos : 0 < cycleBound824 := by
  unfold cycleBound824 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim824 : W6SpaceOk 824 cfg824 spaceBound824 gammaNum824 gammaDen824 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg824 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound824 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum824 gammaDen824
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim824 :
    RiscvPrefixCertificate 824 (w6Image cfg824) cycleBound824 spaceBound824 gammaNum824 gammaDen824 :=
  w6_prefix_certificate cfg824
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound824_pos)
    (hW_max := cycleBound824_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim824)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim824_all_k)

#print axioms cert_w6_dim824

end HermiteSVP.W6.TargetDim824
