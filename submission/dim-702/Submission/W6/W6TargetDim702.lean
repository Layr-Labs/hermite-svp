import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim702

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 104`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-702` Global `#1` Target (`gamma = 5538855/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim702

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim702

def cfg702 : W6Config :=
  { maxDim := 702, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 104, tInner := 25 }

def gammaNum702 : Nat := 5538855
def gammaDen702 : Nat := 10000

def cycleBound702 : Nat := w6TotalCycles cfg702 702

def spaceBound702 : Nat :=
  fixedSpaceBits 702 702 (w6Image cfg702) gammaNum702 gammaDen702 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound702_le : cycleBound702 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound702 MAX_CYCLES = true)

private theorem cycleBound702_pos : 0 < cycleBound702 := by
  unfold cycleBound702 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim702 : W6SpaceOk 702 cfg702 spaceBound702 gammaNum702 gammaDen702 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg702 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound702 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum702 gammaDen702
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim702 :
    RiscvPrefixCertificate 702 (w6Image cfg702) cycleBound702 spaceBound702 gammaNum702 gammaDen702 :=
  w6_prefix_certificate cfg702
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound702_pos)
    (hW_max := cycleBound702_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim702)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim702_all_k)

#print axioms cert_w6_dim702

end HermiteSVP.W6.TargetDim702
