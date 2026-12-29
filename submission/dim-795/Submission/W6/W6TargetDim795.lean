import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim795

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 89`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-795` Global `#1` Target (`gamma = 12692893/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim795

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim795

def cfg795 : W6Config :=
  { maxDim := 795, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 89, tInner := 25 }

def gammaNum795 : Nat := 12692893
def gammaDen795 : Nat := 10000

def cycleBound795 : Nat := w6TotalCycles cfg795 795

def spaceBound795 : Nat :=
  fixedSpaceBits 795 795 (w6Image cfg795) gammaNum795 gammaDen795 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound795_le : cycleBound795 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound795 MAX_CYCLES = true)

private theorem cycleBound795_pos : 0 < cycleBound795 := by
  unfold cycleBound795 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim795 : W6SpaceOk 795 cfg795 spaceBound795 gammaNum795 gammaDen795 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg795 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound795 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum795 gammaDen795
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim795 :
    RiscvPrefixCertificate 795 (w6Image cfg795) cycleBound795 spaceBound795 gammaNum795 gammaDen795 :=
  w6_prefix_certificate cfg795
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound795_pos)
    (hW_max := cycleBound795_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim795)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim795_all_k)

#print axioms cert_w6_dim795

end HermiteSVP.W6.TargetDim795
