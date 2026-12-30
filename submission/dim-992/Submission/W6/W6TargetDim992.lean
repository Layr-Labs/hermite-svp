import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim992

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-992` Global `#1` Target (`gamma = 74057629/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim992

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim992

def cfg992 : W6Config :=
  { maxDim := 992, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum992 : Nat := 74057629
def gammaDen992 : Nat := 10000

def cycleBound992 : Nat := w6TotalCycles cfg992 992

def spaceBound992 : Nat :=
  fixedSpaceBits 992 992 (w6Image cfg992) gammaNum992 gammaDen992 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound992_le : cycleBound992 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound992 MAX_CYCLES = true)

private theorem cycleBound992_pos : 0 < cycleBound992 := by
  unfold cycleBound992 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim992 : W6SpaceOk 992 cfg992 spaceBound992 gammaNum992 gammaDen992 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg992 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound992 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum992 gammaDen992
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim992 :
    RiscvPrefixCertificate 992 (w6Image cfg992) cycleBound992 spaceBound992 gammaNum992 gammaDen992 :=
  w6_prefix_certificate cfg992
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound992_pos)
    (hW_max := cycleBound992_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim992)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim992_all_k)

#print axioms cert_w6_dim992

end HermiteSVP.W6.TargetDim992
