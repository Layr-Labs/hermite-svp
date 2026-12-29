import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim900

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 76`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-900` Global `#1` Target (`gamma = 32407056/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim900

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim900

def cfg900 : W6Config :=
  { maxDim := 900, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 76, tInner := 25 }

def gammaNum900 : Nat := 32407056
def gammaDen900 : Nat := 10000

def cycleBound900 : Nat := w6TotalCycles cfg900 900

def spaceBound900 : Nat :=
  fixedSpaceBits 900 900 (w6Image cfg900) gammaNum900 gammaDen900 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound900_le : cycleBound900 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound900 MAX_CYCLES = true)

private theorem cycleBound900_pos : 0 < cycleBound900 := by
  unfold cycleBound900 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim900 : W6SpaceOk 900 cfg900 spaceBound900 gammaNum900 gammaDen900 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg900 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound900 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum900 gammaDen900
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim900 :
    RiscvPrefixCertificate 900 (w6Image cfg900) cycleBound900 spaceBound900 gammaNum900 gammaDen900 :=
  w6_prefix_certificate cfg900
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound900_pos)
    (hW_max := cycleBound900_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim900)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim900_all_k)

#print axioms cert_w6_dim900

end HermiteSVP.W6.TargetDim900
