import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim200

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 170`, `T = 116`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-200` Global `#1` Target (`gamma = 6694882/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim200

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim200

def cfg200 : W6Config :=
  { maxDim := 200, b0 := 45, b1 := 90, b2 := 114, beta := 170, tours := 116, tInner := 25 }

def gammaNum200 : Nat := 6694882
def gammaDen200 : Nat := 1000000

def cycleBound200 : Nat := w6TotalCycles cfg200 200

def spaceBound200 : Nat :=
  fixedSpaceBits 200 200 (w6Image cfg200) gammaNum200 gammaDen200 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound200_le : cycleBound200 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound200 MAX_CYCLES = true)

private theorem cycleBound200_pos : 0 < cycleBound200 := by
  unfold cycleBound200 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim200 : W6SpaceOk 200 cfg200 spaceBound200 gammaNum200 gammaDen200 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg200 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound200 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum200 gammaDen200
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim200 :
    RiscvPrefixCertificate 200 (w6Image cfg200) cycleBound200 spaceBound200 gammaNum200 gammaDen200 :=
  w6_prefix_certificate cfg200
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound200_pos)
    (hW_max := cycleBound200_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim200)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim200_all_k)

#print axioms cert_w6_dim200

end HermiteSVP.W6.TargetDim200
