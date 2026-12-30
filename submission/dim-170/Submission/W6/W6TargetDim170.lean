import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim170

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 170`, `T = 2`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-170` Global `#1` Target (`gamma = 4490482/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim170

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim170

def cfg170 : W6Config :=
  { maxDim := 170, b0 := 45, b1 := 90, b2 := 114, beta := 170, tours := 2, tInner := 25 }

def gammaNum170 : Nat := 4490482
def gammaDen170 : Nat := 1000000

def cycleBound170 : Nat := w6TotalCycles cfg170 170

def spaceBound170 : Nat :=
  fixedSpaceBits 170 170 (w6Image cfg170) gammaNum170 gammaDen170 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound170_le : cycleBound170 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound170 MAX_CYCLES = true)

private theorem cycleBound170_pos : 0 < cycleBound170 := by
  unfold cycleBound170 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim170 : W6SpaceOk 170 cfg170 spaceBound170 gammaNum170 gammaDen170 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg170 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound170 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum170 gammaDen170
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim170 :
    RiscvPrefixCertificate 170 (w6Image cfg170) cycleBound170 spaceBound170 gammaNum170 gammaDen170 :=
  w6_prefix_certificate cfg170
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound170_pos)
    (hW_max := cycleBound170_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim170)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim170_all_k)

#print axioms cert_w6_dim170

end HermiteSVP.W6.TargetDim170
