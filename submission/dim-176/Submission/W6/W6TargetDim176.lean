import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim176

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 170`, `T = 200`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-176` Global `#1` Target (`gamma = 4975244/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim176

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim176

def cfg176 : W6Config :=
  { maxDim := 176, b0 := 45, b1 := 90, b2 := 114, beta := 170, tours := 200, tInner := 25 }

def gammaNum176 : Nat := 4975244
def gammaDen176 : Nat := 1000000

def cycleBound176 : Nat := w6TotalCycles cfg176 176

def spaceBound176 : Nat :=
  fixedSpaceBits 176 176 (w6Image cfg176) gammaNum176 gammaDen176 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound176_le : cycleBound176 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound176 MAX_CYCLES = true)

private theorem cycleBound176_pos : 0 < cycleBound176 := by
  unfold cycleBound176 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim176 : W6SpaceOk 176 cfg176 spaceBound176 gammaNum176 gammaDen176 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg176 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound176 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum176 gammaDen176
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim176 :
    RiscvPrefixCertificate 176 (w6Image cfg176) cycleBound176 spaceBound176 gammaNum176 gammaDen176 :=
  w6_prefix_certificate cfg176
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound176_pos)
    (hW_max := cycleBound176_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim176)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim176_all_k)

#print axioms cert_w6_dim176

end HermiteSVP.W6.TargetDim176
