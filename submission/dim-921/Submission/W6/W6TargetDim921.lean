import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim921

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 74`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-921` Global `#1` Target (`gamma = 39100781/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim921

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim921

def cfg921 : W6Config :=
  { maxDim := 921, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 74, tInner := 25 }

def gammaNum921 : Nat := 39100781
def gammaDen921 : Nat := 10000

def cycleBound921 : Nat := w6TotalCycles cfg921 921

def spaceBound921 : Nat :=
  fixedSpaceBits 921 921 (w6Image cfg921) gammaNum921 gammaDen921 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound921_le : cycleBound921 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound921 MAX_CYCLES = true)

private theorem cycleBound921_pos : 0 < cycleBound921 := by
  unfold cycleBound921 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim921 : W6SpaceOk 921 cfg921 spaceBound921 gammaNum921 gammaDen921 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg921 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound921 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum921 gammaDen921
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim921 :
    RiscvPrefixCertificate 921 (w6Image cfg921) cycleBound921 spaceBound921 gammaNum921 gammaDen921 :=
  w6_prefix_certificate cfg921
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound921_pos)
    (hW_max := cycleBound921_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim921)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim921_all_k)

#print axioms cert_w6_dim921

end HermiteSVP.W6.TargetDim921
