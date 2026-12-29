import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim823

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-823` Global `#1` Target (`gamma = 16295258/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim823

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim823

def cfg823 : W6Config :=
  { maxDim := 823, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum823 : Nat := 16295258
def gammaDen823 : Nat := 10000

def cycleBound823 : Nat := w6TotalCycles cfg823 823

def spaceBound823 : Nat :=
  fixedSpaceBits 823 823 (w6Image cfg823) gammaNum823 gammaDen823 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound823_le : cycleBound823 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound823 MAX_CYCLES = true)

private theorem cycleBound823_pos : 0 < cycleBound823 := by
  unfold cycleBound823 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim823 : W6SpaceOk 823 cfg823 spaceBound823 gammaNum823 gammaDen823 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg823 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound823 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum823 gammaDen823
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim823 :
    RiscvPrefixCertificate 823 (w6Image cfg823) cycleBound823 spaceBound823 gammaNum823 gammaDen823 :=
  w6_prefix_certificate cfg823
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound823_pos)
    (hW_max := cycleBound823_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim823)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim823_all_k)

#print axioms cert_w6_dim823

end HermiteSVP.W6.TargetDim823
