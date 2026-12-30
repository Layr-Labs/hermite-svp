import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim673

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-673` Global `#1` Target (`gamma = 4173878/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim673

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim673

def cfg673 : W6Config :=
  { maxDim := 673, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum673 : Nat := 4173878
def gammaDen673 : Nat := 10000

def cycleBound673 : Nat := w6TotalCycles cfg673 673

def spaceBound673 : Nat :=
  fixedSpaceBits 673 673 (w6Image cfg673) gammaNum673 gammaDen673 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound673_le : cycleBound673 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound673 MAX_CYCLES = true)

private theorem cycleBound673_pos : 0 < cycleBound673 := by
  unfold cycleBound673 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim673 : W6SpaceOk 673 cfg673 spaceBound673 gammaNum673 gammaDen673 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg673 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound673 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum673 gammaDen673
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim673 :
    RiscvPrefixCertificate 673 (w6Image cfg673) cycleBound673 spaceBound673 gammaNum673 gammaDen673 :=
  w6_prefix_certificate cfg673
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound673_pos)
    (hW_max := cycleBound673_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim673)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim673_all_k)

#print axioms cert_w6_dim673

end HermiteSVP.W6.TargetDim673
