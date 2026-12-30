import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim668

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 45`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-668` Global `#1` Target (`gamma = 3992955/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim668

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim668

def cfg668 : W6Config :=
  { maxDim := 668, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 45, tInner := 25 }

def gammaNum668 : Nat := 3992955
def gammaDen668 : Nat := 10000

def cycleBound668 : Nat := w6TotalCycles cfg668 668

def spaceBound668 : Nat :=
  fixedSpaceBits 668 668 (w6Image cfg668) gammaNum668 gammaDen668 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound668_le : cycleBound668 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound668 MAX_CYCLES = true)

private theorem cycleBound668_pos : 0 < cycleBound668 := by
  unfold cycleBound668 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim668 : W6SpaceOk 668 cfg668 spaceBound668 gammaNum668 gammaDen668 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg668 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound668 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum668 gammaDen668
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim668 :
    RiscvPrefixCertificate 668 (w6Image cfg668) cycleBound668 spaceBound668 gammaNum668 gammaDen668 :=
  w6_prefix_certificate cfg668
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound668_pos)
    (hW_max := cycleBound668_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim668)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim668_all_k)

#print axioms cert_w6_dim668

end HermiteSVP.W6.TargetDim668
