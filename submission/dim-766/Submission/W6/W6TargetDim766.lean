import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim766

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 93`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-766` Global `#1` Target (`gamma = 9799587/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim766

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim766

def cfg766 : W6Config :=
  { maxDim := 766, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 93, tInner := 25 }

def gammaNum766 : Nat := 9799587
def gammaDen766 : Nat := 10000

def cycleBound766 : Nat := w6TotalCycles cfg766 766

def spaceBound766 : Nat :=
  fixedSpaceBits 766 766 (w6Image cfg766) gammaNum766 gammaDen766 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound766_le : cycleBound766 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound766 MAX_CYCLES = true)

private theorem cycleBound766_pos : 0 < cycleBound766 := by
  unfold cycleBound766 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim766 : W6SpaceOk 766 cfg766 spaceBound766 gammaNum766 gammaDen766 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg766 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound766 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum766 gammaDen766
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim766 :
    RiscvPrefixCertificate 766 (w6Image cfg766) cycleBound766 spaceBound766 gammaNum766 gammaDen766 :=
  w6_prefix_certificate cfg766
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound766_pos)
    (hW_max := cycleBound766_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim766)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim766_all_k)

#print axioms cert_w6_dim766

end HermiteSVP.W6.TargetDim766
