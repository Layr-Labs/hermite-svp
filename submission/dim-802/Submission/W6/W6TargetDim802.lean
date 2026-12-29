import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim802

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 88`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-802` Global `#1` Target (`gamma = 13510871/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim802

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim802

def cfg802 : W6Config :=
  { maxDim := 802, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 88, tInner := 25 }

def gammaNum802 : Nat := 13510871
def gammaDen802 : Nat := 10000

def cycleBound802 : Nat := w6TotalCycles cfg802 802

def spaceBound802 : Nat :=
  fixedSpaceBits 802 802 (w6Image cfg802) gammaNum802 gammaDen802 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound802_le : cycleBound802 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound802 MAX_CYCLES = true)

private theorem cycleBound802_pos : 0 < cycleBound802 := by
  unfold cycleBound802 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim802 : W6SpaceOk 802 cfg802 spaceBound802 gammaNum802 gammaDen802 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg802 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound802 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum802 gammaDen802
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim802 :
    RiscvPrefixCertificate 802 (w6Image cfg802) cycleBound802 spaceBound802 gammaNum802 gammaDen802 :=
  w6_prefix_certificate cfg802
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound802_pos)
    (hW_max := cycleBound802_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim802)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim802_all_k)

#print axioms cert_w6_dim802

end HermiteSVP.W6.TargetDim802
