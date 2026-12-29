import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim788

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 90`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-788` Global `#1` Target (`gamma = 11924461/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim788

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim788

def cfg788 : W6Config :=
  { maxDim := 788, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 90, tInner := 25 }

def gammaNum788 : Nat := 11924461
def gammaDen788 : Nat := 10000

def cycleBound788 : Nat := w6TotalCycles cfg788 788

def spaceBound788 : Nat :=
  fixedSpaceBits 788 788 (w6Image cfg788) gammaNum788 gammaDen788 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound788_le : cycleBound788 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound788 MAX_CYCLES = true)

private theorem cycleBound788_pos : 0 < cycleBound788 := by
  unfold cycleBound788 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim788 : W6SpaceOk 788 cfg788 spaceBound788 gammaNum788 gammaDen788 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg788 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound788 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum788 gammaDen788
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim788 :
    RiscvPrefixCertificate 788 (w6Image cfg788) cycleBound788 spaceBound788 gammaNum788 gammaDen788 :=
  w6_prefix_certificate cfg788
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound788_pos)
    (hW_max := cycleBound788_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim788)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim788_all_k)

#print axioms cert_w6_dim788

end HermiteSVP.W6.TargetDim788
