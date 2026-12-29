import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim758

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 94`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-758` Global `#1` Target (`gamma = 9124625/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim758

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim758

def cfg758 : W6Config :=
  { maxDim := 758, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 94, tInner := 25 }

def gammaNum758 : Nat := 9124625
def gammaDen758 : Nat := 10000

def cycleBound758 : Nat := w6TotalCycles cfg758 758

def spaceBound758 : Nat :=
  fixedSpaceBits 758 758 (w6Image cfg758) gammaNum758 gammaDen758 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound758_le : cycleBound758 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound758 MAX_CYCLES = true)

private theorem cycleBound758_pos : 0 < cycleBound758 := by
  unfold cycleBound758 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim758 : W6SpaceOk 758 cfg758 spaceBound758 gammaNum758 gammaDen758 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg758 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound758 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum758 gammaDen758
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim758 :
    RiscvPrefixCertificate 758 (w6Image cfg758) cycleBound758 spaceBound758 gammaNum758 gammaDen758 :=
  w6_prefix_certificate cfg758
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound758_pos)
    (hW_max := cycleBound758_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim758)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim758_all_k)

#print axioms cert_w6_dim758

end HermiteSVP.W6.TargetDim758
