import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim694

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 106`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-694` Global `#1` Target (`gamma = 5157964/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim694

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim694

def cfg694 : W6Config :=
  { maxDim := 694, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 106, tInner := 25 }

def gammaNum694 : Nat := 5157964
def gammaDen694 : Nat := 10000

def cycleBound694 : Nat := w6TotalCycles cfg694 694

def spaceBound694 : Nat :=
  fixedSpaceBits 694 694 (w6Image cfg694) gammaNum694 gammaDen694 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound694_le : cycleBound694 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound694 MAX_CYCLES = true)

private theorem cycleBound694_pos : 0 < cycleBound694 := by
  unfold cycleBound694 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim694 : W6SpaceOk 694 cfg694 spaceBound694 gammaNum694 gammaDen694 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg694 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound694 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum694 gammaDen694
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim694 :
    RiscvPrefixCertificate 694 (w6Image cfg694) cycleBound694 spaceBound694 gammaNum694 gammaDen694 :=
  w6_prefix_certificate cfg694
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound694_pos)
    (hW_max := cycleBound694_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim694)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim694_all_k)

#print axioms cert_w6_dim694

end HermiteSVP.W6.TargetDim694
