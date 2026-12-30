import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim946

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-946` Global `#1` Target (`gamma = 48913685/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim946

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim946

def cfg946 : W6Config :=
  { maxDim := 946, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum946 : Nat := 48913685
def gammaDen946 : Nat := 10000

def cycleBound946 : Nat := w6TotalCycles cfg946 946

def spaceBound946 : Nat :=
  fixedSpaceBits 946 946 (w6Image cfg946) gammaNum946 gammaDen946 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound946_le : cycleBound946 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound946 MAX_CYCLES = true)

private theorem cycleBound946_pos : 0 < cycleBound946 := by
  unfold cycleBound946 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim946 : W6SpaceOk 946 cfg946 spaceBound946 gammaNum946 gammaDen946 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg946 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound946 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum946 gammaDen946
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim946 :
    RiscvPrefixCertificate 946 (w6Image cfg946) cycleBound946 spaceBound946 gammaNum946 gammaDen946 :=
  w6_prefix_certificate cfg946
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound946_pos)
    (hW_max := cycleBound946_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim946)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim946_all_k)

#print axioms cert_w6_dim946

end HermiteSVP.W6.TargetDim946
