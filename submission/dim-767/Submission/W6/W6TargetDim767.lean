import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim767

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 93`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-767` Global `#1` Target (`gamma = 9887403/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim767

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim767

def cfg767 : W6Config :=
  { maxDim := 767, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 93, tInner := 25 }

def gammaNum767 : Nat := 9887403
def gammaDen767 : Nat := 10000

def cycleBound767 : Nat := w6TotalCycles cfg767 767

def spaceBound767 : Nat :=
  fixedSpaceBits 767 767 (w6Image cfg767) gammaNum767 gammaDen767 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound767_le : cycleBound767 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound767 MAX_CYCLES = true)

private theorem cycleBound767_pos : 0 < cycleBound767 := by
  unfold cycleBound767 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim767 : W6SpaceOk 767 cfg767 spaceBound767 gammaNum767 gammaDen767 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg767 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound767 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum767 gammaDen767
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim767 :
    RiscvPrefixCertificate 767 (w6Image cfg767) cycleBound767 spaceBound767 gammaNum767 gammaDen767 :=
  w6_prefix_certificate cfg767
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound767_pos)
    (hW_max := cycleBound767_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim767)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim767_all_k)

#print axioms cert_w6_dim767

end HermiteSVP.W6.TargetDim767
