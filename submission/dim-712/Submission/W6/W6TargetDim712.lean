import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim712

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 102`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-712` Global `#1` Target (`gamma = 6054957/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim712

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim712

def cfg712 : W6Config :=
  { maxDim := 712, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 102, tInner := 25 }

def gammaNum712 : Nat := 6054957
def gammaDen712 : Nat := 10000

def cycleBound712 : Nat := w6TotalCycles cfg712 712

def spaceBound712 : Nat :=
  fixedSpaceBits 712 712 (w6Image cfg712) gammaNum712 gammaDen712 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound712_le : cycleBound712 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound712 MAX_CYCLES = true)

private theorem cycleBound712_pos : 0 < cycleBound712 := by
  unfold cycleBound712 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim712 : W6SpaceOk 712 cfg712 spaceBound712 gammaNum712 gammaDen712 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg712 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound712 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum712 gammaDen712
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim712 :
    RiscvPrefixCertificate 712 (w6Image cfg712) cycleBound712 spaceBound712 gammaNum712 gammaDen712 :=
  w6_prefix_certificate cfg712
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound712_pos)
    (hW_max := cycleBound712_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim712)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim712_all_k)

#print axioms cert_w6_dim712

end HermiteSVP.W6.TargetDim712
