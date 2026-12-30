import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim956

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-956` Global `#1` Target (`gamma = 53507043/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim956

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim956

def cfg956 : W6Config :=
  { maxDim := 956, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum956 : Nat := 53507043
def gammaDen956 : Nat := 10000

def cycleBound956 : Nat := w6TotalCycles cfg956 956

def spaceBound956 : Nat :=
  fixedSpaceBits 956 956 (w6Image cfg956) gammaNum956 gammaDen956 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound956_le : cycleBound956 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound956 MAX_CYCLES = true)

private theorem cycleBound956_pos : 0 < cycleBound956 := by
  unfold cycleBound956 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim956 : W6SpaceOk 956 cfg956 spaceBound956 gammaNum956 gammaDen956 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg956 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound956 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum956 gammaDen956
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim956 :
    RiscvPrefixCertificate 956 (w6Image cfg956) cycleBound956 spaceBound956 gammaNum956 gammaDen956 :=
  w6_prefix_certificate cfg956
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound956_pos)
    (hW_max := cycleBound956_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim956)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim956_all_k)

#print axioms cert_w6_dim956

end HermiteSVP.W6.TargetDim956
