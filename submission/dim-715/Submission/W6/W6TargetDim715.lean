import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim715

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 102`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-715` Global `#1` Target (`gamma = 6219018/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim715

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim715

def cfg715 : W6Config :=
  { maxDim := 715, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 102, tInner := 25 }

def gammaNum715 : Nat := 6219018
def gammaDen715 : Nat := 10000

def cycleBound715 : Nat := w6TotalCycles cfg715 715

def spaceBound715 : Nat :=
  fixedSpaceBits 715 715 (w6Image cfg715) gammaNum715 gammaDen715 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound715_le : cycleBound715 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound715 MAX_CYCLES = true)

private theorem cycleBound715_pos : 0 < cycleBound715 := by
  unfold cycleBound715 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim715 : W6SpaceOk 715 cfg715 spaceBound715 gammaNum715 gammaDen715 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg715 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound715 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum715 gammaDen715
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim715 :
    RiscvPrefixCertificate 715 (w6Image cfg715) cycleBound715 spaceBound715 gammaNum715 gammaDen715 :=
  w6_prefix_certificate cfg715
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound715_pos)
    (hW_max := cycleBound715_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim715)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim715_all_k)

#print axioms cert_w6_dim715

end HermiteSVP.W6.TargetDim715
