import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim854

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 81`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-854` Global `#1` Target (`gamma = 21488965/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim854

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim854

def cfg854 : W6Config :=
  { maxDim := 854, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 81, tInner := 25 }

def gammaNum854 : Nat := 21488965
def gammaDen854 : Nat := 10000

def cycleBound854 : Nat := w6TotalCycles cfg854 854

def spaceBound854 : Nat :=
  fixedSpaceBits 854 854 (w6Image cfg854) gammaNum854 gammaDen854 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound854_le : cycleBound854 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound854 MAX_CYCLES = true)

private theorem cycleBound854_pos : 0 < cycleBound854 := by
  unfold cycleBound854 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim854 : W6SpaceOk 854 cfg854 spaceBound854 gammaNum854 gammaDen854 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg854 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound854 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum854 gammaDen854
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim854 :
    RiscvPrefixCertificate 854 (w6Image cfg854) cycleBound854 spaceBound854 gammaNum854 gammaDen854 :=
  w6_prefix_certificate cfg854
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound854_pos)
    (hW_max := cycleBound854_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim854)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim854_all_k)

#print axioms cert_w6_dim854

end HermiteSVP.W6.TargetDim854
