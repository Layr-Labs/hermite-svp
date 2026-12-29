import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim729

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 99`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-729` Global `#1` Target (`gamma = 7045399/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim729

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim729

def cfg729 : W6Config :=
  { maxDim := 729, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 99, tInner := 25 }

def gammaNum729 : Nat := 7045399
def gammaDen729 : Nat := 10000

def cycleBound729 : Nat := w6TotalCycles cfg729 729

def spaceBound729 : Nat :=
  fixedSpaceBits 729 729 (w6Image cfg729) gammaNum729 gammaDen729 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound729_le : cycleBound729 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound729 MAX_CYCLES = true)

private theorem cycleBound729_pos : 0 < cycleBound729 := by
  unfold cycleBound729 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim729 : W6SpaceOk 729 cfg729 spaceBound729 gammaNum729 gammaDen729 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg729 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound729 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum729 gammaDen729
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim729 :
    RiscvPrefixCertificate 729 (w6Image cfg729) cycleBound729 spaceBound729 gammaNum729 gammaDen729 :=
  w6_prefix_certificate cfg729
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound729_pos)
    (hW_max := cycleBound729_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim729)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim729_all_k)

#print axioms cert_w6_dim729

end HermiteSVP.W6.TargetDim729
