import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim756

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 95`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-756` Global `#1` Target (`gamma = 8963292/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim756

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim756

def cfg756 : W6Config :=
  { maxDim := 756, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 95, tInner := 25 }

def gammaNum756 : Nat := 8963292
def gammaDen756 : Nat := 10000

def cycleBound756 : Nat := w6TotalCycles cfg756 756

def spaceBound756 : Nat :=
  fixedSpaceBits 756 756 (w6Image cfg756) gammaNum756 gammaDen756 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound756_le : cycleBound756 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound756 MAX_CYCLES = true)

private theorem cycleBound756_pos : 0 < cycleBound756 := by
  unfold cycleBound756 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim756 : W6SpaceOk 756 cfg756 spaceBound756 gammaNum756 gammaDen756 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg756 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound756 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum756 gammaDen756
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim756 :
    RiscvPrefixCertificate 756 (w6Image cfg756) cycleBound756 spaceBound756 gammaNum756 gammaDen756 :=
  w6_prefix_certificate cfg756
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound756_pos)
    (hW_max := cycleBound756_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim756)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim756_all_k)

#print axioms cert_w6_dim756

end HermiteSVP.W6.TargetDim756
