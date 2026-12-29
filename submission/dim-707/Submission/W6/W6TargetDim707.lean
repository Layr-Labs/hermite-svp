import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim707

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 103`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-707` Global `#1` Target (`gamma = 5791131/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim707

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim707

def cfg707 : W6Config :=
  { maxDim := 707, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 103, tInner := 25 }

def gammaNum707 : Nat := 5791131
def gammaDen707 : Nat := 10000

def cycleBound707 : Nat := w6TotalCycles cfg707 707

def spaceBound707 : Nat :=
  fixedSpaceBits 707 707 (w6Image cfg707) gammaNum707 gammaDen707 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound707_le : cycleBound707 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound707 MAX_CYCLES = true)

private theorem cycleBound707_pos : 0 < cycleBound707 := by
  unfold cycleBound707 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim707 : W6SpaceOk 707 cfg707 spaceBound707 gammaNum707 gammaDen707 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg707 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound707 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum707 gammaDen707
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim707 :
    RiscvPrefixCertificate 707 (w6Image cfg707) cycleBound707 spaceBound707 gammaNum707 gammaDen707 :=
  w6_prefix_certificate cfg707
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound707_pos)
    (hW_max := cycleBound707_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim707)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim707_all_k)

#print axioms cert_w6_dim707

end HermiteSVP.W6.TargetDim707
