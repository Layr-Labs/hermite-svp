import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim815

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 86`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-815` Global `#1` Target (`gamma = 15172515/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim815

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim815

def cfg815 : W6Config :=
  { maxDim := 815, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 86, tInner := 25 }

def gammaNum815 : Nat := 15172515
def gammaDen815 : Nat := 10000

def cycleBound815 : Nat := w6TotalCycles cfg815 815

def spaceBound815 : Nat :=
  fixedSpaceBits 815 815 (w6Image cfg815) gammaNum815 gammaDen815 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound815_le : cycleBound815 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound815 MAX_CYCLES = true)

private theorem cycleBound815_pos : 0 < cycleBound815 := by
  unfold cycleBound815 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim815 : W6SpaceOk 815 cfg815 spaceBound815 gammaNum815 gammaDen815 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg815 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound815 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum815 gammaDen815
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim815 :
    RiscvPrefixCertificate 815 (w6Image cfg815) cycleBound815 spaceBound815 gammaNum815 gammaDen815 :=
  w6_prefix_certificate cfg815
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound815_pos)
    (hW_max := cycleBound815_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim815)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim815_all_k)

#print axioms cert_w6_dim815

end HermiteSVP.W6.TargetDim815
