import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim822

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-822` Global `#1` Target (`gamma = 16150483/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim822

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim822

def cfg822 : W6Config :=
  { maxDim := 822, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum822 : Nat := 16150483
def gammaDen822 : Nat := 10000

def cycleBound822 : Nat := w6TotalCycles cfg822 822

def spaceBound822 : Nat :=
  fixedSpaceBits 822 822 (w6Image cfg822) gammaNum822 gammaDen822 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound822_le : cycleBound822 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound822 MAX_CYCLES = true)

private theorem cycleBound822_pos : 0 < cycleBound822 := by
  unfold cycleBound822 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim822 : W6SpaceOk 822 cfg822 spaceBound822 gammaNum822 gammaDen822 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg822 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound822 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum822 gammaDen822
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim822 :
    RiscvPrefixCertificate 822 (w6Image cfg822) cycleBound822 spaceBound822 gammaNum822 gammaDen822 :=
  w6_prefix_certificate cfg822
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound822_pos)
    (hW_max := cycleBound822_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim822)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim822_all_k)

#print axioms cert_w6_dim822

end HermiteSVP.W6.TargetDim822
