import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim681

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-681` Global `#1` Target (`gamma = 4480682/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim681

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim681

def cfg681 : W6Config :=
  { maxDim := 681, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum681 : Nat := 4480682
def gammaDen681 : Nat := 10000

def cycleBound681 : Nat := w6TotalCycles cfg681 681

def spaceBound681 : Nat :=
  fixedSpaceBits 681 681 (w6Image cfg681) gammaNum681 gammaDen681 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound681_le : cycleBound681 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound681 MAX_CYCLES = true)

private theorem cycleBound681_pos : 0 < cycleBound681 := by
  unfold cycleBound681 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim681 : W6SpaceOk 681 cfg681 spaceBound681 gammaNum681 gammaDen681 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg681 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound681 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum681 gammaDen681
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim681 :
    RiscvPrefixCertificate 681 (w6Image cfg681) cycleBound681 spaceBound681 gammaNum681 gammaDen681 :=
  w6_prefix_certificate cfg681
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound681_pos)
    (hW_max := cycleBound681_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim681)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim681_all_k)

#print axioms cert_w6_dim681

end HermiteSVP.W6.TargetDim681
