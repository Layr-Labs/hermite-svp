import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim866

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-866` Global `#1` Target (`gamma = 23919019/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim866

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim866

def cfg866 : W6Config :=
  { maxDim := 866, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum866 : Nat := 23919019
def gammaDen866 : Nat := 10000

def cycleBound866 : Nat := w6TotalCycles cfg866 866

def spaceBound866 : Nat :=
  fixedSpaceBits 866 866 (w6Image cfg866) gammaNum866 gammaDen866 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound866_le : cycleBound866 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound866 MAX_CYCLES = true)

private theorem cycleBound866_pos : 0 < cycleBound866 := by
  unfold cycleBound866 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim866 : W6SpaceOk 866 cfg866 spaceBound866 gammaNum866 gammaDen866 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg866 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound866 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum866 gammaDen866
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim866 :
    RiscvPrefixCertificate 866 (w6Image cfg866) cycleBound866 spaceBound866 gammaNum866 gammaDen866 :=
  w6_prefix_certificate cfg866
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound866_pos)
    (hW_max := cycleBound866_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim866)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim866_all_k)

#print axioms cert_w6_dim866

end HermiteSVP.W6.TargetDim866
