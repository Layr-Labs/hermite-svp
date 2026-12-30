import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim666

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 45`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-666` Global `#1` Target (`gamma = 3922756/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim666

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim666

def cfg666 : W6Config :=
  { maxDim := 666, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 45, tInner := 25 }

def gammaNum666 : Nat := 3922756
def gammaDen666 : Nat := 10000

def cycleBound666 : Nat := w6TotalCycles cfg666 666

def spaceBound666 : Nat :=
  fixedSpaceBits 666 666 (w6Image cfg666) gammaNum666 gammaDen666 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound666_le : cycleBound666 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound666 MAX_CYCLES = true)

private theorem cycleBound666_pos : 0 < cycleBound666 := by
  unfold cycleBound666 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim666 : W6SpaceOk 666 cfg666 spaceBound666 gammaNum666 gammaDen666 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg666 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound666 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum666 gammaDen666
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim666 :
    RiscvPrefixCertificate 666 (w6Image cfg666) cycleBound666 spaceBound666 gammaNum666 gammaDen666 :=
  w6_prefix_certificate cfg666
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound666_pos)
    (hW_max := cycleBound666_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim666)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim666_all_k)

#print axioms cert_w6_dim666

end HermiteSVP.W6.TargetDim666
