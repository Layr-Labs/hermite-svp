import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1024

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 62`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-1024` Global `#1` Target (`gamma = 98956197/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1024

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1024

def cfg1024 : W6Config :=
  { maxDim := 1024, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 62, tInner := 25 }

def gammaNum1024 : Nat := 98956197
def gammaDen1024 : Nat := 10000

def cycleBound1024 : Nat := w6TotalCycles cfg1024 1024

def spaceBound1024 : Nat :=
  fixedSpaceBits 1024 1024 (w6Image cfg1024) gammaNum1024 gammaDen1024 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1024_le : cycleBound1024 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1024 MAX_CYCLES = true)

private theorem cycleBound1024_pos : 0 < cycleBound1024 := by
  unfold cycleBound1024 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1024 : W6SpaceOk 1024 cfg1024 spaceBound1024 gammaNum1024 gammaDen1024 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1024 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1024 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1024 gammaDen1024
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1024 :
    RiscvPrefixCertificate 1024 (w6Image cfg1024) cycleBound1024 spaceBound1024 gammaNum1024 gammaDen1024 :=
  w6_prefix_certificate cfg1024
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1024_pos)
    (hW_max := cycleBound1024_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1024)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1024_all_k)

#print axioms cert_w6_dim1024

end HermiteSVP.W6.TargetDim1024
