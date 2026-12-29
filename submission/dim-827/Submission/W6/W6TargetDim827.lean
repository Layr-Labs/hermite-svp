import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim827

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-827` Global `#1` Target (`gamma = 16887485/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim827

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim827

def cfg827 : W6Config :=
  { maxDim := 827, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum827 : Nat := 16887485
def gammaDen827 : Nat := 10000

def cycleBound827 : Nat := w6TotalCycles cfg827 827

def spaceBound827 : Nat :=
  fixedSpaceBits 827 827 (w6Image cfg827) gammaNum827 gammaDen827 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound827_le : cycleBound827 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound827 MAX_CYCLES = true)

private theorem cycleBound827_pos : 0 < cycleBound827 := by
  unfold cycleBound827 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim827 : W6SpaceOk 827 cfg827 spaceBound827 gammaNum827 gammaDen827 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg827 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound827 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum827 gammaDen827
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim827 :
    RiscvPrefixCertificate 827 (w6Image cfg827) cycleBound827 spaceBound827 gammaNum827 gammaDen827 :=
  w6_prefix_certificate cfg827
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound827_pos)
    (hW_max := cycleBound827_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim827)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim827_all_k)

#print axioms cert_w6_dim827

end HermiteSVP.W6.TargetDim827
