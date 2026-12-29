import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim841

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 83`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-841` Global `#1` Target (`gamma = 19134638/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim841

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim841

def cfg841 : W6Config :=
  { maxDim := 841, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 83, tInner := 25 }

def gammaNum841 : Nat := 19134638
def gammaDen841 : Nat := 10000

def cycleBound841 : Nat := w6TotalCycles cfg841 841

def spaceBound841 : Nat :=
  fixedSpaceBits 841 841 (w6Image cfg841) gammaNum841 gammaDen841 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound841_le : cycleBound841 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound841 MAX_CYCLES = true)

private theorem cycleBound841_pos : 0 < cycleBound841 := by
  unfold cycleBound841 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim841 : W6SpaceOk 841 cfg841 spaceBound841 gammaNum841 gammaDen841 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg841 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound841 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum841 gammaDen841
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim841 :
    RiscvPrefixCertificate 841 (w6Image cfg841) cycleBound841 spaceBound841 gammaNum841 gammaDen841 :=
  w6_prefix_certificate cfg841
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound841_pos)
    (hW_max := cycleBound841_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim841)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim841_all_k)

#print axioms cert_w6_dim841

end HermiteSVP.W6.TargetDim841
