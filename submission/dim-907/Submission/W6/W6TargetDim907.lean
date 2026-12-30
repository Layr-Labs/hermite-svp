import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim907

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 76`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-907` Global `#1` Target (`gamma = 34498719/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim907

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim907

def cfg907 : W6Config :=
  { maxDim := 907, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 76, tInner := 25 }

def gammaNum907 : Nat := 34498719
def gammaDen907 : Nat := 10000

def cycleBound907 : Nat := w6TotalCycles cfg907 907

def spaceBound907 : Nat :=
  fixedSpaceBits 907 907 (w6Image cfg907) gammaNum907 gammaDen907 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound907_le : cycleBound907 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound907 MAX_CYCLES = true)

private theorem cycleBound907_pos : 0 < cycleBound907 := by
  unfold cycleBound907 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim907 : W6SpaceOk 907 cfg907 spaceBound907 gammaNum907 gammaDen907 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg907 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound907 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum907 gammaDen907
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim907 :
    RiscvPrefixCertificate 907 (w6Image cfg907) cycleBound907 spaceBound907 gammaNum907 gammaDen907 :=
  w6_prefix_certificate cfg907
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound907_pos)
    (hW_max := cycleBound907_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim907)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim907_all_k)

#print axioms cert_w6_dim907

end HermiteSVP.W6.TargetDim907
