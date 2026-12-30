import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim677

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-677` Global `#1` Target (`gamma = 4324556/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim677

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim677

def cfg677 : W6Config :=
  { maxDim := 677, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum677 : Nat := 4324556
def gammaDen677 : Nat := 10000

def cycleBound677 : Nat := w6TotalCycles cfg677 677

def spaceBound677 : Nat :=
  fixedSpaceBits 677 677 (w6Image cfg677) gammaNum677 gammaDen677 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound677_le : cycleBound677 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound677 MAX_CYCLES = true)

private theorem cycleBound677_pos : 0 < cycleBound677 := by
  unfold cycleBound677 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim677 : W6SpaceOk 677 cfg677 spaceBound677 gammaNum677 gammaDen677 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg677 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound677 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum677 gammaDen677
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim677 :
    RiscvPrefixCertificate 677 (w6Image cfg677) cycleBound677 spaceBound677 gammaNum677 gammaDen677 :=
  w6_prefix_certificate cfg677
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound677_pos)
    (hW_max := cycleBound677_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim677)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim677_all_k)

#print axioms cert_w6_dim677

end HermiteSVP.W6.TargetDim677
