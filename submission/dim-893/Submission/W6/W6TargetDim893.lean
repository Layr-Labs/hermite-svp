import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim893

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-893` Global `#1` Target (`gamma = 30441938/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim893

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim893

def cfg893 : W6Config :=
  { maxDim := 893, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum893 : Nat := 30441938
def gammaDen893 : Nat := 10000

def cycleBound893 : Nat := w6TotalCycles cfg893 893

def spaceBound893 : Nat :=
  fixedSpaceBits 893 893 (w6Image cfg893) gammaNum893 gammaDen893 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound893_le : cycleBound893 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound893 MAX_CYCLES = true)

private theorem cycleBound893_pos : 0 < cycleBound893 := by
  unfold cycleBound893 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim893 : W6SpaceOk 893 cfg893 spaceBound893 gammaNum893 gammaDen893 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg893 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound893 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum893 gammaDen893
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim893 :
    RiscvPrefixCertificate 893 (w6Image cfg893) cycleBound893 spaceBound893 gammaNum893 gammaDen893 :=
  w6_prefix_certificate cfg893
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound893_pos)
    (hW_max := cycleBound893_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim893)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim893_all_k)

#print axioms cert_w6_dim893

end HermiteSVP.W6.TargetDim893
