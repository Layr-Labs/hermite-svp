import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim874

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-874` Global `#1` Target (`gamma = 25690296/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim874

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim874

def cfg874 : W6Config :=
  { maxDim := 874, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum874 : Nat := 25690296
def gammaDen874 : Nat := 10000

def cycleBound874 : Nat := w6TotalCycles cfg874 874

def spaceBound874 : Nat :=
  fixedSpaceBits 874 874 (w6Image cfg874) gammaNum874 gammaDen874 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound874_le : cycleBound874 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound874 MAX_CYCLES = true)

private theorem cycleBound874_pos : 0 < cycleBound874 := by
  unfold cycleBound874 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim874 : W6SpaceOk 874 cfg874 spaceBound874 gammaNum874 gammaDen874 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg874 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound874 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum874 gammaDen874
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim874 :
    RiscvPrefixCertificate 874 (w6Image cfg874) cycleBound874 spaceBound874 gammaNum874 gammaDen874 :=
  w6_prefix_certificate cfg874
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound874_pos)
    (hW_max := cycleBound874_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim874)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim874_all_k)

#print axioms cert_w6_dim874

end HermiteSVP.W6.TargetDim874
