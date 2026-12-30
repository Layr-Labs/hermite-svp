import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim912

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 75`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-912` Global `#1` Target (`gamma = 36076414/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim912

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim912

def cfg912 : W6Config :=
  { maxDim := 912, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 75, tInner := 25 }

def gammaNum912 : Nat := 36076414
def gammaDen912 : Nat := 10000

def cycleBound912 : Nat := w6TotalCycles cfg912 912

def spaceBound912 : Nat :=
  fixedSpaceBits 912 912 (w6Image cfg912) gammaNum912 gammaDen912 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound912_le : cycleBound912 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound912 MAX_CYCLES = true)

private theorem cycleBound912_pos : 0 < cycleBound912 := by
  unfold cycleBound912 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim912 : W6SpaceOk 912 cfg912 spaceBound912 gammaNum912 gammaDen912 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg912 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound912 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum912 gammaDen912
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim912 :
    RiscvPrefixCertificate 912 (w6Image cfg912) cycleBound912 spaceBound912 gammaNum912 gammaDen912 :=
  w6_prefix_certificate cfg912
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound912_pos)
    (hW_max := cycleBound912_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim912)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim912_all_k)

#print axioms cert_w6_dim912

end HermiteSVP.W6.TargetDim912
