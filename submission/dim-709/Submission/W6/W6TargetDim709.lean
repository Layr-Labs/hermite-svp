import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim709

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 103`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-709` Global `#1` Target (`gamma = 5895246/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim709

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim709

def cfg709 : W6Config :=
  { maxDim := 709, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 103, tInner := 25 }

def gammaNum709 : Nat := 5895246
def gammaDen709 : Nat := 10000

def cycleBound709 : Nat := w6TotalCycles cfg709 709

def spaceBound709 : Nat :=
  fixedSpaceBits 709 709 (w6Image cfg709) gammaNum709 gammaDen709 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound709_le : cycleBound709 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound709 MAX_CYCLES = true)

private theorem cycleBound709_pos : 0 < cycleBound709 := by
  unfold cycleBound709 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim709 : W6SpaceOk 709 cfg709 spaceBound709 gammaNum709 gammaDen709 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg709 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound709 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum709 gammaDen709
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim709 :
    RiscvPrefixCertificate 709 (w6Image cfg709) cycleBound709 spaceBound709 gammaNum709 gammaDen709 :=
  w6_prefix_certificate cfg709
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound709_pos)
    (hW_max := cycleBound709_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim709)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim709_all_k)

#print axioms cert_w6_dim709

end HermiteSVP.W6.TargetDim709
