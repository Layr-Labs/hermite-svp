import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim803

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 88`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-803` Global `#1` Target (`gamma = 13631953/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim803

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim803

def cfg803 : W6Config :=
  { maxDim := 803, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 88, tInner := 25 }

def gammaNum803 : Nat := 13631953
def gammaDen803 : Nat := 10000

def cycleBound803 : Nat := w6TotalCycles cfg803 803

def spaceBound803 : Nat :=
  fixedSpaceBits 803 803 (w6Image cfg803) gammaNum803 gammaDen803 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound803_le : cycleBound803 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound803 MAX_CYCLES = true)

private theorem cycleBound803_pos : 0 < cycleBound803 := by
  unfold cycleBound803 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim803 : W6SpaceOk 803 cfg803 spaceBound803 gammaNum803 gammaDen803 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg803 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound803 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum803 gammaDen803
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim803 :
    RiscvPrefixCertificate 803 (w6Image cfg803) cycleBound803 spaceBound803 gammaNum803 gammaDen803 :=
  w6_prefix_certificate cfg803
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound803_pos)
    (hW_max := cycleBound803_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim803)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim803_all_k)

#print axioms cert_w6_dim803

end HermiteSVP.W6.TargetDim803
