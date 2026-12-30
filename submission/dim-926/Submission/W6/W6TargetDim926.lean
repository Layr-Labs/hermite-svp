import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim926

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 74`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-926` Global `#1` Target (`gamma = 40888699/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim926

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim926

def cfg926 : W6Config :=
  { maxDim := 926, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 74, tInner := 25 }

def gammaNum926 : Nat := 40888699
def gammaDen926 : Nat := 10000

def cycleBound926 : Nat := w6TotalCycles cfg926 926

def spaceBound926 : Nat :=
  fixedSpaceBits 926 926 (w6Image cfg926) gammaNum926 gammaDen926 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound926_le : cycleBound926 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound926 MAX_CYCLES = true)

private theorem cycleBound926_pos : 0 < cycleBound926 := by
  unfold cycleBound926 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim926 : W6SpaceOk 926 cfg926 spaceBound926 gammaNum926 gammaDen926 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg926 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound926 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum926 gammaDen926
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim926 :
    RiscvPrefixCertificate 926 (w6Image cfg926) cycleBound926 spaceBound926 gammaNum926 gammaDen926 :=
  w6_prefix_certificate cfg926
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound926_pos)
    (hW_max := cycleBound926_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim926)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim926_all_k)

#print axioms cert_w6_dim926

end HermiteSVP.W6.TargetDim926
