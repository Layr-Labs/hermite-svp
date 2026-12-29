import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim843

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 83`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-843` Global `#1` Target (`gamma = 19479264/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim843

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim843

def cfg843 : W6Config :=
  { maxDim := 843, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 83, tInner := 25 }

def gammaNum843 : Nat := 19479264
def gammaDen843 : Nat := 10000

def cycleBound843 : Nat := w6TotalCycles cfg843 843

def spaceBound843 : Nat :=
  fixedSpaceBits 843 843 (w6Image cfg843) gammaNum843 gammaDen843 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound843_le : cycleBound843 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound843 MAX_CYCLES = true)

private theorem cycleBound843_pos : 0 < cycleBound843 := by
  unfold cycleBound843 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim843 : W6SpaceOk 843 cfg843 spaceBound843 gammaNum843 gammaDen843 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg843 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound843 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum843 gammaDen843
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim843 :
    RiscvPrefixCertificate 843 (w6Image cfg843) cycleBound843 spaceBound843 gammaNum843 gammaDen843 :=
  w6_prefix_certificate cfg843
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound843_pos)
    (hW_max := cycleBound843_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim843)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim843_all_k)

#print axioms cert_w6_dim843

end HermiteSVP.W6.TargetDim843
