import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim861

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 81`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-861` Global `#1` Target (`gamma = 22874666/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim861

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim861

def cfg861 : W6Config :=
  { maxDim := 861, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 81, tInner := 25 }

def gammaNum861 : Nat := 22874666
def gammaDen861 : Nat := 10000

def cycleBound861 : Nat := w6TotalCycles cfg861 861

def spaceBound861 : Nat :=
  fixedSpaceBits 861 861 (w6Image cfg861) gammaNum861 gammaDen861 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound861_le : cycleBound861 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound861 MAX_CYCLES = true)

private theorem cycleBound861_pos : 0 < cycleBound861 := by
  unfold cycleBound861 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim861 : W6SpaceOk 861 cfg861 spaceBound861 gammaNum861 gammaDen861 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg861 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound861 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum861 gammaDen861
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim861 :
    RiscvPrefixCertificate 861 (w6Image cfg861) cycleBound861 spaceBound861 gammaNum861 gammaDen861 :=
  w6_prefix_certificate cfg861
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound861_pos)
    (hW_max := cycleBound861_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim861)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim861_all_k)

#print axioms cert_w6_dim861

end HermiteSVP.W6.TargetDim861
