import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim881

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-881` Global `#1` Target (`gamma = 27347860/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim881

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim881

def cfg881 : W6Config :=
  { maxDim := 881, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum881 : Nat := 27347860
def gammaDen881 : Nat := 10000

def cycleBound881 : Nat := w6TotalCycles cfg881 881

def spaceBound881 : Nat :=
  fixedSpaceBits 881 881 (w6Image cfg881) gammaNum881 gammaDen881 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound881_le : cycleBound881 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound881 MAX_CYCLES = true)

private theorem cycleBound881_pos : 0 < cycleBound881 := by
  unfold cycleBound881 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim881 : W6SpaceOk 881 cfg881 spaceBound881 gammaNum881 gammaDen881 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg881 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound881 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum881 gammaDen881
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim881 :
    RiscvPrefixCertificate 881 (w6Image cfg881) cycleBound881 spaceBound881 gammaNum881 gammaDen881 :=
  w6_prefix_certificate cfg881
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound881_pos)
    (hW_max := cycleBound881_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim881)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim881_all_k)

#print axioms cert_w6_dim881

end HermiteSVP.W6.TargetDim881
