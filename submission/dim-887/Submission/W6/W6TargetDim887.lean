import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim887

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-887` Global `#1` Target (`gamma = 28853632/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim887

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim887

def cfg887 : W6Config :=
  { maxDim := 887, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum887 : Nat := 28853632
def gammaDen887 : Nat := 10000

def cycleBound887 : Nat := w6TotalCycles cfg887 887

def spaceBound887 : Nat :=
  fixedSpaceBits 887 887 (w6Image cfg887) gammaNum887 gammaDen887 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound887_le : cycleBound887 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound887 MAX_CYCLES = true)

private theorem cycleBound887_pos : 0 < cycleBound887 := by
  unfold cycleBound887 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim887 : W6SpaceOk 887 cfg887 spaceBound887 gammaNum887 gammaDen887 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg887 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound887 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum887 gammaDen887
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim887 :
    RiscvPrefixCertificate 887 (w6Image cfg887) cycleBound887 spaceBound887 gammaNum887 gammaDen887 :=
  w6_prefix_certificate cfg887
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound887_pos)
    (hW_max := cycleBound887_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim887)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim887_all_k)

#print axioms cert_w6_dim887

end HermiteSVP.W6.TargetDim887
