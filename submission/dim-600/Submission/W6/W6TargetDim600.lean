import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim600

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 128`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-600` Global `#1` Target (`gamma = 2233459/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim600

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim600

def cfg600 : W6Config :=
  { maxDim := 600, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 128, tInner := 25 }

def gammaNum600 : Nat := 2233459
def gammaDen600 : Nat := 10000

def cycleBound600 : Nat := w6TotalCycles cfg600 600

def spaceBound600 : Nat :=
  fixedSpaceBits 600 600 (w6Image cfg600) gammaNum600 gammaDen600 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound600_le : cycleBound600 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound600 MAX_CYCLES = true)

private theorem cycleBound600_pos : 0 < cycleBound600 := by
  unfold cycleBound600 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim600 : W6SpaceOk 600 cfg600 spaceBound600 gammaNum600 gammaDen600 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg600 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound600 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum600 gammaDen600
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim600 :
    RiscvPrefixCertificate 600 (w6Image cfg600) cycleBound600 spaceBound600 gammaNum600 gammaDen600 :=
  w6_prefix_certificate cfg600
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound600_pos)
    (hW_max := cycleBound600_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim600)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim600_all_k)

#print axioms cert_w6_dim600

end HermiteSVP.W6.TargetDim600
