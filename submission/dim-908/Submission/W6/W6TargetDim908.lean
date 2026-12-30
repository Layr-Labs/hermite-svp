import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim908

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 76`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-908` Global `#1` Target (`gamma = 34808377/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim908

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim908

def cfg908 : W6Config :=
  { maxDim := 908, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 76, tInner := 25 }

def gammaNum908 : Nat := 34808377
def gammaDen908 : Nat := 10000

def cycleBound908 : Nat := w6TotalCycles cfg908 908

def spaceBound908 : Nat :=
  fixedSpaceBits 908 908 (w6Image cfg908) gammaNum908 gammaDen908 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound908_le : cycleBound908 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound908 MAX_CYCLES = true)

private theorem cycleBound908_pos : 0 < cycleBound908 := by
  unfold cycleBound908 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim908 : W6SpaceOk 908 cfg908 spaceBound908 gammaNum908 gammaDen908 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg908 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound908 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum908 gammaDen908
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim908 :
    RiscvPrefixCertificate 908 (w6Image cfg908) cycleBound908 spaceBound908 gammaNum908 gammaDen908 :=
  w6_prefix_certificate cfg908
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound908_pos)
    (hW_max := cycleBound908_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim908)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim908_all_k)

#print axioms cert_w6_dim908

end HermiteSVP.W6.TargetDim908
