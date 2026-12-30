import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim969

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-969` Global `#1` Target (`gamma = 60144066/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim969

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim969

def cfg969 : W6Config :=
  { maxDim := 969, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum969 : Nat := 60144066
def gammaDen969 : Nat := 10000

def cycleBound969 : Nat := w6TotalCycles cfg969 969

def spaceBound969 : Nat :=
  fixedSpaceBits 969 969 (w6Image cfg969) gammaNum969 gammaDen969 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound969_le : cycleBound969 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound969 MAX_CYCLES = true)

private theorem cycleBound969_pos : 0 < cycleBound969 := by
  unfold cycleBound969 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim969 : W6SpaceOk 969 cfg969 spaceBound969 gammaNum969 gammaDen969 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg969 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound969 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum969 gammaDen969
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim969 :
    RiscvPrefixCertificate 969 (w6Image cfg969) cycleBound969 spaceBound969 gammaNum969 gammaDen969 :=
  w6_prefix_certificate cfg969
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound969_pos)
    (hW_max := cycleBound969_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim969)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim969_all_k)

#print axioms cert_w6_dim969

end HermiteSVP.W6.TargetDim969
