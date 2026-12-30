import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim977

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-977` Global `#1` Target (`gamma = 64654154/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim977

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim977

def cfg977 : W6Config :=
  { maxDim := 977, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum977 : Nat := 64654154
def gammaDen977 : Nat := 10000

def cycleBound977 : Nat := w6TotalCycles cfg977 977

def spaceBound977 : Nat :=
  fixedSpaceBits 977 977 (w6Image cfg977) gammaNum977 gammaDen977 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound977_le : cycleBound977 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound977 MAX_CYCLES = true)

private theorem cycleBound977_pos : 0 < cycleBound977 := by
  unfold cycleBound977 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim977 : W6SpaceOk 977 cfg977 spaceBound977 gammaNum977 gammaDen977 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg977 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound977 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum977 gammaDen977
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim977 :
    RiscvPrefixCertificate 977 (w6Image cfg977) cycleBound977 spaceBound977 gammaNum977 gammaDen977 :=
  w6_prefix_certificate cfg977
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound977_pos)
    (hW_max := cycleBound977_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim977)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim977_all_k)

#print axioms cert_w6_dim977

end HermiteSVP.W6.TargetDim977
