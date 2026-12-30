import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim865

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-865` Global `#1` Target (`gamma = 23706409/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim865

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim865

def cfg865 : W6Config :=
  { maxDim := 865, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum865 : Nat := 23706409
def gammaDen865 : Nat := 10000

def cycleBound865 : Nat := w6TotalCycles cfg865 865

def spaceBound865 : Nat :=
  fixedSpaceBits 865 865 (w6Image cfg865) gammaNum865 gammaDen865 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound865_le : cycleBound865 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound865 MAX_CYCLES = true)

private theorem cycleBound865_pos : 0 < cycleBound865 := by
  unfold cycleBound865 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim865 : W6SpaceOk 865 cfg865 spaceBound865 gammaNum865 gammaDen865 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg865 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound865 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum865 gammaDen865
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim865 :
    RiscvPrefixCertificate 865 (w6Image cfg865) cycleBound865 spaceBound865 gammaNum865 gammaDen865 :=
  w6_prefix_certificate cfg865
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound865_pos)
    (hW_max := cycleBound865_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim865)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim865_all_k)

#print axioms cert_w6_dim865

end HermiteSVP.W6.TargetDim865
