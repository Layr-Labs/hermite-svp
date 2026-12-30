import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim944

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-944` Global `#1` Target (`gamma = 48045123/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim944

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim944

def cfg944 : W6Config :=
  { maxDim := 944, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum944 : Nat := 48045123
def gammaDen944 : Nat := 10000

def cycleBound944 : Nat := w6TotalCycles cfg944 944

def spaceBound944 : Nat :=
  fixedSpaceBits 944 944 (w6Image cfg944) gammaNum944 gammaDen944 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound944_le : cycleBound944 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound944 MAX_CYCLES = true)

private theorem cycleBound944_pos : 0 < cycleBound944 := by
  unfold cycleBound944 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim944 : W6SpaceOk 944 cfg944 spaceBound944 gammaNum944 gammaDen944 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg944 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound944 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum944 gammaDen944
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim944 :
    RiscvPrefixCertificate 944 (w6Image cfg944) cycleBound944 spaceBound944 gammaNum944 gammaDen944 :=
  w6_prefix_certificate cfg944
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound944_pos)
    (hW_max := cycleBound944_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim944)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim944_all_k)

#print axioms cert_w6_dim944

end HermiteSVP.W6.TargetDim944
