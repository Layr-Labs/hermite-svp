import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim781

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 91`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-781` Global `#1` Target (`gamma = 11202572/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim781

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim781

def cfg781 : W6Config :=
  { maxDim := 781, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 91, tInner := 25 }

def gammaNum781 : Nat := 11202572
def gammaDen781 : Nat := 10000

def cycleBound781 : Nat := w6TotalCycles cfg781 781

def spaceBound781 : Nat :=
  fixedSpaceBits 781 781 (w6Image cfg781) gammaNum781 gammaDen781 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound781_le : cycleBound781 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound781 MAX_CYCLES = true)

private theorem cycleBound781_pos : 0 < cycleBound781 := by
  unfold cycleBound781 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim781 : W6SpaceOk 781 cfg781 spaceBound781 gammaNum781 gammaDen781 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg781 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound781 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum781 gammaDen781
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim781 :
    RiscvPrefixCertificate 781 (w6Image cfg781) cycleBound781 spaceBound781 gammaNum781 gammaDen781 :=
  w6_prefix_certificate cfg781
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound781_pos)
    (hW_max := cycleBound781_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim781)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim781_all_k)

#print axioms cert_w6_dim781

end HermiteSVP.W6.TargetDim781
