import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim686

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 43`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-686` Global `#1` Target (`gamma = 4683967/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim686

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim686

def cfg686 : W6Config :=
  { maxDim := 686, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 43, tInner := 25 }

def gammaNum686 : Nat := 4683967
def gammaDen686 : Nat := 10000

def cycleBound686 : Nat := w6TotalCycles cfg686 686

def spaceBound686 : Nat :=
  fixedSpaceBits 686 686 (w6Image cfg686) gammaNum686 gammaDen686 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound686_le : cycleBound686 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound686 MAX_CYCLES = true)

private theorem cycleBound686_pos : 0 < cycleBound686 := by
  unfold cycleBound686 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim686 : W6SpaceOk 686 cfg686 spaceBound686 gammaNum686 gammaDen686 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg686 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound686 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum686 gammaDen686
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim686 :
    RiscvPrefixCertificate 686 (w6Image cfg686) cycleBound686 spaceBound686 gammaNum686 gammaDen686 :=
  w6_prefix_certificate cfg686
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound686_pos)
    (hW_max := cycleBound686_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim686)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim686_all_k)

#print axioms cert_w6_dim686

end HermiteSVP.W6.TargetDim686
