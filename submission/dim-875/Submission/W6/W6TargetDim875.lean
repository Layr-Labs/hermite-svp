import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim875

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-875` Global `#1` Target (`gamma = 25920744/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim875

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim875

def cfg875 : W6Config :=
  { maxDim := 875, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum875 : Nat := 25920744
def gammaDen875 : Nat := 10000

def cycleBound875 : Nat := w6TotalCycles cfg875 875

def spaceBound875 : Nat :=
  fixedSpaceBits 875 875 (w6Image cfg875) gammaNum875 gammaDen875 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound875_le : cycleBound875 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound875 MAX_CYCLES = true)

private theorem cycleBound875_pos : 0 < cycleBound875 := by
  unfold cycleBound875 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim875 : W6SpaceOk 875 cfg875 spaceBound875 gammaNum875 gammaDen875 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg875 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound875 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum875 gammaDen875
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim875 :
    RiscvPrefixCertificate 875 (w6Image cfg875) cycleBound875 spaceBound875 gammaNum875 gammaDen875 :=
  w6_prefix_certificate cfg875
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound875_pos)
    (hW_max := cycleBound875_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim875)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim875_all_k)

#print axioms cert_w6_dim875

end HermiteSVP.W6.TargetDim875
