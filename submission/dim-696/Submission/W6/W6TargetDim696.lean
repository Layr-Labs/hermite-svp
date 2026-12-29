import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim696

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 105`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-696` Global `#1` Target (`gamma = 5250648/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim696

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim696

def cfg696 : W6Config :=
  { maxDim := 696, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 105, tInner := 25 }

def gammaNum696 : Nat := 5250648
def gammaDen696 : Nat := 10000

def cycleBound696 : Nat := w6TotalCycles cfg696 696

def spaceBound696 : Nat :=
  fixedSpaceBits 696 696 (w6Image cfg696) gammaNum696 gammaDen696 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound696_le : cycleBound696 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound696 MAX_CYCLES = true)

private theorem cycleBound696_pos : 0 < cycleBound696 := by
  unfold cycleBound696 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim696 : W6SpaceOk 696 cfg696 spaceBound696 gammaNum696 gammaDen696 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg696 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound696 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum696 gammaDen696
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim696 :
    RiscvPrefixCertificate 696 (w6Image cfg696) cycleBound696 spaceBound696 gammaNum696 gammaDen696 :=
  w6_prefix_certificate cfg696
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound696_pos)
    (hW_max := cycleBound696_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim696)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim696_all_k)

#print axioms cert_w6_dim696

end HermiteSVP.W6.TargetDim696
