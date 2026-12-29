import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim814

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 86`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-814` Global `#1` Target (`gamma = 15037734/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim814

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim814

def cfg814 : W6Config :=
  { maxDim := 814, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 86, tInner := 25 }

def gammaNum814 : Nat := 15037734
def gammaDen814 : Nat := 10000

def cycleBound814 : Nat := w6TotalCycles cfg814 814

def spaceBound814 : Nat :=
  fixedSpaceBits 814 814 (w6Image cfg814) gammaNum814 gammaDen814 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound814_le : cycleBound814 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound814 MAX_CYCLES = true)

private theorem cycleBound814_pos : 0 < cycleBound814 := by
  unfold cycleBound814 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim814 : W6SpaceOk 814 cfg814 spaceBound814 gammaNum814 gammaDen814 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg814 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound814 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum814 gammaDen814
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim814 :
    RiscvPrefixCertificate 814 (w6Image cfg814) cycleBound814 spaceBound814 gammaNum814 gammaDen814 :=
  w6_prefix_certificate cfg814
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound814_pos)
    (hW_max := cycleBound814_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim814)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim814_all_k)

#print axioms cert_w6_dim814

end HermiteSVP.W6.TargetDim814
