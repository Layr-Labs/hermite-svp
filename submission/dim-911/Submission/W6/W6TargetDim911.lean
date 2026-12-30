import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim911

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 75`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-911` Global `#1` Target (`gamma = 35755412/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim911

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim911

def cfg911 : W6Config :=
  { maxDim := 911, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 75, tInner := 25 }

def gammaNum911 : Nat := 35755412
def gammaDen911 : Nat := 10000

def cycleBound911 : Nat := w6TotalCycles cfg911 911

def spaceBound911 : Nat :=
  fixedSpaceBits 911 911 (w6Image cfg911) gammaNum911 gammaDen911 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound911_le : cycleBound911 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound911 MAX_CYCLES = true)

private theorem cycleBound911_pos : 0 < cycleBound911 := by
  unfold cycleBound911 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim911 : W6SpaceOk 911 cfg911 spaceBound911 gammaNum911 gammaDen911 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg911 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound911 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum911 gammaDen911
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim911 :
    RiscvPrefixCertificate 911 (w6Image cfg911) cycleBound911 spaceBound911 gammaNum911 gammaDen911 :=
  w6_prefix_certificate cfg911
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound911_pos)
    (hW_max := cycleBound911_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim911)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim911_all_k)

#print axioms cert_w6_dim911

end HermiteSVP.W6.TargetDim911
