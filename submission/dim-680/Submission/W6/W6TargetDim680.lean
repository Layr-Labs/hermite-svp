import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim680

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-680` Global `#1` Target (`gamma = 4441129/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim680

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim680

def cfg680 : W6Config :=
  { maxDim := 680, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum680 : Nat := 4441129
def gammaDen680 : Nat := 10000

def cycleBound680 : Nat := w6TotalCycles cfg680 680

def spaceBound680 : Nat :=
  fixedSpaceBits 680 680 (w6Image cfg680) gammaNum680 gammaDen680 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound680_le : cycleBound680 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound680 MAX_CYCLES = true)

private theorem cycleBound680_pos : 0 < cycleBound680 := by
  unfold cycleBound680 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim680 : W6SpaceOk 680 cfg680 spaceBound680 gammaNum680 gammaDen680 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg680 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound680 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum680 gammaDen680
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim680 :
    RiscvPrefixCertificate 680 (w6Image cfg680) cycleBound680 spaceBound680 gammaNum680 gammaDen680 :=
  w6_prefix_certificate cfg680
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound680_pos)
    (hW_max := cycleBound680_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim680)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim680_all_k)

#print axioms cert_w6_dim680

end HermiteSVP.W6.TargetDim680
