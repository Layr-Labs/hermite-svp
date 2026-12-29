import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim858

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 81`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-858` Global `#1` Target (`gamma = 22270158/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim858

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim858

def cfg858 : W6Config :=
  { maxDim := 858, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 81, tInner := 25 }

def gammaNum858 : Nat := 22270158
def gammaDen858 : Nat := 10000

def cycleBound858 : Nat := w6TotalCycles cfg858 858

def spaceBound858 : Nat :=
  fixedSpaceBits 858 858 (w6Image cfg858) gammaNum858 gammaDen858 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound858_le : cycleBound858 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound858 MAX_CYCLES = true)

private theorem cycleBound858_pos : 0 < cycleBound858 := by
  unfold cycleBound858 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim858 : W6SpaceOk 858 cfg858 spaceBound858 gammaNum858 gammaDen858 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg858 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound858 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum858 gammaDen858
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim858 :
    RiscvPrefixCertificate 858 (w6Image cfg858) cycleBound858 spaceBound858 gammaNum858 gammaDen858 :=
  w6_prefix_certificate cfg858
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound858_pos)
    (hW_max := cycleBound858_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim858)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim858_all_k)

#print axioms cert_w6_dim858

end HermiteSVP.W6.TargetDim858
