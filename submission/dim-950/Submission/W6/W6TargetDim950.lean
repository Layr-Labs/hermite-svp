import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim950

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-950` Global `#1` Target (`gamma = 50696453/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim950

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim950

def cfg950 : W6Config :=
  { maxDim := 950, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum950 : Nat := 50696453
def gammaDen950 : Nat := 10000

def cycleBound950 : Nat := w6TotalCycles cfg950 950

def spaceBound950 : Nat :=
  fixedSpaceBits 950 950 (w6Image cfg950) gammaNum950 gammaDen950 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound950_le : cycleBound950 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound950 MAX_CYCLES = true)

private theorem cycleBound950_pos : 0 < cycleBound950 := by
  unfold cycleBound950 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim950 : W6SpaceOk 950 cfg950 spaceBound950 gammaNum950 gammaDen950 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg950 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound950 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum950 gammaDen950
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim950 :
    RiscvPrefixCertificate 950 (w6Image cfg950) cycleBound950 spaceBound950 gammaNum950 gammaDen950 :=
  w6_prefix_certificate cfg950
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound950_pos)
    (hW_max := cycleBound950_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim950)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim950_all_k)

#print axioms cert_w6_dim950

end HermiteSVP.W6.TargetDim950
