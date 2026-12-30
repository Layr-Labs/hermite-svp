import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim906

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 76`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-906` Global `#1` Target (`gamma = 34191821/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim906

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim906

def cfg906 : W6Config :=
  { maxDim := 906, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 76, tInner := 25 }

def gammaNum906 : Nat := 34191821
def gammaDen906 : Nat := 10000

def cycleBound906 : Nat := w6TotalCycles cfg906 906

def spaceBound906 : Nat :=
  fixedSpaceBits 906 906 (w6Image cfg906) gammaNum906 gammaDen906 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound906_le : cycleBound906 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound906 MAX_CYCLES = true)

private theorem cycleBound906_pos : 0 < cycleBound906 := by
  unfold cycleBound906 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim906 : W6SpaceOk 906 cfg906 spaceBound906 gammaNum906 gammaDen906 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg906 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound906 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum906 gammaDen906
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim906 :
    RiscvPrefixCertificate 906 (w6Image cfg906) cycleBound906 spaceBound906 gammaNum906 gammaDen906 :=
  w6_prefix_certificate cfg906
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound906_pos)
    (hW_max := cycleBound906_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim906)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim906_all_k)

#print axioms cert_w6_dim906

end HermiteSVP.W6.TargetDim906
