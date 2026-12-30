import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim955

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-955` Global `#1` Target (`gamma = 53029450/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim955

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim955

def cfg955 : W6Config :=
  { maxDim := 955, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum955 : Nat := 53029450
def gammaDen955 : Nat := 10000

def cycleBound955 : Nat := w6TotalCycles cfg955 955

def spaceBound955 : Nat :=
  fixedSpaceBits 955 955 (w6Image cfg955) gammaNum955 gammaDen955 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound955_le : cycleBound955 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound955 MAX_CYCLES = true)

private theorem cycleBound955_pos : 0 < cycleBound955 := by
  unfold cycleBound955 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim955 : W6SpaceOk 955 cfg955 spaceBound955 gammaNum955 gammaDen955 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg955 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound955 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum955 gammaDen955
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim955 :
    RiscvPrefixCertificate 955 (w6Image cfg955) cycleBound955 spaceBound955 gammaNum955 gammaDen955 :=
  w6_prefix_certificate cfg955
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound955_pos)
    (hW_max := cycleBound955_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim955)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim955_all_k)

#print axioms cert_w6_dim955

end HermiteSVP.W6.TargetDim955
