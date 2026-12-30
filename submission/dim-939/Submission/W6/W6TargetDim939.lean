import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim939

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 73`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-939` Global `#1` Target (`gamma = 45935923/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim939

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim939

def cfg939 : W6Config :=
  { maxDim := 939, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 73, tInner := 25 }

def gammaNum939 : Nat := 45935923
def gammaDen939 : Nat := 10000

def cycleBound939 : Nat := w6TotalCycles cfg939 939

def spaceBound939 : Nat :=
  fixedSpaceBits 939 939 (w6Image cfg939) gammaNum939 gammaDen939 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound939_le : cycleBound939 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound939 MAX_CYCLES = true)

private theorem cycleBound939_pos : 0 < cycleBound939 := by
  unfold cycleBound939 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim939 : W6SpaceOk 939 cfg939 spaceBound939 gammaNum939 gammaDen939 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg939 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound939 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum939 gammaDen939
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim939 :
    RiscvPrefixCertificate 939 (w6Image cfg939) cycleBound939 spaceBound939 gammaNum939 gammaDen939 :=
  w6_prefix_certificate cfg939
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound939_pos)
    (hW_max := cycleBound939_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim939)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim939_all_k)

#print axioms cert_w6_dim939

end HermiteSVP.W6.TargetDim939
