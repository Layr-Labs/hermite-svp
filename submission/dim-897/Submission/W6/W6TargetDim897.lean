import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim897

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-897` Global `#1` Target (`gamma = 31549370/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim897

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim897

def cfg897 : W6Config :=
  { maxDim := 897, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum897 : Nat := 31549370
def gammaDen897 : Nat := 10000

def cycleBound897 : Nat := w6TotalCycles cfg897 897

def spaceBound897 : Nat :=
  fixedSpaceBits 897 897 (w6Image cfg897) gammaNum897 gammaDen897 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound897_le : cycleBound897 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound897 MAX_CYCLES = true)

private theorem cycleBound897_pos : 0 < cycleBound897 := by
  unfold cycleBound897 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim897 : W6SpaceOk 897 cfg897 spaceBound897 gammaNum897 gammaDen897 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg897 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound897 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum897 gammaDen897
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim897 :
    RiscvPrefixCertificate 897 (w6Image cfg897) cycleBound897 spaceBound897 gammaNum897 gammaDen897 :=
  w6_prefix_certificate cfg897
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound897_pos)
    (hW_max := cycleBound897_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim897)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim897_all_k)

#print axioms cert_w6_dim897

end HermiteSVP.W6.TargetDim897
