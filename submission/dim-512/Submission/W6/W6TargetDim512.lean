import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim512

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 159`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-512` Global `#1` Target (`gamma = 1023748/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim512

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim512

def cfg512 : W6Config :=
  { maxDim := 512, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 159, tInner := 25 }

def gammaNum512 : Nat := 1023748
def gammaDen512 : Nat := 10000

def cycleBound512 : Nat := w6TotalCycles cfg512 512

def spaceBound512 : Nat :=
  fixedSpaceBits 512 512 (w6Image cfg512) gammaNum512 gammaDen512 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound512_le : cycleBound512 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound512 MAX_CYCLES = true)

private theorem cycleBound512_pos : 0 < cycleBound512 := by
  unfold cycleBound512 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim512 : W6SpaceOk 512 cfg512 spaceBound512 gammaNum512 gammaDen512 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg512 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound512 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum512 gammaDen512
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim512 :
    RiscvPrefixCertificate 512 (w6Image cfg512) cycleBound512 spaceBound512 gammaNum512 gammaDen512 :=
  w6_prefix_certificate cfg512
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound512_pos)
    (hW_max := cycleBound512_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim512)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim512_all_k)

#print axioms cert_w6_dim512

end HermiteSVP.W6.TargetDim512
