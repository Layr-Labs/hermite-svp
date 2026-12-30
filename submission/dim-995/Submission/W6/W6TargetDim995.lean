import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim995

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-995` Global `#1` Target (`gamma = 76092840/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim995

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim995

def cfg995 : W6Config :=
  { maxDim := 995, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum995 : Nat := 76092840
def gammaDen995 : Nat := 10000

def cycleBound995 : Nat := w6TotalCycles cfg995 995

def spaceBound995 : Nat :=
  fixedSpaceBits 995 995 (w6Image cfg995) gammaNum995 gammaDen995 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound995_le : cycleBound995 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound995 MAX_CYCLES = true)

private theorem cycleBound995_pos : 0 < cycleBound995 := by
  unfold cycleBound995 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim995 : W6SpaceOk 995 cfg995 spaceBound995 gammaNum995 gammaDen995 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg995 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound995 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum995 gammaDen995
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim995 :
    RiscvPrefixCertificate 995 (w6Image cfg995) cycleBound995 spaceBound995 gammaNum995 gammaDen995 :=
  w6_prefix_certificate cfg995
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound995_pos)
    (hW_max := cycleBound995_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim995)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim995_all_k)

#print axioms cert_w6_dim995

end HermiteSVP.W6.TargetDim995
