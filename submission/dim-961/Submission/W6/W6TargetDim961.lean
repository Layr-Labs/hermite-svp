import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim961

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-961` Global `#1` Target (`gamma = 55960942/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim961

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim961

def cfg961 : W6Config :=
  { maxDim := 961, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum961 : Nat := 55960942
def gammaDen961 : Nat := 10000

def cycleBound961 : Nat := w6TotalCycles cfg961 961

def spaceBound961 : Nat :=
  fixedSpaceBits 961 961 (w6Image cfg961) gammaNum961 gammaDen961 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound961_le : cycleBound961 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound961 MAX_CYCLES = true)

private theorem cycleBound961_pos : 0 < cycleBound961 := by
  unfold cycleBound961 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim961 : W6SpaceOk 961 cfg961 spaceBound961 gammaNum961 gammaDen961 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg961 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound961 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum961 gammaDen961
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim961 :
    RiscvPrefixCertificate 961 (w6Image cfg961) cycleBound961 spaceBound961 gammaNum961 gammaDen961 :=
  w6_prefix_certificate cfg961
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound961_pos)
    (hW_max := cycleBound961_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim961)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim961_all_k)

#print axioms cert_w6_dim961

end HermiteSVP.W6.TargetDim961
