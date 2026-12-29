import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim847

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 82`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-847` Global `#1` Target (`gamma = 20187303/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim847

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim847

def cfg847 : W6Config :=
  { maxDim := 847, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 82, tInner := 25 }

def gammaNum847 : Nat := 20187303
def gammaDen847 : Nat := 10000

def cycleBound847 : Nat := w6TotalCycles cfg847 847

def spaceBound847 : Nat :=
  fixedSpaceBits 847 847 (w6Image cfg847) gammaNum847 gammaDen847 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound847_le : cycleBound847 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound847 MAX_CYCLES = true)

private theorem cycleBound847_pos : 0 < cycleBound847 := by
  unfold cycleBound847 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim847 : W6SpaceOk 847 cfg847 spaceBound847 gammaNum847 gammaDen847 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg847 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound847 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum847 gammaDen847
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim847 :
    RiscvPrefixCertificate 847 (w6Image cfg847) cycleBound847 spaceBound847 gammaNum847 gammaDen847 :=
  w6_prefix_certificate cfg847
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound847_pos)
    (hW_max := cycleBound847_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim847)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim847_all_k)

#print axioms cert_w6_dim847

end HermiteSVP.W6.TargetDim847
