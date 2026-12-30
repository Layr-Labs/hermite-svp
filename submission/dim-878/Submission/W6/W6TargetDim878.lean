import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim878

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-878` Global `#1` Target (`gamma = 26624598/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim878

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim878

def cfg878 : W6Config :=
  { maxDim := 878, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum878 : Nat := 26624598
def gammaDen878 : Nat := 10000

def cycleBound878 : Nat := w6TotalCycles cfg878 878

def spaceBound878 : Nat :=
  fixedSpaceBits 878 878 (w6Image cfg878) gammaNum878 gammaDen878 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound878_le : cycleBound878 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound878 MAX_CYCLES = true)

private theorem cycleBound878_pos : 0 < cycleBound878 := by
  unfold cycleBound878 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim878 : W6SpaceOk 878 cfg878 spaceBound878 gammaNum878 gammaDen878 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg878 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound878 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum878 gammaDen878
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim878 :
    RiscvPrefixCertificate 878 (w6Image cfg878) cycleBound878 spaceBound878 gammaNum878 gammaDen878 :=
  w6_prefix_certificate cfg878
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound878_pos)
    (hW_max := cycleBound878_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim878)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim878_all_k)

#print axioms cert_w6_dim878

end HermiteSVP.W6.TargetDim878
