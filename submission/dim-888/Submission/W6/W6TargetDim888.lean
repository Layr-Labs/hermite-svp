import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim888

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-888` Global `#1` Target (`gamma = 29112568/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim888

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim888

def cfg888 : W6Config :=
  { maxDim := 888, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum888 : Nat := 29112568
def gammaDen888 : Nat := 10000

def cycleBound888 : Nat := w6TotalCycles cfg888 888

def spaceBound888 : Nat :=
  fixedSpaceBits 888 888 (w6Image cfg888) gammaNum888 gammaDen888 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound888_le : cycleBound888 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound888 MAX_CYCLES = true)

private theorem cycleBound888_pos : 0 < cycleBound888 := by
  unfold cycleBound888 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim888 : W6SpaceOk 888 cfg888 spaceBound888 gammaNum888 gammaDen888 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg888 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound888 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum888 gammaDen888
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim888 :
    RiscvPrefixCertificate 888 (w6Image cfg888) cycleBound888 spaceBound888 gammaNum888 gammaDen888 :=
  w6_prefix_certificate cfg888
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound888_pos)
    (hW_max := cycleBound888_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim888)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim888_all_k)

#print axioms cert_w6_dim888

end HermiteSVP.W6.TargetDim888
