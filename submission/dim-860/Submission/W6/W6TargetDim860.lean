import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim860

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 81`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-860` Global `#1` Target (`gamma = 22671359/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim860

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim860

def cfg860 : W6Config :=
  { maxDim := 860, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 81, tInner := 25 }

def gammaNum860 : Nat := 22671359
def gammaDen860 : Nat := 10000

def cycleBound860 : Nat := w6TotalCycles cfg860 860

def spaceBound860 : Nat :=
  fixedSpaceBits 860 860 (w6Image cfg860) gammaNum860 gammaDen860 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound860_le : cycleBound860 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound860 MAX_CYCLES = true)

private theorem cycleBound860_pos : 0 < cycleBound860 := by
  unfold cycleBound860 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim860 : W6SpaceOk 860 cfg860 spaceBound860 gammaNum860 gammaDen860 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg860 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound860 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum860 gammaDen860
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim860 :
    RiscvPrefixCertificate 860 (w6Image cfg860) cycleBound860 spaceBound860 gammaNum860 gammaDen860 :=
  w6_prefix_certificate cfg860
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound860_pos)
    (hW_max := cycleBound860_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim860)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim860_all_k)

#print axioms cert_w6_dim860

end HermiteSVP.W6.TargetDim860
