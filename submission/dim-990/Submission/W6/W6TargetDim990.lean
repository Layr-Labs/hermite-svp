import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim990

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-990` Global `#1` Target (`gamma = 72731847/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim990

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim990

def cfg990 : W6Config :=
  { maxDim := 990, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum990 : Nat := 72731847
def gammaDen990 : Nat := 10000

def cycleBound990 : Nat := w6TotalCycles cfg990 990

def spaceBound990 : Nat :=
  fixedSpaceBits 990 990 (w6Image cfg990) gammaNum990 gammaDen990 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound990_le : cycleBound990 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound990 MAX_CYCLES = true)

private theorem cycleBound990_pos : 0 < cycleBound990 := by
  unfold cycleBound990 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim990 : W6SpaceOk 990 cfg990 spaceBound990 gammaNum990 gammaDen990 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg990 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound990 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum990 gammaDen990
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim990 :
    RiscvPrefixCertificate 990 (w6Image cfg990) cycleBound990 spaceBound990 gammaNum990 gammaDen990 :=
  w6_prefix_certificate cfg990
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound990_pos)
    (hW_max := cycleBound990_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim990)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim990_all_k)

#print axioms cert_w6_dim990

end HermiteSVP.W6.TargetDim990
