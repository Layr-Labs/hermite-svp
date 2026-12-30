import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim976

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-976` Global `#1` Target (`gamma = 64074927/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim976

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim976

def cfg976 : W6Config :=
  { maxDim := 976, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum976 : Nat := 64074927
def gammaDen976 : Nat := 10000

def cycleBound976 : Nat := w6TotalCycles cfg976 976

def spaceBound976 : Nat :=
  fixedSpaceBits 976 976 (w6Image cfg976) gammaNum976 gammaDen976 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound976_le : cycleBound976 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound976 MAX_CYCLES = true)

private theorem cycleBound976_pos : 0 < cycleBound976 := by
  unfold cycleBound976 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim976 : W6SpaceOk 976 cfg976 spaceBound976 gammaNum976 gammaDen976 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg976 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound976 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum976 gammaDen976
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim976 :
    RiscvPrefixCertificate 976 (w6Image cfg976) cycleBound976 spaceBound976 gammaNum976 gammaDen976 :=
  w6_prefix_certificate cfg976
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound976_pos)
    (hW_max := cycleBound976_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim976)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim976_all_k)

#print axioms cert_w6_dim976

end HermiteSVP.W6.TargetDim976
