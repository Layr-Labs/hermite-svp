import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim927

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 74`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-927` Global `#1` Target (`gamma = 41256019/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim927

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim927

def cfg927 : W6Config :=
  { maxDim := 927, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 74, tInner := 25 }

def gammaNum927 : Nat := 41256019
def gammaDen927 : Nat := 10000

def cycleBound927 : Nat := w6TotalCycles cfg927 927

def spaceBound927 : Nat :=
  fixedSpaceBits 927 927 (w6Image cfg927) gammaNum927 gammaDen927 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound927_le : cycleBound927 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound927 MAX_CYCLES = true)

private theorem cycleBound927_pos : 0 < cycleBound927 := by
  unfold cycleBound927 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim927 : W6SpaceOk 927 cfg927 spaceBound927 gammaNum927 gammaDen927 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg927 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound927 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum927 gammaDen927
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim927 :
    RiscvPrefixCertificate 927 (w6Image cfg927) cycleBound927 spaceBound927 gammaNum927 gammaDen927 :=
  w6_prefix_certificate cfg927
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound927_pos)
    (hW_max := cycleBound927_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim927)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim927_all_k)

#print axioms cert_w6_dim927

end HermiteSVP.W6.TargetDim927
