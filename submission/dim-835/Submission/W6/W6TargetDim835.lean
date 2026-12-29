import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim835

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 84`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-835` Global `#1` Target (`gamma = 18136951/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim835

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim835

def cfg835 : W6Config :=
  { maxDim := 835, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 84, tInner := 25 }

def gammaNum835 : Nat := 18136951
def gammaDen835 : Nat := 10000

def cycleBound835 : Nat := w6TotalCycles cfg835 835

def spaceBound835 : Nat :=
  fixedSpaceBits 835 835 (w6Image cfg835) gammaNum835 gammaDen835 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound835_le : cycleBound835 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound835 MAX_CYCLES = true)

private theorem cycleBound835_pos : 0 < cycleBound835 := by
  unfold cycleBound835 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim835 : W6SpaceOk 835 cfg835 spaceBound835 gammaNum835 gammaDen835 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg835 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound835 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum835 gammaDen835
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim835 :
    RiscvPrefixCertificate 835 (w6Image cfg835) cycleBound835 spaceBound835 gammaNum835 gammaDen835 :=
  w6_prefix_certificate cfg835
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound835_pos)
    (hW_max := cycleBound835_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim835)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim835_all_k)

#print axioms cert_w6_dim835

end HermiteSVP.W6.TargetDim835
