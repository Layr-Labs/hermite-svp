import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim884

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-884` Global `#1` Target (`gamma = 28090619/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim884

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim884

def cfg884 : W6Config :=
  { maxDim := 884, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum884 : Nat := 28090619
def gammaDen884 : Nat := 10000

def cycleBound884 : Nat := w6TotalCycles cfg884 884

def spaceBound884 : Nat :=
  fixedSpaceBits 884 884 (w6Image cfg884) gammaNum884 gammaDen884 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound884_le : cycleBound884 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound884 MAX_CYCLES = true)

private theorem cycleBound884_pos : 0 < cycleBound884 := by
  unfold cycleBound884 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim884 : W6SpaceOk 884 cfg884 spaceBound884 gammaNum884 gammaDen884 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg884 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound884 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum884 gammaDen884
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim884 :
    RiscvPrefixCertificate 884 (w6Image cfg884) cycleBound884 spaceBound884 gammaNum884 gammaDen884 :=
  w6_prefix_certificate cfg884
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound884_pos)
    (hW_max := cycleBound884_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim884)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim884_all_k)

#print axioms cert_w6_dim884

end HermiteSVP.W6.TargetDim884
