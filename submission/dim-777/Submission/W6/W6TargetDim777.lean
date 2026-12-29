import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim777

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 91`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-777` Global `#1` Target (`gamma = 10810155/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim777

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim777

def cfg777 : W6Config :=
  { maxDim := 777, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 91, tInner := 25 }

def gammaNum777 : Nat := 10810155
def gammaDen777 : Nat := 10000

def cycleBound777 : Nat := w6TotalCycles cfg777 777

def spaceBound777 : Nat :=
  fixedSpaceBits 777 777 (w6Image cfg777) gammaNum777 gammaDen777 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound777_le : cycleBound777 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound777 MAX_CYCLES = true)

private theorem cycleBound777_pos : 0 < cycleBound777 := by
  unfold cycleBound777 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim777 : W6SpaceOk 777 cfg777 spaceBound777 gammaNum777 gammaDen777 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg777 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound777 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum777 gammaDen777
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim777 :
    RiscvPrefixCertificate 777 (w6Image cfg777) cycleBound777 spaceBound777 gammaNum777 gammaDen777 :=
  w6_prefix_certificate cfg777
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound777_pos)
    (hW_max := cycleBound777_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim777)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim777_all_k)

#print axioms cert_w6_dim777

end HermiteSVP.W6.TargetDim777
