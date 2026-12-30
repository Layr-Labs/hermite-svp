import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim979

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-979` Global `#1` Target (`gamma = 65828622/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim979

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim979

def cfg979 : W6Config :=
  { maxDim := 979, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum979 : Nat := 65828622
def gammaDen979 : Nat := 10000

def cycleBound979 : Nat := w6TotalCycles cfg979 979

def spaceBound979 : Nat :=
  fixedSpaceBits 979 979 (w6Image cfg979) gammaNum979 gammaDen979 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound979_le : cycleBound979 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound979 MAX_CYCLES = true)

private theorem cycleBound979_pos : 0 < cycleBound979 := by
  unfold cycleBound979 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim979 : W6SpaceOk 979 cfg979 spaceBound979 gammaNum979 gammaDen979 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg979 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound979 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum979 gammaDen979
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim979 :
    RiscvPrefixCertificate 979 (w6Image cfg979) cycleBound979 spaceBound979 gammaNum979 gammaDen979 :=
  w6_prefix_certificate cfg979
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound979_pos)
    (hW_max := cycleBound979_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim979)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim979_all_k)

#print axioms cert_w6_dim979

end HermiteSVP.W6.TargetDim979
