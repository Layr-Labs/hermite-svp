import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim913

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 75`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-913` Global `#1` Target (`gamma = 36400305/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim913

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim913

def cfg913 : W6Config :=
  { maxDim := 913, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 75, tInner := 25 }

def gammaNum913 : Nat := 36400305
def gammaDen913 : Nat := 10000

def cycleBound913 : Nat := w6TotalCycles cfg913 913

def spaceBound913 : Nat :=
  fixedSpaceBits 913 913 (w6Image cfg913) gammaNum913 gammaDen913 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound913_le : cycleBound913 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound913 MAX_CYCLES = true)

private theorem cycleBound913_pos : 0 < cycleBound913 := by
  unfold cycleBound913 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim913 : W6SpaceOk 913 cfg913 spaceBound913 gammaNum913 gammaDen913 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg913 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound913 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum913 gammaDen913
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim913 :
    RiscvPrefixCertificate 913 (w6Image cfg913) cycleBound913 spaceBound913 gammaNum913 gammaDen913 :=
  w6_prefix_certificate cfg913
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound913_pos)
    (hW_max := cycleBound913_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim913)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim913_all_k)

#print axioms cert_w6_dim913

end HermiteSVP.W6.TargetDim913
