import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim697

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 105`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-697` Global `#1` Target (`gamma = 5297615/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim697

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim697

def cfg697 : W6Config :=
  { maxDim := 697, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 105, tInner := 25 }

def gammaNum697 : Nat := 5297615
def gammaDen697 : Nat := 10000

def cycleBound697 : Nat := w6TotalCycles cfg697 697

def spaceBound697 : Nat :=
  fixedSpaceBits 697 697 (w6Image cfg697) gammaNum697 gammaDen697 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound697_le : cycleBound697 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound697 MAX_CYCLES = true)

private theorem cycleBound697_pos : 0 < cycleBound697 := by
  unfold cycleBound697 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim697 : W6SpaceOk 697 cfg697 spaceBound697 gammaNum697 gammaDen697 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg697 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound697 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum697 gammaDen697
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim697 :
    RiscvPrefixCertificate 697 (w6Image cfg697) cycleBound697 spaceBound697 gammaNum697 gammaDen697 :=
  w6_prefix_certificate cfg697
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound697_pos)
    (hW_max := cycleBound697_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim697)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim697_all_k)

#print axioms cert_w6_dim697

end HermiteSVP.W6.TargetDim697
