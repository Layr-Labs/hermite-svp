import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim890

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-890` Global `#1` Target (`gamma = 29637865/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim890

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim890

def cfg890 : W6Config :=
  { maxDim := 890, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum890 : Nat := 29637865
def gammaDen890 : Nat := 10000

def cycleBound890 : Nat := w6TotalCycles cfg890 890

def spaceBound890 : Nat :=
  fixedSpaceBits 890 890 (w6Image cfg890) gammaNum890 gammaDen890 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound890_le : cycleBound890 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound890 MAX_CYCLES = true)

private theorem cycleBound890_pos : 0 < cycleBound890 := by
  unfold cycleBound890 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim890 : W6SpaceOk 890 cfg890 spaceBound890 gammaNum890 gammaDen890 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg890 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound890 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum890 gammaDen890
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim890 :
    RiscvPrefixCertificate 890 (w6Image cfg890) cycleBound890 spaceBound890 gammaNum890 gammaDen890 :=
  w6_prefix_certificate cfg890
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound890_pos)
    (hW_max := cycleBound890_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim890)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim890_all_k)

#print axioms cert_w6_dim890

end HermiteSVP.W6.TargetDim890
