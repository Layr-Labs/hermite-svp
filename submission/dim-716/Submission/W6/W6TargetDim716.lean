import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim716

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 101`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-716` Global `#1` Target (`gamma = 6274693/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim716

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim716

def cfg716 : W6Config :=
  { maxDim := 716, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 101, tInner := 25 }

def gammaNum716 : Nat := 6274693
def gammaDen716 : Nat := 10000

def cycleBound716 : Nat := w6TotalCycles cfg716 716

def spaceBound716 : Nat :=
  fixedSpaceBits 716 716 (w6Image cfg716) gammaNum716 gammaDen716 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound716_le : cycleBound716 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound716 MAX_CYCLES = true)

private theorem cycleBound716_pos : 0 < cycleBound716 := by
  unfold cycleBound716 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim716 : W6SpaceOk 716 cfg716 spaceBound716 gammaNum716 gammaDen716 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg716 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound716 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum716 gammaDen716
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim716 :
    RiscvPrefixCertificate 716 (w6Image cfg716) cycleBound716 spaceBound716 gammaNum716 gammaDen716 :=
  w6_prefix_certificate cfg716
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound716_pos)
    (hW_max := cycleBound716_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim716)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim716_all_k)

#print axioms cert_w6_dim716

end HermiteSVP.W6.TargetDim716
