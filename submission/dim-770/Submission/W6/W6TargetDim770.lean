import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim770

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 93`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-770` Global `#1` Target (`gamma = 10155612/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim770

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim770

def cfg770 : W6Config :=
  { maxDim := 770, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 93, tInner := 25 }

def gammaNum770 : Nat := 10155612
def gammaDen770 : Nat := 10000

def cycleBound770 : Nat := w6TotalCycles cfg770 770

def spaceBound770 : Nat :=
  fixedSpaceBits 770 770 (w6Image cfg770) gammaNum770 gammaDen770 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound770_le : cycleBound770 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound770 MAX_CYCLES = true)

private theorem cycleBound770_pos : 0 < cycleBound770 := by
  unfold cycleBound770 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim770 : W6SpaceOk 770 cfg770 spaceBound770 gammaNum770 gammaDen770 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg770 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound770 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum770 gammaDen770
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim770 :
    RiscvPrefixCertificate 770 (w6Image cfg770) cycleBound770 spaceBound770 gammaNum770 gammaDen770 :=
  w6_prefix_certificate cfg770
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound770_pos)
    (hW_max := cycleBound770_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim770)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim770_all_k)

#print axioms cert_w6_dim770

end HermiteSVP.W6.TargetDim770
