import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim703

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 104`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-703` Global `#1` Target (`gamma = 5588411/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim703

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim703

def cfg703 : W6Config :=
  { maxDim := 703, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 104, tInner := 25 }

def gammaNum703 : Nat := 5588411
def gammaDen703 : Nat := 10000

def cycleBound703 : Nat := w6TotalCycles cfg703 703

def spaceBound703 : Nat :=
  fixedSpaceBits 703 703 (w6Image cfg703) gammaNum703 gammaDen703 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound703_le : cycleBound703 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound703 MAX_CYCLES = true)

private theorem cycleBound703_pos : 0 < cycleBound703 := by
  unfold cycleBound703 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim703 : W6SpaceOk 703 cfg703 spaceBound703 gammaNum703 gammaDen703 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg703 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound703 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum703 gammaDen703
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim703 :
    RiscvPrefixCertificate 703 (w6Image cfg703) cycleBound703 spaceBound703 gammaNum703 gammaDen703 :=
  w6_prefix_certificate cfg703
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound703_pos)
    (hW_max := cycleBound703_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim703)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim703_all_k)

#print axioms cert_w6_dim703

end HermiteSVP.W6.TargetDim703
