import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim984

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-984` Global `#1` Target (`gamma = 68860632/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim984

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim984

def cfg984 : W6Config :=
  { maxDim := 984, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum984 : Nat := 68860632
def gammaDen984 : Nat := 10000

def cycleBound984 : Nat := w6TotalCycles cfg984 984

def spaceBound984 : Nat :=
  fixedSpaceBits 984 984 (w6Image cfg984) gammaNum984 gammaDen984 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound984_le : cycleBound984 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound984 MAX_CYCLES = true)

private theorem cycleBound984_pos : 0 < cycleBound984 := by
  unfold cycleBound984 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim984 : W6SpaceOk 984 cfg984 spaceBound984 gammaNum984 gammaDen984 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg984 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound984 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum984 gammaDen984
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim984 :
    RiscvPrefixCertificate 984 (w6Image cfg984) cycleBound984 spaceBound984 gammaNum984 gammaDen984 :=
  w6_prefix_certificate cfg984
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound984_pos)
    (hW_max := cycleBound984_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim984)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim984_all_k)

#print axioms cert_w6_dim984

end HermiteSVP.W6.TargetDim984
