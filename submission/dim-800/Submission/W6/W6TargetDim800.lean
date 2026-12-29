import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim800

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 88`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-800` Global `#1` Target (`gamma = 13271924/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim800

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim800

def cfg800 : W6Config :=
  { maxDim := 800, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 88, tInner := 25 }

def gammaNum800 : Nat := 13271924
def gammaDen800 : Nat := 10000

def cycleBound800 : Nat := w6TotalCycles cfg800 800

def spaceBound800 : Nat :=
  fixedSpaceBits 800 800 (w6Image cfg800) gammaNum800 gammaDen800 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound800_le : cycleBound800 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound800 MAX_CYCLES = true)

private theorem cycleBound800_pos : 0 < cycleBound800 := by
  unfold cycleBound800 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim800 : W6SpaceOk 800 cfg800 spaceBound800 gammaNum800 gammaDen800 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg800 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound800 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum800 gammaDen800
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim800 :
    RiscvPrefixCertificate 800 (w6Image cfg800) cycleBound800 spaceBound800 gammaNum800 gammaDen800 :=
  w6_prefix_certificate cfg800
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound800_pos)
    (hW_max := cycleBound800_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim800)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim800_all_k)

#print axioms cert_w6_dim800

end HermiteSVP.W6.TargetDim800
