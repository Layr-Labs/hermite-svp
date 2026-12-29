import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim751

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 95`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-751` Global `#1` Target (`gamma = 8572353/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim751

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim751

def cfg751 : W6Config :=
  { maxDim := 751, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 95, tInner := 25 }

def gammaNum751 : Nat := 8572353
def gammaDen751 : Nat := 10000

def cycleBound751 : Nat := w6TotalCycles cfg751 751

def spaceBound751 : Nat :=
  fixedSpaceBits 751 751 (w6Image cfg751) gammaNum751 gammaDen751 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound751_le : cycleBound751 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound751 MAX_CYCLES = true)

private theorem cycleBound751_pos : 0 < cycleBound751 := by
  unfold cycleBound751 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim751 : W6SpaceOk 751 cfg751 spaceBound751 gammaNum751 gammaDen751 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg751 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound751 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum751 gammaDen751
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim751 :
    RiscvPrefixCertificate 751 (w6Image cfg751) cycleBound751 spaceBound751 gammaNum751 gammaDen751 :=
  w6_prefix_certificate cfg751
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound751_pos)
    (hW_max := cycleBound751_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim751)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim751_all_k)

#print axioms cert_w6_dim751

end HermiteSVP.W6.TargetDim751
