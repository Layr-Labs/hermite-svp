import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim480

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg480 : W6Config := { maxDim := 480, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 30, tInner := 25 }

def gammaNum480 : Nat := 602
def gammaDen480 : Nat := 5

def cycleBound480 : Nat := w6TotalCycles cfg480 480

def spaceBound480 : Nat :=
  fixedSpaceBits 480 480 (w6Image cfg480) gammaNum480 gammaDen480 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound480_le : cycleBound480 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound480 cfg480 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound480_pos : 0 < cycleBound480 := by
  unfold cycleBound480 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim480 : W6SpaceOk 480 cfg480 spaceBound480 gammaNum480 gammaDen480 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg480 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound480 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum480 gammaDen480
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim480_all_k :
    ∀ k, 2 ≤ k → k ≤ 480 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 30).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum480 : ℝ) / (gammaDen480 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen480; decide)
    (by unfold gammaNum480 gammaDen480; decide)

theorem cert_w6_dim480 :
    RiscvPrefixCertificate 480 (w6Image cfg480) cycleBound480 spaceBound480 gammaNum480 gammaDen480 :=
  w6_prefix_certificate cfg480
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound480_pos)
    (hW_max := cycleBound480_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen480; decide)
    (hnum_ge := by unfold gammaNum480 gammaDen480; decide)
    (hs := spaceOk_dim480)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim480_all_k)

#print axioms cert_w6_dim480

end HermiteSVP.W6.TargetDim480
