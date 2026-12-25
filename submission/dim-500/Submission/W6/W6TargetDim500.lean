import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim500

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg500 : W6Config := { maxDim := 500, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 35, tInner := 25 }

def gammaNum500 : Nat := 14651
def gammaDen500 : Nat := 100

def cycleBound500 : Nat := w6TotalCycles cfg500 500

def spaceBound500 : Nat :=
  fixedSpaceBits 500 500 (w6Image cfg500) gammaNum500 gammaDen500 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound500_le : cycleBound500 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound500 cfg500 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound500_pos : 0 < cycleBound500 := by
  unfold cycleBound500 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim500 : W6SpaceOk 500 cfg500 spaceBound500 gammaNum500 gammaDen500 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg500 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound500 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum500 gammaDen500
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim500_all_k :
    ∀ k, 2 ≤ k → k ≤ 500 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 35).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum500 : ℝ) / (gammaDen500 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen500; decide)
    (by unfold gammaNum500 gammaDen500; decide)

theorem cert_w6_dim500 :
    RiscvPrefixCertificate 500 (w6Image cfg500) cycleBound500 spaceBound500 gammaNum500 gammaDen500 :=
  w6_prefix_certificate cfg500
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound500_pos)
    (hW_max := cycleBound500_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen500; decide)
    (hnum_ge := by unfold gammaNum500 gammaDen500; decide)
    (hs := spaceOk_dim500)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim500_all_k)

#print axioms cert_w6_dim500

end HermiteSVP.W6.TargetDim500
