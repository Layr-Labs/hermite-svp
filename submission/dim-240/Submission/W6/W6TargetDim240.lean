import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim240

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg240 : W6Config := { maxDim := 240, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 7, tInner := 25 }

def gammaNum240 : Nat := 5809
def gammaDen240 : Nat := 500

def cycleBound240 : Nat := w6TotalCycles cfg240 240

def spaceBound240 : Nat :=
  fixedSpaceBits 240 240 (w6Image cfg240) gammaNum240 gammaDen240 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound240_le : cycleBound240 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound240 cfg240 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound240_pos : 0 < cycleBound240 := by
  unfold cycleBound240 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim240 : W6SpaceOk 240 cfg240 spaceBound240 gammaNum240 gammaDen240 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg240 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound240 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum240 gammaDen240
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim240_all_k :
    ∀ k, 2 ≤ k → k ≤ 240 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 7).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum240 : ℝ) / (gammaDen240 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen240; decide)
    (by unfold gammaNum240 gammaDen240; decide)

theorem cert_w6_dim240 :
    RiscvPrefixCertificate 240 (w6Image cfg240) cycleBound240 spaceBound240 gammaNum240 gammaDen240 :=
  w6_prefix_certificate cfg240
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound240_pos)
    (hW_max := cycleBound240_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen240; decide)
    (hnum_ge := by unfold gammaNum240 gammaDen240; decide)
    (hs := spaceOk_dim240)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim240_all_k)

#print axioms cert_w6_dim240

end HermiteSVP.W6.TargetDim240
