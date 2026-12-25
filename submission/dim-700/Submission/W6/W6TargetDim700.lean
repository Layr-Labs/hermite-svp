import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim700

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg700 : W6Config := { maxDim := 700, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 62, tInner := 25 }

def gammaNum700 : Nat := 5428
def gammaDen700 : Nat := 5

def cycleBound700 : Nat := w6TotalCycles cfg700 700

def spaceBound700 : Nat :=
  fixedSpaceBits 700 700 (w6Image cfg700) gammaNum700 gammaDen700 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound700_le : cycleBound700 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound700 cfg700 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound700_pos : 0 < cycleBound700 := by
  unfold cycleBound700 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim700 : W6SpaceOk 700 cfg700 spaceBound700 gammaNum700 gammaDen700 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg700 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound700 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum700 gammaDen700
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim700_all_k :
    ∀ k, 2 ≤ k → k ≤ 700 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 62).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum700 : ℝ) / (gammaDen700 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen700; decide)
    (by unfold gammaNum700 gammaDen700; decide)

theorem cert_w6_dim700 :
    RiscvPrefixCertificate 700 (w6Image cfg700) cycleBound700 spaceBound700 gammaNum700 gammaDen700 :=
  w6_prefix_certificate cfg700
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound700_pos)
    (hW_max := cycleBound700_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen700; decide)
    (hnum_ge := by unfold gammaNum700 gammaDen700; decide)
    (hs := spaceOk_dim700)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim700_all_k)

#print axioms cert_w6_dim700

end HermiteSVP.W6.TargetDim700
