import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim576

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg576 : W6Config := { maxDim := 576, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 41, tInner := 25 }

def gammaNum576 : Nat := 34093
def gammaDen576 : Nat := 100

def cycleBound576 : Nat := w6TotalCycles cfg576 576

def spaceBound576 : Nat :=
  fixedSpaceBits 576 576 (w6Image cfg576) gammaNum576 gammaDen576 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound576_le : cycleBound576 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound576 cfg576 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound576_pos : 0 < cycleBound576 := by
  unfold cycleBound576 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim576 : W6SpaceOk 576 cfg576 spaceBound576 gammaNum576 gammaDen576 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg576 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound576 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum576 gammaDen576
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim576_all_k :
    ∀ k, 2 ≤ k → k ≤ 576 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 41).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum576 : ℝ) / (gammaDen576 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen576; decide)
    (by unfold gammaNum576 gammaDen576; decide)

theorem cert_w6_dim576 :
    RiscvPrefixCertificate 576 (w6Image cfg576) cycleBound576 spaceBound576 gammaNum576 gammaDen576 :=
  w6_prefix_certificate cfg576
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound576_pos)
    (hW_max := cycleBound576_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen576; decide)
    (hnum_ge := by unfold gammaNum576 gammaDen576; decide)
    (hs := spaceOk_dim576)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim576_all_k)

#print axioms cert_w6_dim576

end HermiteSVP.W6.TargetDim576
