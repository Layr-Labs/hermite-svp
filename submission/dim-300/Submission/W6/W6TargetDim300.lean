import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim300

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg300 : W6Config := { maxDim := 300, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 12, tInner := 25 }

def gammaNum300 : Nat := 519
def gammaDen300 : Nat := 25

def cycleBound300 : Nat := w6TotalCycles cfg300 300

def spaceBound300 : Nat :=
  fixedSpaceBits 300 300 (w6Image cfg300) gammaNum300 gammaDen300 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound300_le : cycleBound300 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound300 cfg300 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound300_pos : 0 < cycleBound300 := by
  unfold cycleBound300 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim300 : W6SpaceOk 300 cfg300 spaceBound300 gammaNum300 gammaDen300 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg300 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound300 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum300 gammaDen300
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim300_all_k :
    ∀ k, 2 ≤ k → k ≤ 300 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 12).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum300 : ℝ) / (gammaDen300 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen300; decide)
    (by unfold gammaNum300 gammaDen300; decide)

theorem cert_w6_dim300 :
    RiscvPrefixCertificate 300 (w6Image cfg300) cycleBound300 spaceBound300 gammaNum300 gammaDen300 :=
  w6_prefix_certificate cfg300
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound300_pos)
    (hW_max := cycleBound300_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen300; decide)
    (hnum_ge := by unfold gammaNum300 gammaDen300; decide)
    (hs := spaceOk_dim300)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim300_all_k)

#print axioms cert_w6_dim300

end HermiteSVP.W6.TargetDim300
