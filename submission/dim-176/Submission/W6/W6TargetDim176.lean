import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim176

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg176 : W6Config := { maxDim := 176, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 4, tInner := 25 }

def gammaNum176 : Nat := 6441
def gammaDen176 : Nat := 1000

def cycleBound176 : Nat := w6TotalCycles cfg176 176

def spaceBound176 : Nat :=
  fixedSpaceBits 176 176 (w6Image cfg176) gammaNum176 gammaDen176 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound176_le : cycleBound176 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound176 cfg176 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound176_pos : 0 < cycleBound176 := by
  unfold cycleBound176 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim176 : W6SpaceOk 176 cfg176 spaceBound176 gammaNum176 gammaDen176 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg176 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound176 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum176 gammaDen176
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim176_all_k :
    ∀ k, 2 ≤ k → k ≤ 176 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 4).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum176 : ℝ) / (gammaDen176 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen176; decide)
    (by unfold gammaNum176 gammaDen176; decide)

theorem cert_w6_dim176 :
    RiscvPrefixCertificate 176 (w6Image cfg176) cycleBound176 spaceBound176 gammaNum176 gammaDen176 :=
  w6_prefix_certificate cfg176
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound176_pos)
    (hW_max := cycleBound176_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen176; decide)
    (hnum_ge := by unfold gammaNum176 gammaDen176; decide)
    (hs := spaceOk_dim176)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim176_all_k)

#print axioms cert_w6_dim176

end HermiteSVP.W6.TargetDim176
