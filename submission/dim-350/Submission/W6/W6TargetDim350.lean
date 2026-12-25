import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim350

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg350 : W6Config := { maxDim := 350, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 15, tInner := 25 }

def gammaNum350 : Nat := 33743
def gammaDen350 : Nat := 1000

def cycleBound350 : Nat := w6TotalCycles cfg350 350

def spaceBound350 : Nat :=
  fixedSpaceBits 350 350 (w6Image cfg350) gammaNum350 gammaDen350 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound350_le : cycleBound350 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound350 cfg350 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound350_pos : 0 < cycleBound350 := by
  unfold cycleBound350 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim350 : W6SpaceOk 350 cfg350 spaceBound350 gammaNum350 gammaDen350 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg350 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound350 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum350 gammaDen350
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim350_all_k :
    ∀ k, 2 ≤ k → k ≤ 350 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 15).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum350 : ℝ) / (gammaDen350 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen350; decide)
    (by unfold gammaNum350 gammaDen350; decide)

theorem cert_w6_dim350 :
    RiscvPrefixCertificate 350 (w6Image cfg350) cycleBound350 spaceBound350 gammaNum350 gammaDen350 :=
  w6_prefix_certificate cfg350
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound350_pos)
    (hW_max := cycleBound350_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen350; decide)
    (hnum_ge := by unfold gammaNum350 gammaDen350; decide)
    (hs := spaceOk_dim350)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim350_all_k)

#print axioms cert_w6_dim350

end HermiteSVP.W6.TargetDim350
