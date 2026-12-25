import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim750

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg750 : W6Config := { maxDim := 750, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 72, tInner := 25 }

def gammaNum750 : Nat := 1783
def gammaDen750 : Nat := 1

def cycleBound750 : Nat := w6TotalCycles cfg750 750

def spaceBound750 : Nat :=
  fixedSpaceBits 750 750 (w6Image cfg750) gammaNum750 gammaDen750 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound750_le : cycleBound750 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound750 cfg750 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound750_pos : 0 < cycleBound750 := by
  unfold cycleBound750 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim750 : W6SpaceOk 750 cfg750 spaceBound750 gammaNum750 gammaDen750 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg750 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound750 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum750 gammaDen750
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim750_all_k :
    ∀ k, 2 ≤ k → k ≤ 750 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 72).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum750 : ℝ) / (gammaDen750 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen750; decide)
    (by unfold gammaNum750 gammaDen750; decide)

theorem cert_w6_dim750 :
    RiscvPrefixCertificate 750 (w6Image cfg750) cycleBound750 spaceBound750 gammaNum750 gammaDen750 :=
  w6_prefix_certificate cfg750
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound750_pos)
    (hW_max := cycleBound750_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen750; decide)
    (hnum_ge := by unfold gammaNum750 gammaDen750; decide)
    (hs := spaceOk_dim750)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim750_all_k)

#print axioms cert_w6_dim750

end HermiteSVP.W6.TargetDim750
