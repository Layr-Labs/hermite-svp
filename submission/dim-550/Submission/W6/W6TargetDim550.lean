import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim550

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg550 : W6Config := { maxDim := 550, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 30, tInner := 25 }

def gammaNum550 : Nat := 24003
def gammaDen550 : Nat := 100

def cycleBound550 : Nat := w6TotalCycles cfg550 550

def spaceBound550 : Nat :=
  fixedSpaceBits 550 550 (w6Image cfg550) gammaNum550 gammaDen550 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound550_le : cycleBound550 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound550 cfg550 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound550_pos : 0 < cycleBound550 := by
  unfold cycleBound550 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim550 : W6SpaceOk 550 cfg550 spaceBound550 gammaNum550 gammaDen550 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg550 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound550 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum550 gammaDen550
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim550_all_k :
    ∀ k, 2 ≤ k → k ≤ 550 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 30).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum550 : ℝ) / (gammaDen550 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen550; decide)
    (by unfold gammaNum550 gammaDen550; decide)

theorem cert_w6_dim550 :
    RiscvPrefixCertificate 550 (w6Image cfg550) cycleBound550 spaceBound550 gammaNum550 gammaDen550 :=
  w6_prefix_certificate cfg550
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound550_pos)
    (hW_max := cycleBound550_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen550; decide)
    (hnum_ge := by unfold gammaNum550 gammaDen550; decide)
    (hs := spaceOk_dim550)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim550_all_k)

#print axioms cert_w6_dim550

end HermiteSVP.W6.TargetDim550
