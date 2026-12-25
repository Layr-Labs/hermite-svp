import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim352

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg352 : W6Config := { maxDim := 352, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 17, tInner := 25 }

def gammaNum352 : Nat := 6879
def gammaDen352 : Nat := 200

def cycleBound352 : Nat := w6TotalCycles cfg352 352

def spaceBound352 : Nat :=
  fixedSpaceBits 352 352 (w6Image cfg352) gammaNum352 gammaDen352 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound352_le : cycleBound352 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound352 cfg352 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound352_pos : 0 < cycleBound352 := by
  unfold cycleBound352 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim352 : W6SpaceOk 352 cfg352 spaceBound352 gammaNum352 gammaDen352 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg352 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound352 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum352 gammaDen352
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim352_all_k :
    ∀ k, 2 ≤ k → k ≤ 352 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 17).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum352 : ℝ) / (gammaDen352 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen352; decide)
    (by unfold gammaNum352 gammaDen352; decide)

theorem cert_w6_dim352 :
    RiscvPrefixCertificate 352 (w6Image cfg352) cycleBound352 spaceBound352 gammaNum352 gammaDen352 :=
  w6_prefix_certificate cfg352
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound352_pos)
    (hW_max := cycleBound352_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen352; decide)
    (hnum_ge := by unfold gammaNum352 gammaDen352; decide)
    (hs := spaceOk_dim352)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim352_all_k)

#print axioms cert_w6_dim352

end HermiteSVP.W6.TargetDim352
