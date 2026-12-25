import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim400

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg400 : W6Config := { maxDim := 400, b0 := 52, b1 := 96, b2 := 125, beta := 155, tours := 21, tInner := 25 }

def gammaNum400 : Nat := 47366
def gammaDen400 : Nat := 1000

def cycleBound400 : Nat := w6TotalCycles cfg400 400

def spaceBound400 : Nat :=
  fixedSpaceBits 400 400 (w6Image cfg400) gammaNum400 gammaDen400 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound400_le : cycleBound400 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide)

private theorem cycleBound400_pos : 0 < cycleBound400 := by
  unfold cycleBound400 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim400 : W6SpaceOk 400 cfg400 spaceBound400 gammaNum400 gammaDen400 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg400 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound400 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum400 gammaDen400
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim400_all_k :
    ∀ k, 2 ≤ k → k ≤ 400 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 155 21).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum400 : ℝ) / (gammaDen400 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen400; decide)
    (by unfold gammaNum400 gammaDen400; decide)

theorem cert_w6_dim400 :
    RiscvPrefixCertificate 400 (w6Image cfg400) cycleBound400 spaceBound400 gammaNum400 gammaDen400 :=
  w6_prefix_certificate cfg400
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound400_pos)
    (hW_max := cycleBound400_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen400; decide)
    (hnum_ge := by unfold gammaNum400 gammaDen400; decide)
    (hs := spaceOk_dim400)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim400_all_k)

#print axioms cert_w6_dim400

end HermiteSVP.W6.TargetDim400
