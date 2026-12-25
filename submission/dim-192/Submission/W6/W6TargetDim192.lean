import Submission.W6.W6Entry

/-!
# Wave-6 `dim-192` Record Target (`β = 146`, `T = 5`, `γ = 3877/500`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim192

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg192 : W6Config := { maxDim := 192, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 5, tInner := 25 }

def gammaNum192 : Nat := 3877
def gammaDen192 : Nat := 500

def cycleBound192 : Nat := w6TotalCycles cfg192 192

def spaceBound192 : Nat :=
  fixedSpaceBits 192 192 (w6Image cfg192) gammaNum192 gammaDen192 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound192_le : cycleBound192 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg192 192) MAX_CYCLES = true)

private theorem cycleBound192_pos : 0 < cycleBound192 := by
  unfold cycleBound192 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim192 : W6SpaceOk 192 cfg192 spaceBound192 gammaNum192 gammaDen192 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg192 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound192 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim192_all_k :
    ∀ k, 2 ≤ k → k ≤ 192 →
      Real.exp (((gsIterUQ24 k 146 5).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((3877 : ℝ) / (500 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim192 :
    RiscvPrefixCertificate 192 (w6Image cfg192) cycleBound192 spaceBound192 gammaNum192 gammaDen192 :=
  w6_prefix_certificate cfg192
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound192_pos)
    (hW_max := cycleBound192_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim192)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim192_all_k)

#print axioms cert_w6_dim192

end HermiteSVP.W6.TargetDim192
