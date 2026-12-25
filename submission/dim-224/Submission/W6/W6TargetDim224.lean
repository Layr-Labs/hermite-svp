import Submission.W6.W6Entry

/-!
# Wave-6 `dim-224` Record Target (`β = 146`, `T = 6`, `γ = 10383/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim224

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg224 : W6Config := { maxDim := 224, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 6, tInner := 25 }

def gammaNum224 : Nat := 10383
def gammaDen224 : Nat := 1000

def cycleBound224 : Nat := w6TotalCycles cfg224 224

def spaceBound224 : Nat :=
  fixedSpaceBits 224 224 (w6Image cfg224) gammaNum224 gammaDen224 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound224_le : cycleBound224 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg224 224) MAX_CYCLES = true)

private theorem cycleBound224_pos : 0 < cycleBound224 := by
  unfold cycleBound224 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim224 : W6SpaceOk 224 cfg224 spaceBound224 gammaNum224 gammaDen224 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg224 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound224 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim224_all_k :
    ∀ k, 2 ≤ k → k ≤ 224 →
      Real.exp (((gsIterUQ24 k 146 6).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((10383 : ℝ) / (1000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim224 :
    RiscvPrefixCertificate 224 (w6Image cfg224) cycleBound224 spaceBound224 gammaNum224 gammaDen224 :=
  w6_prefix_certificate cfg224
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound224_pos)
    (hW_max := cycleBound224_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim224)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim224_all_k)

#print axioms cert_w6_dim224

end HermiteSVP.W6.TargetDim224
