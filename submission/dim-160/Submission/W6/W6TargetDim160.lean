import Submission.W6.W6Entry

/-!
# Wave-6 `dim-160` Record Target (`β = 146`, `T = 3`, `γ = 5407/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim160

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg160 : W6Config := { maxDim := 160, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 3, tInner := 25 }

def gammaNum160 : Nat := 5407
def gammaDen160 : Nat := 1000

def cycleBound160 : Nat := w6TotalCycles cfg160 160

def spaceBound160 : Nat :=
  fixedSpaceBits 160 160 (w6Image cfg160) gammaNum160 gammaDen160 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound160_le : cycleBound160 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg160 160) MAX_CYCLES = true)

private theorem cycleBound160_pos : 0 < cycleBound160 := by
  unfold cycleBound160 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim160 : W6SpaceOk 160 cfg160 spaceBound160 gammaNum160 gammaDen160 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg160 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound160 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim160_all_k :
    ∀ k, 2 ≤ k → k ≤ 160 →
      Real.exp (((gsIterUQ24 k 146 3).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((5407 : ℝ) / (1000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim160 :
    RiscvPrefixCertificate 160 (w6Image cfg160) cycleBound160 spaceBound160 gammaNum160 gammaDen160 :=
  w6_prefix_certificate cfg160
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound160_pos)
    (hW_max := cycleBound160_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim160)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim160_all_k)

#print axioms cert_w6_dim160

end HermiteSVP.W6.TargetDim160
