import Submission.W6.W6Entry

/-!
# Wave-6 `dim-900` Record Target (`β = 144`, `T = 88`, `γ = 9215/1`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim900

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg900 : W6Config := { maxDim := 900, b0 := 44, b1 := 76, b2 := 109, beta := 144, tours := 88, tInner := 25 }

def gammaNum900 : Nat := 9215
def gammaDen900 : Nat := 1

def cycleBound900 : Nat := w6TotalCycles cfg900 900

def spaceBound900 : Nat :=
  fixedSpaceBits 900 900 (w6Image cfg900) gammaNum900 gammaDen900 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound900_le : cycleBound900 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg900 900) MAX_CYCLES = true)

private theorem cycleBound900_pos : 0 < cycleBound900 := by
  unfold cycleBound900 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim900 : W6SpaceOk 900 cfg900 spaceBound900 gammaNum900 gammaDen900 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg900 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound900 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim900_all_k :
    ∀ k, 2 ≤ k → k ≤ 900 →
      Real.exp (((gsIterUQ24 k 144 88).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((9215 : ℝ) / (1 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim900 :
    RiscvPrefixCertificate 900 (w6Image cfg900) cycleBound900 spaceBound900 gammaNum900 gammaDen900 :=
  w6_prefix_certificate cfg900
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound900_pos)
    (hW_max := cycleBound900_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim900)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim900_all_k)

#print axioms cert_w6_dim900

end HermiteSVP.W6.TargetDim900
