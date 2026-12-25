import Submission.W6.W6Entry

/-!
# Wave-6 `dim-800` Record Target (`β = 144`, `T = 78`, `γ = 3354/1`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim800

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg800 : W6Config := { maxDim := 800, b0 := 44, b1 := 76, b2 := 109, beta := 144, tours := 78, tInner := 25 }

def gammaNum800 : Nat := 3354
def gammaDen800 : Nat := 1

def cycleBound800 : Nat := w6TotalCycles cfg800 800

def spaceBound800 : Nat :=
  fixedSpaceBits 800 800 (w6Image cfg800) gammaNum800 gammaDen800 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound800_le : cycleBound800 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg800 800) MAX_CYCLES = true)

private theorem cycleBound800_pos : 0 < cycleBound800 := by
  unfold cycleBound800 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim800 : W6SpaceOk 800 cfg800 spaceBound800 gammaNum800 gammaDen800 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg800 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound800 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim800_all_k :
    ∀ k, 2 ≤ k → k ≤ 800 →
      Real.exp (((gsIterUQ24 k 144 78).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((3354 : ℝ) / (1 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim800 :
    RiscvPrefixCertificate 800 (w6Image cfg800) cycleBound800 spaceBound800 gammaNum800 gammaDen800 :=
  w6_prefix_certificate cfg800
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound800_pos)
    (hW_max := cycleBound800_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim800)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim800_all_k)

#print axioms cert_w6_dim800

end HermiteSVP.W6.TargetDim800
