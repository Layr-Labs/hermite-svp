import Submission.W6.W6Entry

/-!
# Wave-6 `dim-144` Record Target (`β = 144`, `T = 2`, `γ = 4257/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim144

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg144 : W6Config := { maxDim := 144, b0 := 44, b1 := 76, b2 := 109, beta := 144, tours := 2, tInner := 25 }

def gammaNum144 : Nat := 4257
def gammaDen144 : Nat := 1000

def cycleBound144 : Nat := w6TotalCycles cfg144 144

def spaceBound144 : Nat :=
  fixedSpaceBits 144 144 (w6Image cfg144) gammaNum144 gammaDen144 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound144_le : cycleBound144 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg144 144) MAX_CYCLES = true)

private theorem cycleBound144_pos : 0 < cycleBound144 := by
  unfold cycleBound144 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim144 : W6SpaceOk 144 cfg144 spaceBound144 gammaNum144 gammaDen144 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg144 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound144 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim144_all_k :
    ∀ k, 2 ≤ k → k ≤ 144 →
      Real.exp (((gsIterUQ24 k 144 2).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((4257 : ℝ) / (1000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim144 :
    RiscvPrefixCertificate 144 (w6Image cfg144) cycleBound144 spaceBound144 gammaNum144 gammaDen144 :=
  w6_prefix_certificate cfg144
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound144_pos)
    (hW_max := cycleBound144_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim144)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim144_all_k)

#print axioms cert_w6_dim144

end HermiteSVP.W6.TargetDim144
