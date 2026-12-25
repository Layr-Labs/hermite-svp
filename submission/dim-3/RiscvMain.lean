import DeterministicCertificate
import RiscvArtifact
import Submission.EndToEnd

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 3

def cycleBound : Nat := 35206

def spaceBound : Nat := 8768

def gammaNumerator : Nat := 371285106

def gammaDenominator : Nat := 330777425

set_option maxRecDepth 1024 in
private theorem image_eq_dim3 : image = HermiteSVP.Dim3.image := rfl

private theorem cycleBound_eq : cycleBound = HermiteSVP.Dim3.cycleBoundVal := rfl
private theorem spaceBound_eq : spaceBound = HermiteSVP.Dim3.spaceBoundVal := rfl
private theorem gammaNum_eq : gammaNumerator = HermiteSVP.Dim3.gammaNum := rfl
private theorem gammaDen_eq : gammaDenominator = HermiteSVP.Dim3.gammaDen := rfl

private theorem cycles_valid : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES := by
  refine ⟨Nat.succ_pos _, ?_⟩
  exact Nat.le_trans (show cycleBound ≤ 2 ^ 16 by decide)
    (Nat.pow_le_pow_right (by decide) (by decide))

private theorem multiplier_valid : 0 < gammaNumerator ∧ 0 < gammaDenominator :=
  ⟨Nat.succ_pos _, Nat.succ_pos _⟩

/-- One 182-instruction RV64IM image (R = 0 scratch) certifying exact Hermite-SVP through `n = 3`
with `W = 35206`, `S = 8768`, and rational upper bound `gamma = 371285106 / 330777425 ≈ 2^(1/6)`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide, ?_, cycles_valid, multiplier_valid, ?_⟩
  · rw [image_eq_dim3, HermiteSVP.Dim3.image_code_length]; exact Nat.succ_pos _
  · intro p k hk hkp hpn
    unfold n at hpn
    rw [image_eq_dim3, cycleBound_eq, spaceBound_eq, gammaNum_eq, gammaDen_eq]
    constructor
    · exact HermiteSVP.Dim3.layout_valid_le3 hk hkp hpn
    · apply riscvDimensionSolvesWithin_of_deterministic
      intro basis input
      have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact HermiteSVP.Dim3.run_k1 (by omega) hpn basis input
      · exact HermiteSVP.Dim3.run_k2 (by omega) hpn basis input
      · have hp3 : p = 3 := by omega
        subst hp3
        exact HermiteSVP.Dim3.run_k3 basis input

theorem image_matches_artifact : image = RiscvArtifact.image :=
  rfl

end HermiteSVP.RiscvChallenge
