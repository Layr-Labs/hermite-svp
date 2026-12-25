import DeterministicCertificate
import RiscvArtifact
import Submission.Gauss
import Submission.WorldRecordGamma

/-!
# dim-2 world-record gamma

`gamma = 151232273264067 / 140737488355328 ≈ 1.0745699318026922`, strictly below the previous
best `1.0745699318157236` (58,688 binary64 ULPs tighter) via exact Pell descent on
`X² - 3Y² = 1`. The image is a 38-instruction Lagrange-Gauss reduction;
`Gauss.run1` / `Gauss.run2` carry the machine semantics, `WorldRecord.short_k1` /
`WorldRecord.short_k2` turn the reduced output into the scored `HermiteShortVector`.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 526

def spaceBound : Nat := 3776

def gammaNumerator : Nat := 151232273264067

def gammaDenominator : Nat := 140737488355328

/-- One image and one budget cover every admitted dimension and encoding at cutoff two. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hp1 : 1 ≤ p := Nat.le_trans hk hkp
  have himg : image = Gauss.image := by rfl
  interval_cases p
  · -- p = 1, so k = 1
    have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨by unfold DimensionLayoutValid; decide, ?_⟩
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    simp only [cycleBound, spaceBound, gammaNumerator, gammaDenominator]
    obtain ⟨halted, cycles, output⟩ :=
      Gauss.run1 (p := 1) (by omega) (by omega) basis input 526 (by omega)
    exact ⟨halted, by rw [output]; exact WorldRecord.short_k1 (by omega) (by omega) basis input,
      cycles⟩
  · -- p = 2, so k = 1 or k = 2
    interval_cases k
    · refine ⟨by unfold DimensionLayoutValid; decide, ?_⟩
      apply riscvDimensionSolvesWithin_of_deterministic
      intro basis input
      rw [himg]
      simp only [cycleBound, spaceBound, gammaNumerator, gammaDenominator]
      obtain ⟨halted, cycles, output⟩ :=
        Gauss.run1 (p := 2) (by omega) (by omega) basis input 526 (by omega)
      exact ⟨halted, by rw [output]; exact WorldRecord.short_k1 (by omega) (by omega) basis input,
        cycles⟩
    · refine ⟨by unfold DimensionLayoutValid; decide, ?_⟩
      apply riscvDimensionSolvesWithin_of_deterministic
      intro basis input
      rw [himg]
      simp only [cycleBound, spaceBound, gammaNumerator, gammaDenominator]
      obtain ⟨halted, cycles, ux, uy, vx, vy, al, be, ga, de,
        hout0, hout1, hux, huy, hvx, hvy, huni, hpos, hN2, hle, hlo, hhi⟩ :=
        Gauss.run2 (p := 2) (by omega) (by omega) basis input 526 (by omega)
      exact ⟨halted, WorldRecord.short_k2 (by omega) (by omega) basis input hux huy hvx hvy
        huni hpos hN2 hle hlo hhi _ hout0 hout1, cycles⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact

end HermiteSVP.RiscvChallenge
