import DeterministicCertificate
import RiscvArtifact
import Submission.Solve

/-!
# Hermite-SVP cutoff two — branchless determinant balance

Twenty-six straight-line RV64IM instructions, thirty-two modeled cycles,
`3392` bits of charged space and `γ = 4305369/10000 = 430.5369`.

The image forms `d = det B`, decides the window `−185363 < d < 185363` with two
`SLT`s, gates that flag with `k − 1` so the one-dimensional layout always keeps
the basis column, and blends the two candidate outputs arithmetically. Inside
the window it returns the lattice vector `(d, 0)`, whose squared norm is
`d² ≤ 185362·|d|`; outside it returns the first basis column, whose squared
norm is at most `2·131071² ≤ 185362·185363 ≤ 185362·|d|`. Both branches meet
the single integer invariant `‖v‖² ≤ 185362·|d|`, and `430.5369² ≥ 185362`.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 32

def spaceBound : Nat := 3392

def gammaNumerator : Nat := 4305369

def gammaDenominator : Nat := 10000

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Machine.image from rfl]
    exact Solve.run hk hkp hpn basis input (by unfold cycleBound; omega)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge

#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
