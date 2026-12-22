import DeterministicCertificate
import RiscvArtifact
import Submission.Solve

/-!
# Hermite-SVP cutoff two — branchless centred-mod determinant balance

Forty-three straight-line RV64IM instructions, fifty-seven modeled cycles,
`3936` bits of charged space and `γ = 363/1`.

The image forms `d = det B`, materialises `a = |d|` branchlessly, reduces the
first basis column coordinatewise modulo `d` with two `REM`s, centres each
remainder into `(−a/2, a/2]` with two `SLT`s and a `MUL`, rescues the degenerate
all-zero remainder with a fused `OR`/`SLTIU` is-zero test, and falls back to the
untouched basis column once `|d|` exceeds `T = 2¹⁸`.

Inside the window the centred remainder `w` satisfies `4‖w‖² ≤ 2a²`, hence
`‖w‖² ≤ a²/2 ≤ 131072·a` because `a ≤ 262144`; outside it the basis column has
squared norm at most `2·131071² ≤ 131072·262145 ≤ 131072·a`. Both branches meet
the single integer invariant `‖v‖² ≤ 131072·|d|`, and `363² = 131769 ≥ 131072`,
so `γ = 363` is sound at every `k ≤ 2`.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 57

def spaceBound : Nat := 3936

def gammaNumerator : Nat := 363

def gammaDenominator : Nat := 1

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
