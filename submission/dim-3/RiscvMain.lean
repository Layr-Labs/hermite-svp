import DeterministicCertificate
import RiscvArtifact
import Submission.Solve

/-!
# Hermite-SVP cutoff three — identity-padded branchless centred-mod determinant balance

Seventy-four straight-line RV64IM instructions, ninety-eight modeled cycles,
`5312` bits of charged space and `γ = 3548/1`.

The image reads the dimension `k` from `x12`, materialises the padding selectors
`[k < 2]`, `[k < 3]` and the mask `[k ≥ 3]` with `addi` + `slt`, builds the row
stride `8k` with an `add` doubling chain, and loads a **virtual `3 × 3` matrix**
whose tail reaches past the `k × k` basis buffer into the reserved,
zero-initialised output/scratch region. The selectors patch the diagonal and
clear the slot of row zero that aliases `B₁₀` at `k = 2`, so the padded matrix
is exactly `diag(B, I)` and its determinant is `det B`.

It then forms `d = det M'` by cofactor expansion along row zero, materialises
`a = |d|` branchlessly (`slt`/`add`/`mul`/`sub`), reduces the first column of
`M'` coordinatewise modulo `d` with three `REM`s, centres each remainder into
`(−a/2, a/2]` with two `slt`s and a `mul`, and rescues the degenerate all-zero
representative with a fused `or`/`or`/`sltiu` is-zero test that adds `a` to the
first coordinate.

Two bounds straddle every `a ≥ 1` at `γ = 3548`: the centring window
`|2 wᵢ| ≤ a` and the entry bound `|wᵢ| ≤ 131071` (`Int.tmod` never grows its
dividend). `Short.lean` makes the straddle exact at each `k ≤ 3`.
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 3

def cycleBound : Nat := 98

def spaceBound : Nat := 5312

def gammaNumerator : Nat := 3548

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
