import HermiteSVP
import Artifact

/-! Starter submission only. Replace programs.json with one fixed finite machine,
set claim.json and the matching literals below, then prove the certificate.
This placeholder does not establish exponent 2 or earn a score. -/
namespace HermiteSVP.Challenge

def program : Program := Artifact.program

def exponentNumerator : Nat := 2 -- yukon:exponent-numerator
def exponentDenominator : Nat := 1 -- yukon:exponent-denominator

def exponent : Real :=
  (exponentNumerator : Real) / (exponentDenominator : Real)

theorem certificate : Certificate program exponent := by
  sorry

theorem program_matches_artifact : program = Artifact.program := by
  rfl

end HermiteSVP.Challenge
