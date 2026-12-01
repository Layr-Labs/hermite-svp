import HermiteSVP
import Artifact

/-! The verifier specializes only the two marked literals from validated claim.json.
The reference's `sorry` is a specification placeholder. Candidate proofs containing
`sorryAx` are rejected by Comparator. -/
namespace HermiteSVP.Challenge

-- The only Comparator definition hole. The equality theorem below binds it to
-- the program generated independently from the delivered programs.json.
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
