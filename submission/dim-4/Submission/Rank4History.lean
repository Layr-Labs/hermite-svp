import Submission.Rank4ReductionAbstract
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
/-- Finite prefix of the ordinary reduction loop; each label is the rank
    of the just executed closest-vector call followed by normal insertion. -/
inductive ReductionHistory (k : Nat) : Columns4 → Nat → Columns4 → Nat → List Nat → Prop where
  | nil (v : Columns4) (r : Nat) : ReductionHistory k v r v r []
  | cons {v v' w z : Columns4} {r q l : Nat} {rs : List Nat} :
      ReductionStep k v v' w r q → ReductionHistory k w q z l rs → ReductionHistory k v r z l (r::rs)
end HermiteSVP.Rank4Research
