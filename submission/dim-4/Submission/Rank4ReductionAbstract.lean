import Submission.Rank4Visit
import Submission.Rank4InsertLoop
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Abstract continued visit with insertion. The intermediate column list is
    explicitly retained, so potential arguments can use the exact CVP optimum. -/
structure ReductionStep (k : Nat) (v v' w : Columns4) (r q : Nat) : Prop where
  kmax : k≤4
  rank_pos : 0<r
  rank_lt : r<k
  reduced : prefixReduced v r
  sorted : SortedColumns k v
  positive : ∀ i<k, 0<norm4 (v i)
  postpositive : ∀ i<k, 0<norm4 (v' i)
  cvp : ∃ i j l : Int, v'=setColumn v r (rankResidual v r i j l) ∧
    (∀ a b c : Int, norm4 (rankResidual v r i j l)≤norm4 (rankResidual v r a b c)) ∧
    norm4 (rankResidual v r i j l)≤norm4 (v r)
  normal : insertTestPC v' r=pcAt 105
  insertion : normalInsertion v' r=(q-1,w)
  next_pos : 0<q
  next_le : q≤k
  nonunit : norm4 (v 0)≠1

end HermiteSVP.Rank4Research
