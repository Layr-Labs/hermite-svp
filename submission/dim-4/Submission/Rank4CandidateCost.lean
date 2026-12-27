import Submission.Rank4CvpGram
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def ThirdContext.cost (p : ThirdContext) (i j k : Int) : Int :=
  cvpCost3 p.n.toInt p.a.toInt p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt i j k

theorem paramQ_fit {p : LeafContext} {j : Word} (h : LeafBounds p j) : Fits64 (paramQ p j) := by
  have hupper := h.1.2
  have hn : |paramNum p j| ≤ (2:Int)^60 := abs_le.mpr ⟨h.1.1,by omega⟩
  have hd : 1≤p.a.toInt := by have := h.2.1.1; omega
  have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*(2:Int)^60+1)
  have hq : |paramQ p j|≤(2:Int)^60 := by
    apply roundTZ_abs_le h.2.1.1 (by positivity)
    nlinarith only [hn,hm]
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  unfold Fits64
  omega

/-- The selected first coefficient is exactly the scalar nearest integer;
    its machine word is signed-representable under the round64 premises. -/
theorem paramCandidate_q1 {p : ThirdContext} {k j : Word} (bounds : Q3Bounds p k)
    (leaf : LeafBounds (p.leaf k) j) :
    (paramCandidate (p.leaf k) j).q1.toInt = roundTZ (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt) p.a.toInt := by
  unfold paramCandidate
  rw [toInt_W64 (paramQ_fit leaf)]
  unfold paramQ paramNum ThirdContext.leaf
  dsimp only
  rw [toInt_W64 bounds.xFit]
  rfl

/-- The candidate cost is the exact integer Gram norm of its actual signed
    coefficient triple, not merely an unsigned or modular comparison. -/
theorem paramCandidate_cost {p : ThirdContext} {k j : Word} (bounds : Q3Bounds p k)
    (leaf : LeafBounds (p.leaf k) j) :
    let v := paramCandidate (p.leaf k) j
    v.cost.toInt = p.cost v.q1.toInt v.q2.toInt v.q3.toInt := by
  dsimp only
  change (W64 (paramCost (p.leaf k) j)).toInt = p.cost (W64 (paramQ (p.leaf k) j)).toInt j.toInt k.toInt
  rw [toInt_W64 leaf.2.2,toInt_W64 (paramQ_fit leaf)]
  unfold paramCost
  generalize he : paramQ (p.leaf k) j = r
  change (p.leaf k).n.toInt - ((2*(p.leaf k).y.toInt-j.toInt*(p.leaf k).c.toInt)*j.toInt +
      (2*((p.leaf k).x.toInt-j.toInt*(p.leaf k).g.toInt)-r*(p.leaf k).a.toInt)*r) = p.cost r j.toInt k.toInt
  unfold ThirdContext.leaf
  dsimp only
  rw [toInt_W64 bounds.xFit,toInt_W64 bounds.yFit,toInt_W64 bounds.nFit]
  unfold ThirdContext.adjX ThirdContext.adjY ThirdContext.adjNorm ThirdContext.cost cvpCost3
  ring

/-- The enumerated leaf is at least as good as every first coefficient
    for its fixed second and third coefficients. -/
theorem paramCandidate_optimal_q1 {p : ThirdContext} {k j : Word} (bounds : Q3Bounds p k)
    (leaf : LeafBounds (p.leaf k) j) (i : Int) :
    (paramCandidate (p.leaf k) j).cost.toInt ≤ p.cost i j.toInt k.toInt := by
  rw [paramCandidate_cost bounds leaf,paramCandidate_q1 bounds leaf]
  exact cvp3_first_optimal p.n.toInt p.a.toInt p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt i j.toInt k.toInt leaf.2.1.1


end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.paramCandidate_cost
#print axioms HermiteSVP.Rank4Research.paramCandidate_optimal_q1
