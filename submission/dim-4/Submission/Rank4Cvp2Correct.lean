import Submission.Rank4Cvp2Winner
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Under the actual rank-two Gram hypotheses, the exact machine winner
    is the integer closest-vector winner. It includes the zero incumbent,
    so the selected squared norm never increases. -/
theorem cvp2_winner_correct {n a c g x y : Int}
    (ha : 0<a) (hac : a≤c) (hc : c≤68718428164)
    (hn : 0≤n) (hnM : n≤68718428164)
    (hg : 2*|g|≤a) (hx : |x|≤68718428164) (hy : |y|≤68718428164)
    (hxs : x^2≤a*68718428164) (hys : y^2≤c*68718428164)
    (nonneg : ∀ i j : Int, 0≤cvpCost n a c g x y i j) :
    let p := low2IntContext a c g x y
    let m := (67108864*g).tdiv a
    let q := roundTZ (67108864*y-m*x) (67108864*c-m*g)
    let winner := int2Three n a c g x y q
    Low2EntryBounds p ∧ low2Three p ⟨0#64,0#64,0#64⟩ (low2Start p) = winner.word ∧
    Fits64 winner.gain ∧ winner.gain = n-cvpCost n a c g x y winner.q1 winner.q2 ∧
    (∀ i j : Int, cvpCost n a c g x y winner.q1 winner.q2 ≤ cvpCost n a c g x y i j) := by
  dsimp only
  let p := low2IntContext a c g x y
  let m := (67108864*g).tdiv a
  let q := roundTZ (67108864*y-m*x) (67108864*c-m*g)
  let zero : Int2Best := ⟨0,0,0⟩
  let cand (j : Int) := int2Candidate n a c g x y j
  obtain ⟨bounds,center,he⟩ := cvp2_physical_bounds ha hac hc hg hx hy hxs hys
  change Low2EntryBounds p at bounds
  change low2Center p = W64 q at center
  change 1000*|a*y-g*x-q*(a*c-g^2)|≤511*(a*c-g^2) at he
  have hm := (mu26_spec ha hg).2
  change |m|≤33554432 at hm
  have hq := (projected_round_bound ha hac hg hxs hys hm).2
  change |q|≤524288 at hq
  have af : Fits64 a := by unfold Fits64; omega
  have gabs : |g|≤68718428164 := by have := abs_nonneg g; omega
  have hnear (j : Int) (hj : |j-q|≤1) : |j|≤524289 := by
    have := abs_add_le (j-q) q
    rw [show j-q+q=j by ring] at this
    omega
  have res (j : Int) (hj : |j-q|≤1) : Fits64 (x-j*g) :=
    cvp2_residual_fits gabs hx (hnear j hj)
  have f (j : Int) (hj : |j-q|≤1) : Fits64 (cand j).gain := by
    change Fits64 (n-cvpCost n a c g x y (roundTZ (x-j*g) a) j)
    have hrem : 2*|x-g*j-a*roundTZ (x-j*g) a|≤a := by
      simpa [mul_comm,mul_left_comm,mul_assoc] using (roundTZ_rem_bound (g := x-j*g) ha)
    exact cvp2_gain_fits ha hac hc hn hnM hg he hj hrem (nonneg _ _)
  have h0 : |q-1-q|≤1 := by rw [show q-1-q=(-1:Int) by ring]; decide
  have h1 : |q-q|≤1 := by simp
  have h2 : |q+1-q|≤1 := by rw [show q+1-q=(1:Int) by ring]; decide
  have fzero : Fits64 zero.gain := by change Fits64 0; unfold Fits64; decide
  have f0 := f (q-1) h0
  have f1 := f q h1
  have f2 := f (q+1) h2
  have fb0 := int2Pick_fits fzero f0
  have fb1 := int2Pick_fits fb0 f1
  have fb2 := int2Pick_fits fb1 f2
  have step0 := low2Choose_int (n := n) (c := c) (y := y) af (res (q-1) h0) fzero f0
  have step1 := low2Choose_int (n := n) (c := c) (y := y) af (res q h1) fb0 f1
  have step2 := low2Choose_int (n := n) (c := c) (y := y) af (res (q+1) h2) fb1 f2
  have st : low2Start p = W64 (q-1) := by
    rw [low2Start,center,show (1#64 : Word) = W64 1 by decide,W64_sub]
  have st1 : low2Start p + 1#64 = W64 q := by
    rw [st,show (1#64 : Word) = W64 1 by decide,W64_add,show q-1+1=q by ring]
  have st2 : low2Start p + 2#64 = W64 (q+1) := by
    rw [st,show (2#64 : Word) = W64 2 by decide,W64_add,show q-1+2=q+1 by ring]
  refine ⟨bounds,?_,fb2,int2Three_cost n a c g x y q,int2Three_optimal ha hac hg he⟩
  change low2Three p zero.word (low2Start p) = _
  unfold low2Three
  rw [st1,st2,st,step0,step1,step2]
  rfl

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_winner_correct
