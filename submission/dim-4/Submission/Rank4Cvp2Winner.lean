import Submission.Rank4Cvp2Exact
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

structure Int2Best where
  gain : Int
  q1 : Int
  q2 : Int

def Int2Best.word (b : Int2Best) : Low2Best := ⟨W64 b.gain,W64 b.q1,W64 b.q2⟩
def int2Pick (b v : Int2Best) : Int2Best := if b.gain < v.gain then v else b
def int2Candidate (n a c g x y j : Int) : Int2Best :=
  let r := roundTZ (x-j*g) a
  ⟨n-cvpCost n a c g x y r j,r,j⟩
def int2Three (n a c g x y q : Int) : Int2Best :=
  int2Pick (int2Pick (int2Pick ⟨0,0,0⟩ (int2Candidate n a c g x y (q-1)))
    (int2Candidate n a c g x y q)) (int2Candidate n a c g x y (q+1))

theorem int2Pick_gain (b v : Int2Best) : (int2Pick b v).gain = max b.gain v.gain := by
  unfold int2Pick
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

theorem int2Pick_fits {b v : Int2Best} (hb : Fits64 b.gain) (hv : Fits64 v.gain) :
    Fits64 (int2Pick b v).gain := by unfold int2Pick; split_ifs <;> assumption

theorem low2Choose_int {n a c g x y j : Int} {old : Int2Best}
    (ha : Fits64 a) (hr : Fits64 (x-j*g)) (hb : Fits64 old.gain)
    (hv : Fits64 (int2Candidate n a c g x y j).gain) :
    low2Choose (low2IntContext a c g x y) old.word (W64 j) =
      (int2Pick old (int2Candidate n a c g x y j)).word := by
  unfold low2Choose
  dsimp only
  rw [cvp2_q_word ha hr,cvp2_gain_word n]
  let r := roundTZ (x-j*g) a
  change (⟨choose2 (W64 old.gain) (W64 (n-cvpCost n a c g x y r j)) (W64 old.gain) (W64 (n-cvpCost n a c g x y r j)),
    choose2 (W64 old.gain) (W64 (n-cvpCost n a c g x y r j)) (W64 old.q1) (W64 r),
    choose2 (W64 old.gain) (W64 (n-cvpCost n a c g x y r j)) (W64 old.q2) (W64 j)⟩ : Low2Best) = _
  change Fits64 (n-cvpCost n a c g x y r j) at hv
  simp only [choose2,W64_slt_iff hb hv]
  unfold int2Pick int2Candidate Int2Best.word
  dsimp only
  by_cases h : old.gain < n-cvpCost n a c g x y r j <;> simp [h,r]

/-- Every stored candidate is an actual cost/coordinate record; taking the
    maximum gain among the records minimizes squared norm. -/
theorem int2Pick_cost {n a c g x y : Int} {b v : Int2Best}
    (hb : b.gain = n-cvpCost n a c g x y b.q1 b.q2)
    (hv : v.gain = n-cvpCost n a c g x y v.q1 v.q2) :
    (int2Pick b v).gain = n-cvpCost n a c g x y (int2Pick b v).q1 (int2Pick b v).q2 := by
  unfold int2Pick
  split_ifs <;> assumption

theorem int2Three_gain (n a c g x y q : Int) :
    (int2Three n a c g x y q).gain =
      max (max (max 0 (int2Candidate n a c g x y (q-1)).gain) (int2Candidate n a c g x y q).gain)
        (int2Candidate n a c g x y (q+1)).gain := by
  unfold int2Three
  simp only [int2Pick_gain]

theorem int2Three_cost (n a c g x y q : Int) :
    (int2Three n a c g x y q).gain =
      n-cvpCost n a c g x y (int2Three n a c g x y q).q1 (int2Three n a c g x y q).q2 := by
  unfold int2Three
  apply int2Pick_cost
  · apply int2Pick_cost
    · apply int2Pick_cost
      · simp [cvpCost]
      · rfl
    · rfl
  · rfl

/-- Mathematical minimum of the three candidates (and incumbent zero) is
    the exact closest vector in the two-dimensional span. -/
theorem int2Three_optimal {n a c g x y q : Int}
    (ha : 0<a) (hac : a≤c) (hg : 2*|g|≤a)
    (he : 1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2)) :
    ∀ i j : Int, cvpCost n a c g x y (int2Three n a c g x y q).q1
        (int2Three n a c g x y q).q2 ≤ cvpCost n a c g x y i j := by
  intro i j
  have hgain := int2Three_gain n a c g x y q
  have hcost := int2Three_cost n a c g x y q
  let b := int2Three n a c g x y q
  have ga0 : (int2Candidate n a c g x y (q-1)).gain ≤ b.gain := by
    change _ ≤ (int2Three n a c g x y q).gain
    rw [hgain]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have ga1 : (int2Candidate n a c g x y q).gain ≤ b.gain := by
    change _ ≤ (int2Three n a c g x y q).gain
    rw [hgain]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have ga2 : (int2Candidate n a c g x y (q+1)).gain ≤ b.gain := by
    change _ ≤ (int2Three n a c g x y q).gain
    rw [hgain]
    exact le_max_right _ _
  have gbound (k : Int) (hk : (int2Candidate n a c g x y k).gain ≤ b.gain) :
      cvpCost n a c g x y b.q1 b.q2 ≤ cvpCost n a c g x y (roundTZ (x-k*g) a) k := by
    change n-cvpCost n a c g x y (roundTZ (x-k*g) a) k ≤ b.gain at hk
    change b.gain = n-cvpCost n a c g x y b.q1 b.q2 at hcost
    omega
  have first (k : Int) : cvpCost n a c g x y (roundTZ (x-k*g) a) k ≤ cvpCost n a c g x y i k := by
    apply cvp2_first_optimal ha
    simpa [mul_comm,mul_left_comm,mul_assoc] using (roundTZ_rem_bound (g := x-k*g) ha)
  by_cases hfar : 2≤|j-q|
  · have hrem : 2*|x-g*q-a*roundTZ (x-q*g) a|≤a := by
      simpa [mul_comm,mul_left_comm,mul_assoc] using (roundTZ_rem_bound (g := x-q*g) ha)
    exact (gbound q ga1).trans (cvp2_three_candidates ha hac hg he hrem hfar).le
  · have hj : j=q-1 ∨ j=q ∨ j=q+1 := by have := abs_lt.mp (show |j-q|<2 by omega); omega
    rcases hj with rfl|rfl|rfl
    · exact (gbound _ ga0).trans (first _)
    · exact (gbound _ ga1).trans (first _)
    · exact (gbound _ ga2).trans (first _)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.int2Three_optimal
#print axioms HermiteSVP.Rank4Research.low2Choose_int
