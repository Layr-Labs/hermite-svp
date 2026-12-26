import Submission.Rank4Cvp3Numeric
import Submission.Rank4BestFold
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def Valid3Record (p : ThirdContext) (v : BestRecord) : Prop :=
  v.cost.toInt = p.cost v.q1.toInt v.q2.toInt v.q3.toInt

theorem threeRecords_valid {p : ThirdContext} {k q : Word}
    (b : Q3Bounds p k) (err : SecondCenterGood p k q) :
    ∀ v ∈ threeRecords (p.leaf k) (q-1#64), Valid3Record p v := by
  obtain ⟨b0,b1,b2⟩ := b.leaves q err
  intro v hv
  simp only [threeRecords,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact paramCandidate_cost b b0
  · exact paramCandidate_cost b b1
  · exact paramCandidate_cost b b2

theorem threeRecords_dominates {p : ThirdContext} {k q : Word}
    (b : Q3Bounds p k) (err : SecondCenterGood p k q) (i j : Int)
    (hj : |j-q.toInt|≤1) :
    ∃ v ∈ threeRecords (p.leaf k) (q-1#64), v.cost.toInt ≤ p.cost i j k.toInt := by
  obtain ⟨_,w0,w1,w2⟩ := center_word_window b.denPos b.ratio err
  obtain ⟨b0,b1,b2⟩ := b.leaves q err
  have js : j=q.toInt-1 ∨ j=q.toInt ∨ j=q.toInt+1 := by have := abs_le.mp hj; omega
  rcases js with h0|h1|h2
  · refine ⟨paramCandidate (p.leaf k) (q-1#64),?_,?_⟩
    · simp only [threeRecords,List.mem_cons,List.mem_nil_iff,or_false]; exact Or.inl trivial
    · rw [← h0] at w0
      have hh := paramCandidate_optimal_q1 b b0 i
      rwa [w0] at hh
  · refine ⟨paramCandidate (p.leaf k) ((q-1#64)+1#64),?_,?_⟩
    · simp only [threeRecords,List.mem_cons,List.mem_nil_iff,or_false]; exact Or.inr (Or.inl trivial)
    · rw [← h1] at w1
      have hh := paramCandidate_optimal_q1 b b1 i
      rwa [w1] at hh
  · refine ⟨paramCandidate (p.leaf k) ((q-1#64)+2#64),?_,?_⟩
    · simp only [threeRecords,List.mem_cons,List.mem_nil_iff,or_false]; exact Or.inr (Or.inr trivial)
    · rw [← h2] at w2
      have hh := paramCandidate_optimal_q1 b b2 i
      rwa [w2] at hh

theorem Cvp3Physical.cost_nonneg {p : ThirdContext} (h : Cvp3Physical p) (i j k : Int) :
    0≤p.cost i j k := by
  have loss : 0≤p.geo.loss i j k := by
    unfold TriGram.loss TriGram.loss2
    exact add_nonneg (add_nonneg (mul_nonneg h.tri.d1pos.le (sq_nonneg _))
      (mul_nonneg h.tri.d2pos.le (sq_nonneg _))) (mul_nonneg h.tri.d3pos.le (sq_nonneg _))
  have hc : 0≤(p.cost i j k:ℚ) := by rw [h.cost_identity]; linarith [h.energy,loss]
  exact_mod_cast hc

/-- The nonnegative integral cost has a global minimum, without requiring
    any enumeration bound for the minimizer's coefficients in advance. -/
theorem Cvp3Physical.exists_minimum {p : ThirdContext} (h : Cvp3Physical p) :
    ∃ i j k : Int, ∀ a b c : Int, p.cost i j k≤p.cost a b c := by
  classical
  let P (m : Nat) := ∃ i j k : Int, (p.cost i j k).toNat=m
  have hex : ∃ m, P m := ⟨_,0,0,0,rfl⟩
  obtain ⟨i,j,k,eq⟩ := Nat.find_spec hex
  refine ⟨i,j,k,?_⟩
  intro a b c
  have hmin := Nat.find_min' hex (show P (p.cost a b c).toNat from ⟨a,b,c,rfl⟩)
  have hi := Int.toNat_of_nonneg (h.cost_nonneg i j k)
  have ha := Int.toNat_of_nonneg (h.cost_nonneg a b c)
  change (p.cost i j k).toNat=Nat.find hex at eq
  omega

/-- The nine records evaluated by the actual machine contain a global
    minimizer for the rank-three closest-vector problem. The zero incumbent
    is also a genuine candidate. -/
theorem cvp3_winner_correct {p : ThirdContext} (h : Cvp3Physical p)
    (stored : p.d2=BitVec.ofInt 128 p.den)
    {q q0 q1 q2 : Word}
    (e : 100*|p.firstNum-q.toInt*p.firstDen|≤51*p.firstDen)
    (e0 : SecondCenterGood p (q-1#64) q0)
    (e1 : SecondCenterGood p ((q-1#64)+1#64) q1)
    (e2 : SecondCenterGood p ((q-1#64)+2#64) q2) :
    let v := nineBest ⟨p.n,0#64,0#64,0#64⟩ p (q-1#64) q0 q1 q2
    Valid3Record p v ∧ ∀ i j k : Int, v.cost.toInt≤p.cost i j k := by
  dsimp only
  let old : BestRecord := ⟨p.n,0#64,0#64,0#64⟩
  let k0 := q-1#64
  let k1 := k0+1#64
  let k2 := k0+2#64
  let v := nineBest old p k0 q0 q1 q2
  have center3 := h.first_center_error e
  obtain ⟨_,wk0,wk1,wk2⟩ := center_word_window h.first_rel.1 h.first_ratio e
  change k0.toInt=q.toInt-1 at wk0
  change k1.toInt=q.toInt at wk1
  change k2.toInt=q.toInt+1 at wk2
  have b0 : Q3Bounds p k0 := h.q3_bounds stored (by apply window_error center3; rw [wk0]; norm_num)
  have b1 : Q3Bounds p k1 := h.q3_bounds stored (by apply window_error center3; rw [wk1]; simp)
  have b2 : Q3Bounds p k2 := h.q3_bounds stored (by apply window_error center3; rw [wk2]; norm_num)
  obtain ⟨mem,_,hle⟩ := nineBest_minimal old p k0 q0 q1 q2
  change v ∈ old::nineRecords p k0 q0 q1 q2 at mem
  change ∀ x ∈ nineRecords p k0 q0 q1 q2, v.cost.toInt≤x.cost.toInt at hle
  have valid : Valid3Record p v := by
    simp only [List.mem_cons] at mem
    rcases mem with he|he
    · rw [he]
      unfold Valid3Record old ThirdContext.cost
      simp [cvpCost3]
    · simp only [nineRecords,List.mem_append] at he
      rcases he with (he|he)|he
      · exact threeRecords_valid b0 e0 v he
      · exact threeRecords_valid b1 e1 v he
      · exact threeRecords_valid b2 e2 v he
  refine ⟨valid,?_⟩
  obtain ⟨i,j,k,hmin⟩ := h.exists_minimum
  have minLoss : ∀ a b c : Int, p.geo.loss i j k≤p.geo.loss a b c := by
    intro a b c
    have hh : (p.cost i j k:ℚ)≤(p.cost a b c:ℚ) := by exact_mod_cast hmin a b c
    rw [h.cost_identity,h.cost_identity] at hh
    linarith
  have geom := h.tri
  have ratios := h.ratios
  let fake := nearestRat (p.geo.t2-p.geo.m32*(k:ℚ))
  have fakeGood : 100*|p.geo.t2-p.geo.m32*(k:ℚ)-(fake:ℚ)|≤51 := by
    have hh := nearestRat_error (p.geo.t2-p.geo.m32*(k:ℚ))
    change |(fake:ℚ)-(p.geo.t2-p.geo.m32*(k:ℚ))|≤1/2 at hh
    rw [abs_sub_comm] at hh
    linarith
  have wk : |k-q.toInt|≤1 :=
    (greedy_cvp3_windows p.geo geom.d1pos geom.d2pos geom.d3pos ratios.1 ratios.2 minLoss center3 fakeGood).1
  have ks : k=k0.toInt ∨ k=k1.toInt ∨ k=k2.toInt := by
    rw [wk0,wk1,wk2]
    have := abs_le.mp wk
    omega
  have dom (kw q' : Word) (ke : k=kw.toInt) (bounds : Q3Bounds p kw) (err : SecondCenterGood p kw q')
      (embed : ∀ x ∈ threeRecords (p.leaf kw) (q'-1#64), x ∈ nineRecords p k0 q0 q1 q2) :
      v.cost.toInt≤p.cost i j k := by
    have ce := h.second_center_error err
    rw [← ke] at ce
    have wj := (greedy_cvp3_windows p.geo geom.d1pos geom.d2pos geom.d3pos ratios.1 ratios.2 minLoss center3 ce).2
    obtain ⟨x,memx,lex⟩ := threeRecords_dominates bounds err i j wj
    rw [← ke] at lex
    exact (hle x (embed x memx)).trans lex
  have hv : v.cost.toInt≤p.cost i j k := by
    rcases ks with he|he|he
    · apply dom k0 q0 he b0 e0
      intro x hx
      simp only [nineRecords,List.mem_append]
      exact Or.inl (Or.inl hx)
    · apply dom k1 q1 he b1 e1
      intro x hx
      simp only [nineRecords,List.mem_append]
      exact Or.inl (Or.inr hx)
    · apply dom k2 q2 he b2 e2
      intro x hx
      simp only [nineRecords,List.mem_append]
      exact Or.inr hx
  intro a b c
  exact hv.trans (hmin a b c)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_winner_correct
