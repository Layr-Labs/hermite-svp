import Submission.Rank4CombinedBudget
import Submission.Rank4ReductionFinish
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem ReductionHistory.end_positive {k r q : Nat} {v w : Columns4} {rs : List Nat}
    (h : ReductionHistory k v r w q rs) (pos : ∀ i<k, 0<norm4 (v i)) : ∀ i<k, 0<norm4 (w i) := by
  induction h with
  | nil => exact pos
  | @cons v v' w z r q l rs s tail ih =>
    have hp := normalInsertion_perm s.rank_lt v'
    rw [s.insertion] at hp
    exact ih (hp.positive s.postpositive)

theorem ranks_count_length {rs : List Nat} (h : ∀ i, i ∈ rs → 0 < i ∧ i ≤ 3) :
    rs.count 1+rs.count 2+rs.count 3=rs.length := by
  induction rs with
  | nil => decide
  | cons a rs ih =>
    obtain ⟨ha0,ha3⟩ := h a (by simp)
    have hh := ih (fun i hi => h i (by simp [hi]))
    interval_cases a <;> simp [List.count_cons] <;> omega

theorem omitGauss_length (rs : List Nat) : (omitGauss rs).length+rs.count 1=rs.length := by
  induction rs with
  | nil => decide
  | cons r rs ih => by_cases hr : r=1 <;> simp [omitGauss_cons,hr,List.count_cons] <;> omega

theorem ReductionHistory.count_bound {k r q : Nat} {v w : Columns4} {rs : List Nat} (hk : 0<k) (hk4 : k≤4)
    (h : ReductionHistory k v r w q rs) (pos : ∀ i<k, 0<norm4 (v i))
    (cap : ∀ i<k, norm4 (v i)≤68718428164) : rs.count 1≤2479 ∧ rs.count 2≤952 ∧ rs.count 3≤269 := by
  have p := h.end_positive pos
  have rank := h.ranks
  have all : ∀ i, i ∈ rs → 0 < i ∧ i ≤ 3 := fun i hi => ⟨(rank i hi).1,by have := (rank i hi).2; omega⟩
  have leng := ranks_count_length all
  have third : rs.count 3≤269 := by
    by_cases hk3 : 3≤k
    · exact strong_count_cap (prefixPot_pos p hk3) (by simpa using prefixPot_cap cap hk3) h.strong_power
    · have hnot : 3∉rs := by intro hh; have := (rank 3 hh).2; omega
      rw [List.count_eq_zero.mpr hnot]; decide
  have second : rs.count 2≤952 := by
    by_cases hk2 : 2≤k
    · have hm := half_count_cap (N:=72) (prefixPot_pos p hk2) ((prefixPot_cap cap hk2).trans_lt (by decide)) h.pair_power
      have mark := pairMarks_count (omitGauss rs)
      have lead := pairLead_le (omitGauss rs)
      have len := omitGauss_length rs
      rw [omitGauss_count (by decide : (2:Nat)≠1)] at mark
      omega
    · have hnot : 2∉rs := by intro hh; have := (rank 2 hh).2; omega
      rw [List.count_eq_zero.mpr hnot]; decide
  have hm := half_count_cap (N:=36) (prefixPot_pos p (by omega : 1≤k)) ((prefixPot_cap cap (by omega : 1≤k)).trans_lt (by decide)) h.gauss_power
  have marked := gaussMarks_count rs
  have lead := gaussLead_le rs
  exact ⟨by omega,second,third⟩

theorem historyCost_eq {rs : List Nat} (h : ∀ i, i ∈ rs → 0 < i ∧ i ≤ 3) :
    historyCost rs=103*rs.count 1+301*rs.count 2+1687*rs.count 3 := by
  induction rs with
  | nil => decide
  | cons a rs ih =>
    obtain ⟨ha0,ha3⟩ := h a (by simp)
    have hh := ih (fun i hi => h i (by simp [hi]))
    rw [historyCost,List.map_cons,List.sum_cons,← historyCost,hh]
    interval_cases a <;> simp [macroBudget,visitBudget,normalInsertCostBound,List.count_cons] <;> omega

theorem ReductionHistory.cost_bound {k r q : Nat} {v w : Columns4} {rs : List Nat} (hk : 0<k) (hk4 : k≤4)
    (h : ReductionHistory k v r w q rs) (pos : ∀ i<k, 0<norm4 (v i))
    (cap : ∀ i<k, norm4 (v i)≤68718428164) : historyCost rs≤995692 := by
  have ⟨a,b,c⟩ := h.count_bound hk hk4 pos cap
  rw [historyCost_eq (fun i hi => ⟨(h.ranks i hi).1,by have := (h.ranks i hi).2; omega⟩)]
  omega

/-- The nonempty history can be split before its last ordinary visit.
    That visit starts with a non-unit shortest basis column. -/
theorem ReductionHistory.split_last {k r q : Nat} {v w : Columns4} {rs : List Nat}
    (h : ReductionHistory k v r w q rs) (hne : rs≠[]) :
    ∃ u u' l pre, ReductionHistory k v r u l pre ∧
      ReductionStep k u u' w l q ∧ rs=pre++[l] := by
  induction h with
  | nil => contradiction
  | @cons v v' u w r t q rs s tail ih =>
    by_cases hz : rs=[]
    · subst rs
      cases tail
      exact ⟨v,v',r,[],.nil _ _,s,rfl⟩
    · obtain ⟨a,a',l,pre,hp,sl,eq⟩ := ih hz
      exact ⟨a,a',l,r::pre,.cons s hp,sl,by rw [eq]; rfl⟩

/-- All three visit counts are constrained jointly by the same
    prefix-three potential. If the history ends at a non-unit
    state, there are at least eight units of remaining potential. -/
theorem ReductionHistory.combined_cost {k r q : Nat} {v w : Columns4} {rs : List Nat}
    (hk : 0<k) (hk4 : k≤4) (h : ReductionHistory k v r w q rs)
    (cap : ∀ i<k, norm4 (v i)≤68718428164) (hq : 8≤prefixPot w 3)
    (hk3 : 3≤k) : historyCost rs≤896195 := by
  have rank := h.ranks
  have all : ∀ i, i ∈ rs → 0 < i ∧ i ≤ 3 := fun i hi => ⟨(rank i hi).1,by have := (rank i hi).2; omega⟩
  have leng := ranks_count_length all
  have hp : prefixPot v 3<2^108 := (prefixPot_cap cap hk3).trans_lt (by decide)
  have pair := combined_cap8 hq hp h.pair_strong_power
  have gauss := combined_cap8 hq hp h.gauss_strong_power
  have m := pairMarks_count (omitGauss rs)
  have lead := pairLead_le (omitGauss rs)
  have len := omitGauss_length rs
  rw [omitGauss_count (by decide : (2:Nat)≠1)] at m
  have marked := gaussMarks_count rs
  have lead' := gaussLead_le rs
  have bound3 : rs.count 3≤262 := by omega
  have bound2 : rs.count 2≤789 := by omega
  have bound1 : rs.count 1≤2104 := by omega
  rw [historyCost_eq all]
  omega

theorem ReductionHistory.cost_bound_refined {k r q : Nat} {v w : Columns4} {rs : List Nat} (hk : 0<k) (hk4 : k≤4)
    (h : ReductionHistory k v r w q rs) (pos : ∀ i<k, 0<norm4 (v i))
    (cap : ∀ i<k, norm4 (v i)≤68718428164) : historyCost rs≤897882 := by
  by_cases hk3 : 3≤k
  · by_cases hz : rs=[]
    · subst rs; decide
    · obtain ⟨u,u',l,pre,hp,sl,eq⟩ := h.split_last hz
      have h0 := sl.positive 0 hk
      have hn := sl.nonunit
      have h1 : norm4 (u 0) ≤ norm4 (u 1) := sl.sorted 0 (by omega)
      have h2 : norm4 (u 1) ≤ norm4 (u 2) := sl.sorted 1 (by omega)
      have N0 : 2≤lengthN u 0 := by have := lengthN_cast u 0; omega
      have N1 : 2≤lengthN u 1 := by have := lengthN_cast u 1; omega
      have N2 : 2≤lengthN u 2 := by have := lengthN_cast u 2; omega
      have HQ : 8≤prefixPot u 3 := by
        simpa [prefixPot] using Nat.mul_le_mul (Nat.mul_le_mul N0 N1) N2
      have cb := hp.combined_cost hk hk4 cap HQ hk3
      have lr := sl.rank_pos
      have ll := sl.rank_lt
      have hc : macroBudget l≤1687 := by
        have : l≤3 := by omega
        interval_cases l <;> decide
      rw [eq,historyCost,List.map_append,List.sum_append]
      change historyCost pre + macroBudget l ≤ _
      omega
  · have ⟨a,b,c⟩ := h.count_bound hk hk4 pos cap
    have nr : 3∉rs := by intro hh; have := (h.ranks 3 hh).2; omega
    have ec := List.count_eq_zero.mpr nr
    rw [historyCost_eq (fun i hi => ⟨(h.ranks i hi).1,by have := (h.ranks i hi).2; omega⟩)]
    omega

theorem endCost_bound {k q : Nat} (hk : k≤4) (hq : 0<q) (hqk : q≤k) : endCost k q≤1687 := by
  unfold endCost
  by_cases h : q<k
  · rw [if_pos h]
    have hq3 : q≤3 := by omega
    interval_cases q <;> decide
  · rw [if_neg h]; decide

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionHistory.count_bound
#print axioms HermiteSVP.Rank4Research.ReductionHistory.cost_bound
