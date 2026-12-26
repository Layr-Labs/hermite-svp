import Submission.Rank4History
import Submission.Rank4Rank2Link
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem ReductionHistory.mono {k r q : Nat} {v w : Columns4} {rs : List Nat} (h : ReductionHistory k v r w q rs) (n : Nat) : prefixPot w n≤prefixPot v n := by
  induction h with
  | nil => exact le_rfl
  | cons s _ ih => exact ih.trans (s.pot_mono n)

theorem ReductionHistory.append {k r q l : Nat} {v w z : Columns4} {rs ts : List Nat}
    (h : ReductionHistory k v r w q rs) (h' : ReductionHistory k w q z l ts) : ReductionHistory k v r z l (rs++ts) := by
  induction h with
  | nil => exact h'
  | cons s _ ih => exact .cons s (ih h')

theorem ReductionHistory.ranks {k r q : Nat} {v w : Columns4} {rs : List Nat} (h : ReductionHistory k v r w q rs) : ∀ i, i ∈ rs → 0 < i ∧ i < k := by
  induction h with
  | nil => simp
  | cons s _ ih => intro i hi; simp only [List.mem_cons] at hi; rcases hi with rfl|hi; exact ⟨s.rank_pos,s.rank_lt⟩; exact ih i hi

theorem ReductionHistory.strong_power {k r q : Nat} {v w : Columns4} {rs : List Nat} (h : ReductionHistory k v r w q rs) :
    128^(rs.count 3)*prefixPot w 3≤97^(rs.count 3)*prefixPot v 3 := by
  induction h with
  | nil => simp
  | @cons v v' w z r q l rs s tail ih =>
    by_cases hr : r=3
    · subst r
      simp only [List.count_cons_self,pow_succ]
      have hd := s.top_drop rfl
      calc
        _ = 128*(128^(rs.count 3)*prefixPot z 3) := by ring
        _ ≤ 128*(97^(rs.count 3)*prefixPot w 3) := Nat.mul_le_mul_left _ ih
        _ = 97^(rs.count 3)*(128*prefixPot w 3) := by ring
        _ ≤ 97^(rs.count 3)*(97*prefixPot v 3) := Nat.mul_le_mul_left _ hd
        _ = _ := by ring
    · simp [List.count_cons,hr,Ne.symm hr]
      exact ih.trans (Nat.mul_le_mul_left _ (s.pot_mono 3))

theorem strong_count_cap {m P Q : Nat} (hp : 1≤Q) (hP : P≤68718428164^3) (h : 128^m*Q≤97^m*P) : m≤269 := by
  by_contra hn
  have hm : 270≤m := by omega
  let j := m-270
  have eq : m=270+j := by dsimp [j]; omega
  rw [eq,pow_add,pow_add] at h
  have hp0 : 128^(270:Nat)≤128^270*Q := by simpa only [mul_one] using Nat.mul_le_mul_left (128^270) hp
  have hM : 97^270*P < 128^270 := (Nat.mul_le_mul_left _ hP).trans_lt (by decide)
  have hj : 97^j≤128^j := Nat.pow_le_pow_left (by decide) _
  have hpos : 0<97^j := by positivity
  have hcontra := Nat.mul_lt_mul_of_pos_right (hM.trans_le hp0) hpos
  have HH := Nat.mul_le_mul_left (128^270*Q) hj
  have he : 128^270 * 128^j * Q = (128^270*Q)*128^j := by ring
  have he' : 97^270 * 97^j * P = (97^270*P)*97^j := by ring
  rw [he,he'] at h
  omega

theorem half_count_cap {m P Q N : Nat} (hp : 1≤Q) (hP : P<2^N) (h : 2^m*Q≤P) : m<N := by
  by_contra hn
  have h0 : 2^N≤2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 2^m≤2^m*Q := by simpa using Nat.mul_le_mul_left (2^m) hp
  omega

/-- `gaussMarks` marks all but the last two visits of every contiguous run
    of rank-one calls. Every marked call has a strict half-potential drop. -/
def gaussMarks : List Nat → Nat
  | a::b::c::rs => (if a=1 ∧ b=1 ∧ c=1 then 1 else 0)+gaussMarks (b::c::rs)
  | _ => 0

theorem ReductionHistory.gauss_power {k r q : Nat} {v w : Columns4} {rs : List Nat} (h : ReductionHistory k v r w q rs) :
    2^gaussMarks rs*prefixPot w 1≤prefixPot v 1 := by
  induction h with
  | nil => simp [gaussMarks]
  | @cons v v' w z r q l rs s tail ih =>
    cases rs with
    | nil => exact (by simpa [gaussMarks] using (tail.mono 1).trans (s.pot_mono 1))
    | cons b rs =>
      cases rs with
      | nil => exact (by simpa [gaussMarks] using (tail.mono 1).trans (s.pot_mono 1))
      | cons c rs =>
        by_cases H : r=1 ∧ b=1 ∧ c=1
        · obtain ⟨rfl,rfl,rfl⟩ := H
          cases tail with
          | cons t tail' =>
            cases tail' with
            | cons u tail'' =>
              have half := gauss_double_half s t
              rw [gaussMarks,if_pos (by decide : 1=1 ∧ 1=1 ∧ 1=1),Nat.add_comm 1,pow_succ]
              calc
                _ = 2*(2^gaussMarks (1::1::rs)*prefixPot z 1) := by ring
                _ ≤ 2*prefixPot w 1 := Nat.mul_le_mul_left _ ih
                _ ≤ _ := half
        · rw [gaussMarks,if_neg H,zero_add]; exact ih.trans (s.pot_mono 1)

/-- Boundary loss of at most two rank-one calls per run. -/
def gaussLead : List Nat → Nat
  | a::b::rs => if a=1 then if b=1 then 2 else 1 else 0
  | [a] => if a=1 then 1 else 0
  | [] => 0

theorem gaussMarks_count (rs : List Nat) : rs.count 1≤gaussMarks rs+2*(rs.length-rs.count 1)+gaussLead rs := by
  induction rs with
  | nil => decide
  | cons a rs ih =>
    have hlen : rs.count 1≤rs.length := List.count_le_length
    cases rs with
    | nil => by_cases ha : a=1 <;> simp [ha,List.count_cons,gaussMarks,gaussLead]
    | cons b rs =>
      cases rs with
      | nil => by_cases ha : a=1 <;> by_cases hb : b=1 <;> simp [ha,hb,List.count_cons,gaussMarks,gaussLead] at * <;> omega
      | cons c rs =>
        by_cases ha : a=1 <;> by_cases hb : b=1 <;> by_cases hc : c=1 <;>
          simp [ha,hb,hc,List.count_cons,gaussMarks,gaussLead] at * <;> omega

theorem gaussLead_le (rs : List Nat) : gaussLead rs≤2 := by
  cases rs with
  | nil => decide
  | cons a rs => cases rs <;> simp [gaussLead] <;> split_ifs <;> decide

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionHistory.strong_power
#print axioms HermiteSVP.Rank4Research.ReductionHistory.gauss_power
#print axioms HermiteSVP.Rank4Research.gaussMarks_count
