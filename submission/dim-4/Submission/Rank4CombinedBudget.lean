import Submission.Rank4HistoryPair
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- All rank-one steps and rank-two steps that return to rank two
    preserve or decrease the third sorted squared length. -/
theorem GaussChain.third_mono {k q : Nat} {v w : Columns4} (g : GaussChain k v q w) :
    lengthN w 2 ≤ lengthN v 2 := by
  unfold lengthN
  rw [g.frame.2.2.2 2 (by decide)]

theorem ReductionStep.third_mono2 {k q : Nat} {v v' w : Columns4}
    (s : ReductionStep k v v' w 2 q) (hq : q≤2) : lengthN w 2 ≤ lengthN v 2 := by
  unfold lengthN
  rw [(s.rank2_continues hq).2.1]
  exact Int.toNat_le_toNat (s.sorted 1 s.rank_lt)

theorem half_prefix3_of_half2 {v w : Columns4}
    (half : 2*prefixPot w 2≤prefixPot v 2) (third : lengthN w 2≤lengthN v 2) :
    2*prefixPot w 3≤prefixPot v 3 := by
  simp only [prefixPot] at half ⊢
  calc
    _ = (2*(lengthN w 0*lengthN w 1))*lengthN w 2 := by ring
    _ ≤ (1*lengthN v 0*lengthN v 1)*lengthN v 2 := Nat.mul_le_mul (by simpa only [one_mul] using half) third
    _ = _ := by ring

/-- Account for a rank-three contraction or an uncharged lower-rank
    step, with an arbitrary fixed power of two already accounted for. -/
theorem combined_cons {k r q m : Nat} {v v' w z : Columns4} {rs : List Nat}
    (s : ReductionStep k v v' w r q)
    (ih : 2^m*128^(rs.count 3)*prefixPot z 3≤97^(rs.count 3)*prefixPot w 3) :
    2^m*128^((r::rs).count 3)*prefixPot z 3≤97^((r::rs).count 3)*prefixPot v 3 := by
  by_cases hr : r=3
  · subst r
    simp only [List.count_cons_self,pow_succ]
    have drop := s.top_drop rfl
    calc
      _ = 128*(2^m*128^(rs.count 3)*prefixPot z 3) := by ring
      _ ≤ 128*(97^(rs.count 3)*prefixPot w 3) := Nat.mul_le_mul_left _ ih
      _ = 97^(rs.count 3)*(128*prefixPot w 3) := by ring
      _ ≤ 97^(rs.count 3)*(97*prefixPot v 3) := Nat.mul_le_mul_left _ drop
      _ = _ := by ring
  · simp [List.count_cons,hr,Ne.symm hr]
    exact ih.trans (Nat.mul_le_mul_left _ (s.pot_mono 3))

theorem ReductionHistory.pair_strong_power {k r q : Nat} {v w : Columns4} {rs : List Nat}
    (h : ReductionHistory k v r w q rs) :
    2^pairMarks (omitGauss rs)*128^(rs.count 3)*prefixPot w 3≤
      97^(rs.count 3)*prefixPot v 3 := by
  generalize he : rs.length=n
  induction n using Nat.strong_induction_on generalizing v r w q rs with
  | ind n ih =>
    cases h with
    | nil => simp [omitGauss,pairMarks]
    | @cons v v' u w r t q rs s tail =>
      have hn : rs.length<n := by simp at he; omega
      have Htail := ih rs.length hn tail rfl
      rw [omitGauss_cons]
      by_cases hr : r=1
      · rw [if_pos hr]; exact combined_cons s Htail
      · rw [if_neg hr]
        by_cases H : ∃ ts, r::omitGauss rs=2::2::2::2::ts
        · obtain ⟨xs,hex⟩ := H
          injection hex with hr2 hh
          subst r
          obtain ⟨a,a',b,n2,ts,g,t2,ht2,ht2eq,hlen2⟩ := tail.pull2 hh
          obtain ⟨c,c',d,n3,us,g',t3,ht3,ht3eq,hlen3⟩ := ht2.pull2 ht2eq
          obtain ⟨e,e',f,n4,vs,g'',t4,ht4,ht4eq,hlen4⟩ := ht3.pull2 ht3eq
          have half2 := rank2_three_half s g t2 g' t3 g''.q_le_two
          have third := g'.third_mono.trans ((t2.third_mono2 g'.q_le_two).trans
            (g.third_mono.trans (s.third_mono2 g.q_le_two)))
          have half := half_prefix3_of_half2 half2 third
          have hnext : ReductionHistory k c 2 w q (2::us) := .cons t3 ht3
          have hlen : (2::us).length<n := by simp; omega
          have HH := ih (2::us).length hlen hnext rfl
          have he' : omitGauss (2::us)=2::2::xs := by rw [omitGauss_cons,if_neg (by decide : (2:Nat)≠1),ht3eq]
          have c3eq : (2::rs).count 3=(2::us).count 3 := by
            rw [← omitGauss_count (by decide : (3:Nat)≠1) (2::rs),
                ← omitGauss_count (by decide : (3:Nat)≠1) (2::us),he',omitGauss_cons,
                if_neg (by decide : (2:Nat)≠1),hh]
            rfl
          rw [hh,pairMarks,c3eq]
          rw [he'] at HH
          rw [Nat.add_comm 1,pow_succ]
          calc
            _ = 2*(2^pairMarks (2::2::xs)*128^((2::us).count 3)*prefixPot w 3) := by ring
            _ ≤ 2*(97^((2::us).count 3)*prefixPot c 3) := Nat.mul_le_mul_left _ HH
            _ = 97^((2::us).count 3)*(2*prefixPot c 3) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ half
        · rw [pairMarks_cons_other _ _ H]; exact combined_cons s Htail

theorem ReductionHistory.gauss_strong_power {k r q : Nat} {v w : Columns4} {rs : List Nat}
    (h : ReductionHistory k v r w q rs) :
    2^gaussMarks rs*128^(rs.count 3)*prefixPot w 3≤97^(rs.count 3)*prefixPot v 3 := by
  induction h with
  | nil => simp [gaussMarks]
  | @cons v v' w z r q l rs s tail ih =>
    cases rs with
    | nil => rw [show gaussMarks [r]=gaussMarks [] by rfl]; exact combined_cons s ih
    | cons b rs =>
      cases rs with
      | nil => rw [show gaussMarks [r,b]=gaussMarks [b] by rfl]; exact combined_cons s ih
      | cons c rs =>
        by_cases H : r=1 ∧ b=1 ∧ c=1
        · obtain ⟨rfl,rfl,rfl⟩ := H
          cases tail with
          | cons t tail' =>
            cases tail' with
            | cons u tail'' =>
              have half1 := gauss_double_half s t
              have frame := s.gauss_frame
              have half : 2*prefixPot w 3≤prefixPot v 3 := by
                have eq : lengthN w 2=lengthN v 2 := by unfold lengthN; rw [frame.2.2.2 2 (by decide)]
                have h1 : 2*prefixPot w 2≤prefixPot v 2 := by
                  have h2 := Int.toNat_le_toNat frame.2.2.1
                  change lengthN w 1≤lengthN v 1 at h2
                  calc
                    _ = (2*prefixPot w 1)*lengthN w 1 := by rw [prefixPot]; ring
                    _ ≤ prefixPot v 1*lengthN v 1 := Nat.mul_le_mul half1 h2
                    _ = _ := rfl
                exact half_prefix3_of_half2 h1 eq.le
              rw [gaussMarks,if_pos (by decide : 1=1 ∧ 1=1 ∧ 1=1),Nat.add_comm 1,pow_succ]
              simp only [List.count_cons,show (1:Nat)≠3 by decide,show (3:Nat)≠1 by decide,beq_iff_eq,ite_false,add_zero] at ih ⊢
              calc
                _ = 2*(2^gaussMarks (1::1::rs)*128^(rs.count 3)*prefixPot z 3) := by ring
                _ ≤ 2*(97^(rs.count 3)*prefixPot w 3) := Nat.mul_le_mul_left _ ih
                _ = 97^(rs.count 3)*(2*prefixPot w 3) := by ring
                _ ≤ _ := Nat.mul_le_mul_left _ half
        · rw [gaussMarks,if_neg H,zero_add]; exact combined_cons s ih

/-- Since (128/97)^5 > 4, five times the number of lower-rank
    half-events plus twice the strong count is strictly below 540. -/
theorem combined_cap {m g P Q : Nat} (hp : 1≤Q) (hP : P<2^108)
    (h : 2^m*128^g*Q≤97^g*P) : 5*m+2*g≤539 := by
  have H := Nat.pow_le_pow_left h 5
  simp only [Nat.mul_pow,← pow_mul] at H
  have hbase : 2^2*97^5≤128^5 := by decide
  have hc := Nat.pow_le_pow_left hbase g
  rw [Nat.mul_pow,← pow_mul,← pow_mul,← pow_mul] at hc
  have hg : 2^(2*g)*97^(g*5)≤128^(g*5) := by simpa [Nat.mul_comm g 5] using hc
  have hq : 1≤Q^5 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hlow : 2^(5*m+2*g)*97^(g*5)≤2^(m*5)*128^(g*5)*Q^5 := by
    rw [pow_add,show 5*m=m*5 by omega, mul_assoc]
    exact (Nat.mul_le_mul_left _ hg).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^(m*5)*128^(g*5)) hq)
  have hc' : 2^(5*m+2*g)*97^(g*5)≤P^5*97^(g*5) := by
    exact hlow.trans (by simpa only [Nat.mul_comm (97^(g*5)) (P^5)] using H)
  have hpow : 2^(5*m+2*g)≤P^5 := Nat.le_of_mul_le_mul_right hc' (by positivity)
  have hp5 := Nat.pow_lt_pow_left hP (by decide : 5≠0)
  rw [← pow_mul] at hp5
  have hlt : 2^(5*m+2*g)<2^540 := hpow.trans_lt hp5
  by_contra hn
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 540≤5*m+2*g)
  omega

theorem combined_cap8 {m g P Q : Nat} (hp : 8≤Q) (hP : P<2^108)
    (h : 2^m*128^g*Q≤97^g*P) : 5*m+2*g≤524 := by
  have H := Nat.pow_le_pow_left h 5
  simp only [Nat.mul_pow,← pow_mul] at H
  have hbase : 2^2*97^5≤128^5 := by decide
  have hc := Nat.pow_le_pow_left hbase g
  rw [Nat.mul_pow,← pow_mul,← pow_mul,← pow_mul] at hc
  have hg : 2^(2*g)*97^(g*5)≤128^(g*5) := by simpa [Nat.mul_comm g 5] using hc
  have hq : 2^15≤Q^5 := by
    exact (show 2^15≤8^5 by decide).trans (Nat.pow_le_pow_left hp 5)
  have hlow : 2^(5*m+2*g+15)*97^(g*5)≤2^(m*5)*128^(g*5)*Q^5 := by
    have H' := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(m*5)) hg) hq
    rw [pow_add,pow_add,show 5*m=m*5 by omega]
    convert H' using 1 <;> ring
  have hc' : 2^(5*m+2*g+15)*97^(g*5)≤P^5*97^(g*5) := by
    exact hlow.trans (by simpa only [Nat.mul_comm (97^(g*5)) (P^5)] using H)
  have hpow : 2^(5*m+2*g+15)≤P^5 := Nat.le_of_mul_le_mul_right hc' (by positivity)
  have hp5 := Nat.pow_lt_pow_left hP (by decide : 5≠0)
  rw [← pow_mul] at hp5
  have hlt : 2^(5*m+2*g+15)<2^540 := hpow.trans_lt hp5
  by_contra hn
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 540≤5*m+2*g+15)
  omega

end HermiteSVP.Rank4Research
