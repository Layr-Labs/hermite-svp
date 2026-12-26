import Submission.Rank4HistoryBase
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def omitGauss (rs : List Nat) : List Nat := rs.filter (fun r => r != 1)

theorem omitGauss_cons (r : Nat) (rs : List Nat) : omitGauss (r::rs)=if r=1 then omitGauss rs else r::omitGauss rs := by
  by_cases h : r=1 <;> simp [omitGauss,h]

theorem omitGauss_count {a : Nat} (ha : a≠1) (rs : List Nat) : (omitGauss rs).count a=rs.count a := by
  induction rs with
  | nil => rfl
  | cons r rs ih => by_cases hr : r=1 <;> simp [omitGauss_cons,hr,ih,ha,Ne.symm ha,List.count_cons]

theorem GaussChain.pot_mono2 {k : Nat} {v w : Columns4} {q : Nat} (g : GaussChain k v q w) : prefixPot w 2≤prefixPot v 2 := by
  have h := g.frame
  simp only [prefixPot,one_mul]
  exact Nat.mul_le_mul (Int.toNat_le_toNat h.2.1) (Int.toNat_le_toNat h.2.2.1)

/-- Read the next rank-two visit from a history whose first non-Gauss
    label is 2. The skipped rank-one chain is returned explicitly. -/
theorem ReductionHistory.pull2 {k r q : Nat} {v w : Columns4} {rs xs : List Nat}
    (h : ReductionHistory k v r w q rs) (he : omitGauss rs=2::xs) :
    ∃ a a' b n ts, GaussChain k v r a ∧ ReductionStep k a a' b 2 n ∧
      ReductionHistory k b n w q ts ∧ omitGauss ts=xs ∧ ts.length<rs.length := by
  induction h with
  | nil => simp [omitGauss] at he
  | @cons v v' w z r q l rs s tail ih =>
    rw [omitGauss_cons] at he
    by_cases hr : r=1
    · subst r
      simp only [ite_true] at he
      obtain ⟨a,a',b,n,ts,g,t,h',e,len⟩ := ih he
      exact ⟨a,a',b,n,ts,.step s g,t,h',e,by simp; omega⟩
    · rw [if_neg hr] at he
      injection he with r2 rhs
      subst r
      exact ⟨v,v',w,q,rs,.done _,s,tail,rhs,by simp⟩

/-- Count disjoint pairs, but only when two subsequent rank-two calls
    occur before any rank-three call. This leaves at most three calls per phase. -/
def pairMarks : List Nat → Nat
  | 2::2::2::2::rs => 1+pairMarks (2::2::rs)
  | _::rs => pairMarks rs
  | [] => 0

theorem pairMarks_cons_other (a : Nat) (rs : List Nat) (h : ¬∃ ts, a::rs=2::2::2::2::ts) :
    pairMarks (a::rs)=pairMarks rs := by
  obtain _|_|a := a <;> try rfl
  cases a with
  | succ a => rfl
  | zero =>
    cases rs with
    | nil => rfl
    | cons b rs =>
      obtain _|_|b := b <;> try rfl
      cases b with
      | succ b => rfl
      | zero =>
        cases rs with
        | nil => rfl
        | cons c rs =>
          obtain _|_|c := c <;> try rfl
          cases c with
          | succ c => rfl
          | zero =>
            cases rs with
            | nil => rfl
            | cons d rs =>
              obtain _|_|d := d <;> try rfl
              cases d with
              | succ d => rfl
              | zero => exact False.elim (h ⟨rs,rfl⟩)

theorem ReductionHistory.pair_power {k r q : Nat} {v w : Columns4} {rs : List Nat} (h : ReductionHistory k v r w q rs) :
    2^pairMarks (omitGauss rs)*prefixPot w 2≤prefixPot v 2 := by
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
      · rw [if_pos hr]; exact Htail.trans (s.pot_mono 2)
      · rw [if_neg hr]
        by_cases H : ∃ ts, r::omitGauss rs=2::2::2::2::ts
        · obtain ⟨xs,hex⟩ := H
          injection hex with hr2 hh
          subst r
          obtain ⟨a,a',b,n2,ts,g,t2,ht2,ht2eq,hlen2⟩ := tail.pull2 hh
          obtain ⟨c,c',d,n3,us,g',t3,ht3,ht3eq,hlen3⟩ := ht2.pull2 ht2eq
          obtain ⟨e,e',f,n4,vs,g'',t4,ht4,ht4eq,hlen4⟩ := ht3.pull2 ht3eq
          have half := rank2_three_half s g t2 g' t3 g''.q_le_two
          have hnext : ReductionHistory k c 2 w q (2::us) := .cons t3 ht3
          have hlen : (2::us).length<n := by simp; omega
          have HH := ih (2::us).length hlen hnext rfl
          rw [hh,pairMarks]
          have he' : omitGauss (2::us)=2::2::xs := by rw [omitGauss_cons,if_neg (by decide : (2:Nat)≠1),ht3eq]
          rw [he'] at HH
          rw [Nat.add_comm 1,pow_succ]
          calc
            _ = 2*(2^pairMarks (2::2::xs)*prefixPot w 2) := by ring
            _ ≤ 2*prefixPot c 2 := Nat.mul_le_mul_left _ HH
            _ ≤ _ := half
        · rw [pairMarks_cons_other _ _ H]; exact Htail.trans (s.pot_mono 2)

/-- Length of the leading uncharged rank-two run, capped at three. -/
def pairLead : List Nat → Nat
  | [] => 0
  | a::rs => if a=2 then min 3 (pairLead rs+1) else 0

theorem pairLead_le (rs : List Nat) : pairLead rs≤3 := by
  cases rs <;> simp [pairLead] <;> split_ifs <;> omega

theorem pairLead_lt3 (rs : List Nat) (h : ¬∃ ts, rs=2::2::2::ts) : pairLead rs<3 := by
  cases rs with
  | nil => decide
  | cons a rs =>
    by_cases ha : a=2
    · subst a
      cases rs with
      | nil => decide
      | cons b rs =>
        by_cases hb : b=2
        · subst b
          cases rs with
          | nil => decide
          | cons c rs =>
            by_cases hc : c=2
            · subst c; exact False.elim (h ⟨rs,rfl⟩)
            · simp [pairLead,hc]
        · simp [pairLead,hb]
    · simp [pairLead,ha]

theorem pairMarks_count (rs : List Nat) : rs.count 2≤2*pairMarks rs+3*(rs.length-rs.count 2)+pairLead rs := by
  generalize hlen : rs.length=n
  induction n using Nat.strong_induction_on generalizing rs with
  | ind n ih =>
    cases rs with
    | nil => simp [pairMarks,pairLead]
    | cons a rs =>
      have hn : rs.length<n := by simp at hlen; omega
      have Htail := ih rs.length hn rs rfl
      have hc : rs.count 2≤rs.length := List.count_le_length
      by_cases H : ∃ ts, a::rs=2::2::2::2::ts
      · obtain ⟨ts,he⟩ := H
        injection he with ha ht
        subst a rs
        have hlen2 : (2::2::ts).length<n := by simp at hlen ⊢; omega
        have HH := ih (2::2::ts).length hlen2 (2::2::ts) rfl
        have hl := pairLead_le (2::2::ts)
        have hcT : ts.count 2≤ts.length := List.count_le_length
        simp only [List.length_cons] at hlen
        simp only [pairMarks,List.count_cons_self,List.length_cons]
        have hl4 : pairLead (2::2::2::2::ts)=3 := by simp [pairLead]
        rw [hl4]
        simp only [List.count_cons_self,List.length_cons] at HH hl
        omega
      · rw [pairMarks_cons_other _ _ H]
        by_cases ha : a=2
        · subst a
          have hc0 : ¬∃ ts, rs=2::2::2::ts := by intro h; obtain ⟨ts,e⟩ := h; exact H ⟨ts,congrArg (List.cons 2) e⟩
          have hlead : pairLead (2::rs)=pairLead rs+1 := by
            have := pairLead_lt3 rs hc0
            simp only [pairLead,ite_true]; omega
          rw [hlead]; simp only [List.length_cons,List.count_cons_self]; omega
        · have hl := pairLead_le rs
          have hlead : pairLead (a::rs)=0 := by simp [pairLead,ha]
          rw [hlead]
          simp [List.count_cons,ha,Ne.symm ha]; omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionHistory.pair_power
#print axioms HermiteSVP.Rank4Research.pairMarks_count
