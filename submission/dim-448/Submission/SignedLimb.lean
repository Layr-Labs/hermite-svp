import Submission.LimbBits

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

structure SignedWords where
  negative : Bool
  words : List Word

def signedValue (a : SignedWords) : Int :=
  if a.negative then -(value a.words : Int) else (value a.words : Int)

def signedMultiply (a b : SignedWords) : SignedWords :=
  ⟨a.negative ^^ b.negative, multiply a.words b.words⟩

theorem signedMultiply_exact (a b : SignedWords) :
    signedValue (signedMultiply a b)=signedValue a*signedValue b := by
  rcases a with ⟨an, aw⟩
  rcases b with ⟨bn, bw⟩
  cases an <;> cases bn <;> simp [signedValue, signedMultiply, multiply_exact]

def isZero : List Word → Bool
  | [] => true
  | w::ws => (w==0) && isZero ws

theorem isZero_value (ws : List Word) : isZero ws=true ↔ value ws=0 := by
  induction ws with
  | nil => simp [isZero, value]
  | cons w ws ih =>
    have hw : w=0 ↔ w.toNat=0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact BitVec.eq_of_toNat_eq h
    simp only [isZero, Bool.and_eq_true, beq_iff_eq, ih, value,
      Nat.add_eq_zero, Nat.mul_eq_zero, hw]
    simp [radix]

def signedFloor (a : SignedWords) (d : List Word) : SignedWords :=
  let result := divide a.words d
  let round := a.negative && !isZero result.2
  let q := addWords result.1 (List.replicate result.1.length 0) (bitWord round)
  ⟨a.negative, q.1⟩

theorem signedFloor_magnitude (a : SignedWords) (d : List Word)
    (hlen : a.words.length=d.length) (hd : 0<value d) :
    value (signedFloor a d).words = value a.words/value d +
      (a.negative && !isZero (divide a.words d).2).toNat := by
  let result := divide a.words d
  let round := a.negative && !isZero result.2
  have hs := divide_exact a.words d hlen hd
  have hq : value result.1=value a.words/value d := hs.2.2.1
  have hr : value result.2=value a.words%value d := hs.2.2.2
  have hbound : value result.1+round.toNat ≤ value a.words := by
    cases hround : round with
    | false =>
      rw [hq]
      change value a.words/value d+0≤value a.words
      exact Nat.div_le_self _ _
    | true =>
      have hnonzero : value result.2≠0 := by
        intro hz
        have hb := (isZero_value result.2).2 hz
        simp [round, hb] at hround
      have hp : 0<value result.2 := by omega
      have hsum := Nat.div_add_mod (value a.words) (value d)
      rw [← hq, ← hr] at hsum
      change value result.1+1≤value a.words
      nlinarith
  have hfit : value result.1+value (List.replicate result.1.length (0 : Word))+
      (bitWord round).toNat < radix^result.1.length := by
    rw [value_zeroes, bitWord_value, hs.1, ← hlen]
    have h := value_lt a.words
    omega
  have he := (addWords_no_overflow result.1 (List.replicate result.1.length 0)
    (bitWord round) (by simp) hfit).2
  change value (addWords result.1 (List.replicate result.1.length 0) (bitWord round)).1 = _
  rw [he, value_zeroes, bitWord_value, hq]
  rfl

theorem signedFloor_length (a : SignedWords) (d : List Word)
    (hlen : a.words.length=d.length) (hd : 0<value d) :
    (signedFloor a d).words.length=d.length := by
  have hs := divide_exact a.words d hlen hd
  change (addWords (divide a.words d).1 _ _).1.length=d.length
  rw [addWords_length _ _ _ (by simp)]
  exact hs.1

theorem signedFloor_exact (a : SignedWords) (d : List Word)
    (hlen : a.words.length=d.length) (hd : 0<value d) :
    signedValue (signedFloor a d)=(signedValue a).fdiv (value d : Int) := by
  have hmag := signedFloor_magnitude a d hlen hd
  have hs := divide_exact a.words d hlen hd
  have hrem : isZero (divide a.words d).2=true ↔ value a.words%value d=0 := by
    rw [isZero_value, hs.2.2.2]
  have hden : (value d : Int)≠0 := by omega
  have hdz : value d≠0 := by omega
  have hpos : (0 : Int)≤value d := by omega
  cases hn : a.negative with
  | false =>
    simp only [hn, Bool.false_and, Bool.toNat_false, Nat.add_zero] at hmag
    have hsig : (signedFloor a d).negative=false := hn
    rw [signedValue, hsig]
    simp only [Bool.false_eq_true, ite_false]
    rw [signedValue, hn]
    simp only [Bool.false_eq_true, ite_false]
    rw [hmag, Int.fdiv_eq_ediv_of_nonneg _ hpos]
    simp
  | true =>
    have hsig : (signedFloor a d).negative=true := hn
    rw [signedValue, hsig]
    simp only [Bool.true_eq, ite_true]
    rw [signedValue, hn]
    simp only [Bool.true_eq, ite_true]
    rw [Int.neg_fdiv, Int.fdiv_eq_ediv_of_nonneg _ hpos]
    by_cases hz : value a.words%value d=0
    · have hb := hrem.2 hz
      simp [hn, hb] at hmag
      rw [hmag]
      simp [hdz, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, hz]
    · have hb : isZero (divide a.words d).2=false := by
        cases h : isZero (divide a.words d).2
        · rfl
        · exact False.elim (hz (hrem.1 h))
      simp [hn, hb] at hmag
      rw [hmag]
      simp [hdz, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, hz] <;> ring

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.signedFloor_exact
