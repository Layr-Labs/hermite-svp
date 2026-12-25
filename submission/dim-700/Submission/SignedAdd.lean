import Submission.SignedLimb

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

def signedNegate (a : SignedWords) : SignedWords := ⟨!a.negative, a.words⟩

theorem signedNegate_exact (a : SignedWords) : signedValue (signedNegate a)= -signedValue a := by
  rcases a with ⟨s, words⟩
  cases s <;> simp [signedValue, signedNegate]

def signedAdd (a b : SignedWords) : SignedWords :=
  if a.negative==b.negative then
    ⟨a.negative, (addWords a.words b.words 0).1⟩
  else
    let trial := subWords a.words b.words 0
    if trial.2.toNat=0 then ⟨a.negative, trial.1⟩
    else ⟨b.negative, (subWords b.words a.words 0).1⟩

theorem signedAdd_length (a b : SignedWords) (hlen : a.words.length=b.words.length) :
    (signedAdd a b).words.length=a.words.length := by
  unfold signedAdd
  split
  · exact addWords_length _ _ 0 hlen
  · dsimp only
    split
    · exact subWords_length _ _ 0 hlen
    · exact (subWords_length _ _ 0 hlen.symm).trans hlen.symm

theorem signedAdd_exact (a b : SignedWords) (hlen : a.words.length=b.words.length)
    (hfit : value a.words+value b.words<radix^a.words.length) :
    signedValue (signedAdd a b)=signedValue a+signedValue b := by
  rcases a with ⟨an, aw⟩
  rcases b with ⟨bn, bw⟩
  have hsum : value (addWords aw bw 0).1=value aw+value bw := by
    have h := (addWords_no_overflow aw bw 0 hlen (by simpa using hfit)).2
    simpa using h
  have hflag := subtract_flag aw bw hlen
  have hsub (hle : value bw≤value aw) : value (subWords aw bw 0).1=value aw-value bw := by
    have h := (subWords_no_borrow aw bw 0 hlen (by simpa using hle)).2
    simpa using h
  have hreverse (hle : value aw≤value bw) : value (subWords bw aw 0).1=value bw-value aw := by
    have h := (subWords_no_borrow bw aw 0 hlen.symm (by simpa using hle)).2
    simpa using h
  cases an <;> cases bn
  · change (value (addWords aw bw 0).1 : Int)=(value aw : Int)+(value bw : Int)
    rw [hsum]
    simp
  · by_cases hle : value bw≤value aw
    · have hz := hflag.2 hle
      change signedValue (if (subWords aw bw 0).2.toNat=0 then
        ⟨false, (subWords aw bw 0).1⟩ else ⟨true, (subWords bw aw 0).1⟩) =
        (value aw : Int)+ -(value bw : Int)
      rw [ite_eq_left hz]
      change (value (subWords aw bw 0).1 : Int)=(value aw : Int)+ -(value bw : Int)
      rw [hsub hle, Int.natCast_sub hle]
      ring
    · have hn : ¬(subWords aw bw 0).2.toNat=0 := fun h => hle (hflag.1 h)
      have hr : value aw≤value bw := by omega
      change signedValue (if (subWords aw bw 0).2.toNat=0 then
        ⟨false, (subWords aw bw 0).1⟩ else ⟨true, (subWords bw aw 0).1⟩) =
        (value aw : Int)+ -(value bw : Int)
      rw [ite_eq_right hn]
      change -(value (subWords bw aw 0).1 : Int)=(value aw : Int)+ -(value bw : Int)
      rw [hreverse hr, Int.natCast_sub hr]
      ring
  · by_cases hle : value bw≤value aw
    · have hz := hflag.2 hle
      change signedValue (if (subWords aw bw 0).2.toNat=0 then
        ⟨true, (subWords aw bw 0).1⟩ else ⟨false, (subWords bw aw 0).1⟩) =
        -(value aw : Int)+(value bw : Int)
      rw [ite_eq_left hz]
      change -(value (subWords aw bw 0).1 : Int)= -(value aw : Int)+(value bw : Int)
      rw [hsub hle, Int.natCast_sub hle]
      ring
    · have hn : ¬(subWords aw bw 0).2.toNat=0 := fun h => hle (hflag.1 h)
      have hr : value aw≤value bw := by omega
      change signedValue (if (subWords aw bw 0).2.toNat=0 then
        ⟨true, (subWords aw bw 0).1⟩ else ⟨false, (subWords bw aw 0).1⟩) =
        -(value aw : Int)+(value bw : Int)
      rw [ite_eq_right hn]
      change (value (subWords bw aw 0).1 : Int)= -(value aw : Int)+(value bw : Int)
      rw [hreverse hr, Int.natCast_sub hr]
      ring
  · change -(value (addWords aw bw 0).1 : Int)= -(value aw : Int)+ -(value bw : Int)
    rw [hsum]
    simp only [Nat.cast_add]
    ring

def signedSub (a b : SignedWords) : SignedWords := signedAdd a (signedNegate b)

theorem signedSub_exact (a b : SignedWords) (hlen : a.words.length=b.words.length)
    (hfit : value a.words+value b.words<radix^a.words.length) :
    signedValue (signedSub a b)=signedValue a-signedValue b := by
  rw [signedSub, signedAdd_exact a (signedNegate b) hlen hfit, signedNegate_exact]
  rfl

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.signedAdd_exact
#print axioms HermiteSVP.Lll.LimbArithmetic.signedSub_exact
