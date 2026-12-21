import Submission.LimbMultiply

/-! Restoring unsigned division over fixed-capacity word buffers. -/

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

def bitWord (b : Bool) : Word := if b then 1 else 0

theorem bitWord_value (b : Bool) : (bitWord b).toNat=b.toNat := by cases b <;> rfl

theorem bit_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

def shiftWords (ws : List Word) (bit : Bool) : List Word :=
  (addWords ws ws (bitWord bit)).1

theorem shiftWords_length (ws : List Word) (bit : Bool) :
    (shiftWords ws bit).length=ws.length := addWords_length ws ws (bitWord bit) rfl

theorem shiftWords_exact (ws : List Word) (bit : Bool)
    (hfit : 2*value ws+bit.toNat < radix^ws.length) :
    value (shiftWords ws bit)=2*value ws+bit.toNat := by
  have hf : value ws+value ws+(bitWord bit).toNat < radix^ws.length := by
    rw [bitWord_value]
    omega
  simpa only [shiftWords, bitWord_value, two_mul] using
    (addWords_no_overflow ws ws (bitWord bit) rfl hf).2

theorem subtract_flag (a b : List Word) (hlen : a.length=b.length) :
    (subWords a b 0).2.toNat=0 ↔ value b≤value a := by
  constructor
  · intro h
    have he := subWords_exact a b 0 hlen
    change value (subWords a b 0).1+value b+0=value a+(subWords a b 0).2.toNat*radix^a.length at he
    rw [h] at he
    omega
  · intro h
    apply (subWords_no_borrow a b 0 hlen ?_).1
    change value b+0≤value a
    omega

def divideStep (d q r : List Word) (bit : Bool) : List Word × List Word :=
  let doubled := shiftWords r bit
  let trial := subWords doubled d 0
  let take := decide (trial.2.toNat=0)
  (shiftWords q take, if take then trial.1 else doubled)

theorem divideStep_spec (d q r : List Word) (bit : Bool)
    (hq : q.length=d.length) (hr : r.length=d.length)
    (hd : 0<value d)
    (hrem : value r<value d)
    (hfit : 2*(value d*value q+value r)+bit.toNat < radix^d.length) :
    let result := divideStep d q r bit
    result.1.length=d.length ∧ result.2.length=d.length ∧
    value result.2<value d ∧
    value d*value result.1+value result.2 =
      2*(value d*value q+value r)+bit.toNat := by
  have hb := bit_le_one bit
  have hdoublefit : 2*value r+bit.toNat < radix^r.length := by rw [hr]; omega
  have hdoubled := shiftWords_exact r bit hdoublefit
  have hlen : (shiftWords r bit).length=d.length := (shiftWords_length r bit).trans hr
  by_cases htake : value d≤2*value r+bit.toNat
  · have ht : (subWords (shiftWords r bit) d 0).2.toNat=0 := by
      apply (subtract_flag _ _ hlen).2
      rw [hdoubled]
      exact htake
    have hqfit : 2*value q+(true : Bool).toNat < radix^q.length := by
      rw [hq]
      change 2*value q+1 < radix^d.length
      nlinarith
    have hqval := shiftWords_exact q true hqfit
    have hrval := (subWords_no_borrow (shiftWords r bit) d 0 hlen (by
      change value d+0≤value (shiftWords r bit)
      rw [hdoubled]
      omega)).2
    change value (subWords (shiftWords r bit) d 0).1=value (shiftWords r bit)-(value d+0) at hrval
    rw [hdoubled] at hrval
    simp only [Nat.add_zero] at hrval
    simp only [divideStep, ht, decide_true, ite_true]
    refine ⟨(shiftWords_length q true).trans hq, (subWords_length _ _ 0 hlen).trans hlen, ?_, ?_⟩
    · rw [hrval]
      omega
    · rw [hrval, hqval]
      change value d*(2*value q+1)+(2*value r+bit.toNat-value d)=_
      have hcancel := Nat.sub_add_cancel htake
      nlinarith
  · have ht : ¬ (subWords (shiftWords r bit) d 0).2.toNat=0 := by
      intro hz
      have h := (subtract_flag _ _ hlen).1 hz
      rw [hdoubled] at h
      exact htake h
    have hqfit : 2*value q+(false : Bool).toNat < radix^q.length := by
      rw [hq]
      change 2*value q+0 < radix^d.length
      nlinarith
    have hqval := shiftWords_exact q false hqfit
    simp only [divideStep, ht, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨(shiftWords_length q false).trans hq, hlen, ?_, ?_⟩
    · rw [hdoubled]
      omega
    · rw [hdoubled, hqval]
      change value d*(2*value q+0)+(2*value r+bit.toNat)=_
      ring

/-- The number obtained by appending most-significant-first bits to a acc. -/
def bitPrefix : Nat → List Bool → Nat
  | acc, [] => acc
  | acc, bit::bits => bitPrefix (2*acc+bit.toNat) bits

theorem bitPrefix_ge (acc : Nat) (bits : List Bool) : acc≤bitPrefix acc bits := by
  induction bits generalizing acc with
  | nil => rfl
  | cons bit bits ih =>
    have h := ih (2*acc+bit.toNat)
    change acc≤bitPrefix (2*acc+bit.toNat) bits
    omega

def divideLoop (d : List Word) : List Word → List Word → List Bool → List Word × List Word
  | q, r, [] => (q, r)
  | q, r, bit::bits =>
      let next := divideStep d q r bit
      divideLoop d next.1 next.2 bits

theorem divideLoop_spec (d q r : List Word) (bits : List Bool)
    (hq : q.length=d.length) (hr : r.length=d.length)
    (hd : 0<value d) (hrem : value r<value d)
    (hfit : bitPrefix (value d*value q+value r) bits < radix^d.length) :
    let result := divideLoop d q r bits
    result.1.length=d.length ∧ result.2.length=d.length ∧
    value result.2<value d ∧
    value d*value result.1+value result.2 = bitPrefix (value d*value q+value r) bits := by
  induction bits generalizing q r with
  | nil => exact ⟨hq, hr, hrem, rfl⟩
  | cons bit bits ih =>
    have hfirst : 2*(value d*value q+value r)+bit.toNat < radix^d.length :=
      (bitPrefix_ge _ bits).trans_lt hfit
    have hs := divideStep_spec d q r bit hq hr hd hrem hfirst
    have hnext : bitPrefix (value d*value (divideStep d q r bit).1+
        value (divideStep d q r bit).2) bits < radix^d.length := by
      rw [hs.2.2.2]
      exact hfit
    have hresult := ih (divideStep d q r bit).1 (divideStep d q r bit).2
      hs.1 hs.2.1 hs.2.2.1 hnext
    simpa only [divideLoop, bitPrefix, hs.2.2.2] using hresult

def divideBits (d : List Word) (bits : List Bool) : List Word × List Word :=
  divideLoop d (List.replicate d.length 0) (List.replicate d.length 0) bits

theorem divideBits_exact (d : List Word) (bits : List Bool)
    (hd : 0<value d) (hfit : bitPrefix 0 bits < radix^d.length) :
    let result := divideBits d bits
    result.1.length=d.length ∧ result.2.length=d.length ∧
    value result.1=bitPrefix 0 bits/value d ∧ value result.2=bitPrefix 0 bits%value d := by
  have hzero : value (List.replicate d.length (0 : Word))=0 := value_zeroes _
  have hs := divideLoop_spec d (List.replicate d.length 0) (List.replicate d.length 0) bits
    (by simp) (by simp) hd (by rw [hzero]; exact hd) (by rw [hzero]; simpa using hfit)
  have hrel : value (divideBits d bits).2+value d*value (divideBits d bits).1=bitPrefix 0 bits := by
    have h := hs.2.2.2
    rw [hzero] at h
    simpa [divideBits, Nat.add_comm] using h
  have hunique := (Nat.div_mod_unique hd).2 ⟨hrel, hs.2.2.1⟩
  exact ⟨hs.1, hs.2.1, hunique.1.symm, hunique.2.symm⟩

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.divideStep_spec
#print axioms HermiteSVP.Lll.LimbArithmetic.divideBits_exact
