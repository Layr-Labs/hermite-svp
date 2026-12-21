import Submission.Digit32Normalization

/-! Arithmetic of one normalized-division window.  The array operations here
are the same digit recurrences refined by the counted machine loops. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace HermiteSVP.Lll.NormalizedWindowArithmetic
open RiscvZkvm.Rv64
open Digit32

/-- The outgoing low-array carry is precisely the unsigned top-digit borrow. -/
theorem borrow_iff (scale lowU top lowOut carry divisor q : Nat)
    (scalePositive : 0 < scale) (outSmall : lowOut < scale)
    (equation : lowOut+q*divisor = lowU+scale*carry) :
    top < carry ↔ lowU+scale*top < q*divisor := by
  constructor
  · intro borrowed
    have product := Nat.mul_le_mul_left scale (show top+1 ≤ carry by omega)
    nlinarith
  · intro negative
    by_contra notBorrowed
    have product := Nat.mul_le_mul_left scale (Nat.le_of_not_gt notBorrowed)
    nlinarith

/-- The masked high digit and the low array represent the full subtraction
modulo the `m+1`-digit window.  The added modulus makes Nat subtraction exact. -/
theorem masked_modulo (radix scale lowU top lowOut carry divisor q masked : Nat)
    (radixPositive : 0 < radix) (scalePositive : 0 < scale)
    (outSmall : lowOut < scale) (maskedSmall : masked < radix)
    (equation : lowOut+q*divisor = lowU+scale*carry)
    (topEquation : masked+carry = top+radix*(if top < carry then 1 else 0)) :
    lowOut+scale*masked =
      (lowU+scale*top+scale*radix-q*divisor)%(scale*radix) := by
  have resultSmall : lowOut+scale*masked < scale*radix := by
    have product := Nat.mul_le_mul_left scale (show masked+1 ≤ radix by omega)
    nlinarith
  by_cases negative : top < carry
  · rw [if_pos negative] at topEquation
    have combined : lowOut+scale*masked+q*divisor = lowU+scale*top+scale*radix := by
      nlinarith
    have subtraction : lowU+scale*top+scale*radix-q*divisor = lowOut+scale*masked := by
      omega
    rw [subtraction,Nat.mod_eq_of_lt resultSmall]
  · rw [if_neg negative] at topEquation
    have combined : lowOut+scale*masked+q*divisor = lowU+scale*top := by nlinarith
    have subtraction : lowU+scale*top+scale*radix-q*divisor =
        lowOut+scale*masked+scale*radix := by omega
    rw [subtraction,Nat.add_mod_right,Nat.mod_eq_of_lt resultSmall]

/-- With a quotient estimate at most one too large, a nonnegative subtraction
already has the true quotient and a zero top digit. -/
theorem nonnegative (scale lowU top lowOut carry divisor q : Nat)
    (scalePositive : 0 < scale) (divisorPositive : 0 < divisor)
    (divisorSmall : divisor < scale) (outSmall : lowOut < scale)
    (equation : lowOut+q*divisor = lowU+scale*carry)
    (estimate : (lowU+scale*top)/divisor ≤ q ∧ q ≤ (lowU+scale*top)/divisor+1)
    (noBorrow : carry ≤ top) :
    q = (lowU+scale*top)/divisor ∧ carry = top ∧ lowOut = (lowU+scale*top)%divisor := by
  have notNegative : ¬lowU+scale*top < q*divisor := by
    rw [← borrow_iff scale lowU top lowOut carry divisor q scalePositive outSmall equation]
    omega
  have corrected := KnuthDivision.single_addback_quotient (lowU+scale*top) divisor q
    divisorPositive estimate
  rw [if_neg notNegative] at corrected
  have decomposition := Nat.div_add_mod (lowU+scale*top) divisor
  have remainderSmall := (Nat.mod_lt (lowU+scale*top) divisorPositive).trans divisorSmall
  have topEqual : carry = top := by
    by_contra different
    have product := Nat.mul_le_mul_left scale (show carry+1 ≤ top by omega)
    nlinarith
  refine ⟨corrected,topEqual,?_⟩
  nlinarith

/-- A negative estimate differs by exactly one quotient unit.  The low
array plus one divisor is one radix-scale carry and the true remainder. -/
theorem negative (scale lowU top lowOut carry divisor q : Nat)
    (scalePositive : 0 < scale) (divisorPositive : 0 < divisor)
    (divisorSmall : divisor < scale) (outSmall : lowOut < scale)
    (equation : lowOut+q*divisor = lowU+scale*carry)
    (estimate : (lowU+scale*top)/divisor ≤ q ∧ q ≤ (lowU+scale*top)/divisor+1)
    (borrowed : top < carry) :
    q = (lowU+scale*top)/divisor+1 ∧ carry = top+1 ∧
      lowOut+divisor = scale+(lowU+scale*top)%divisor := by
  have isNegative := (borrow_iff scale lowU top lowOut carry divisor q
    scalePositive outSmall equation).mp borrowed
  have productLower := Nat.div_mul_le_self (lowU+scale*top) divisor
  have qEqual : q = (lowU+scale*top)/divisor+1 := by
    by_contra different
    have qSame : q = (lowU+scale*top)/divisor := by omega
    nlinarith
  have decomposition := Nat.div_add_mod (lowU+scale*top) divisor
  have remainderSmall := Nat.mod_lt (lowU+scale*top) divisorPositive
  have carryEqual : carry = top+1 := by
    by_contra different
    have product := Nat.mul_le_mul_left scale (show top+2 ≤ carry by omega)
    nlinarith
  refine ⟨qEqual,carryEqual,?_⟩
  nlinarith

theorem addback (scale lowOut divisor remainder addOut carry : Nat)
    (scalePositive : 0 < scale) (remainderSmall : remainder < scale)
    (outSmall : addOut < scale) (before : lowOut+divisor = scale+remainder)
    (equation : addOut+scale*carry = lowOut+divisor) :
    carry = 1 ∧ addOut = remainder := by
  have nonzero : 0 < carry := by
    by_contra zero
    have same : carry = 0 := by omega
    rw [same] at equation
    omega
  have atMost : carry ≤ 1 := by
    by_contra large
    have product := Nat.mul_le_mul_left scale (show 2 ≤ carry by omega)
    nlinarith
  have carryEqual : carry = 1 := by omega
  exact ⟨carryEqual,by rw [carryEqual] at equation;omega⟩

def window (us : List Word) (top : Word) : Nat := value us+base^us.length*top.toNat

theorem top_subtract (top carry : Word) (ht : Digit top) (hc : Digit carry) :
    (low (top-carry)).toNat+carry.toNat =
      top.toNat+base*(if top.toNat < carry.toNat then 1 else 0) := by
  simpa only [borrow_toNat] using low_sub_exact top carry ht hc

theorem top_add_one (top : Word) (maximum : top.toNat = base-1) :
    low (top+1) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [low_toNat,BitVec.toNat_add,maximum]
  norm_num [base]

theorem top_add_safe (top carry : Word) (ht : Digit top) (hc : carry.toNat ≤ 1) :
    top.toNat+carry.toNat ≤ base ∧ top.toNat+carry.toNat < 2^64 ∧
      (top+carry).toNat = top.toNat+carry.toNat ∧ Digit (low (top+carry)) := by
  have bounded : top.toNat+carry.toNat ≤ base := by have small := ht;unfold Digit at small;omega
  have fits : top.toNat+carry.toNat < 2^64 := bounded.trans_lt (by decide)
  refine ⟨bounded,fits,?_,low_digit _⟩
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt fits]

theorem decrement_toNat (q : Word) (positive : 0 < q.toNat) :
    (q-1).toNat = q.toNat-1 := by
  have equation := WordArithmetic.sub_exact q 1
  rw [borrow_toNat] at equation
  have notLess : ¬q.toNat < (1:Word).toNat := by simpa using Nat.not_lt.mpr positive
  rw [if_neg notLess] at equation
  have oneNat : (1:Word).toNat = 1 := rfl
  rw [oneNat,zero_mul,add_zero] at equation
  omega

/-- List-level multiply-subtract, including its outgoing carry and the exact
masked `m+1`-digit subtraction.  This has no machine execution premises. -/
theorem mulSub_window (q top : Word) (us vs : List Word)
    (sameLength : us.length = vs.length) (hq : Digit q) (ht : Digit top)
    (hu : Digits us) (hv : Digits vs) :
    let result := mulSubDigits q us vs 0
    result.1.length = us.length ∧ Digits result.1 ∧ result.2.toNat ≤ q.toNat ∧
      (top.toNat < result.2.toNat ↔ window us top < q.toNat*value vs) ∧
      value result.1+base^us.length*(low (top-result.2)).toNat =
        (window us top+base^(us.length+1)-q.toNat*value vs)%base^(us.length+1) := by
  dsimp only
  have spec := mulSubDigits_spec q us vs 0 sameLength hq hu hv (by simp)
  have zeroNat : (0:Word).toNat = 0 := rfl
  have equation := spec.2.2.2
  rw [zeroNat,Nat.add_zero] at equation
  have scalePositive : 0 < base^us.length := pow_pos (by decide) _
  have outSmall : value (mulSubDigits q us vs 0).1 < base^us.length := by
    simpa only [spec.1] using value_bound _ spec.2.1
  have carryDigit : Digit (mulSubDigits q us vs 0).2 := spec.2.2.1.trans_lt hq
  refine ⟨spec.1,spec.2.1,spec.2.2.1,?_,?_⟩
  · exact borrow_iff _ _ _ _ _ _ _ scalePositive outSmall equation
  · simpa only [window,pow_succ] using
      masked_modulo base (base^us.length) (value us) top.toNat
        (value (mulSubDigits q us vs 0).1) (mulSubDigits q us vs 0).2.toNat
        (value vs) q.toNat (low (top-(mulSubDigits q us vs 0).2)).toNat
        (by decide) scalePositive outSmall (low_digit _) equation (top_subtract _ _ ht carryDigit)

theorem mulSub_nonnegative (q top : Word) (us vs : List Word)
    (sameLength : us.length = vs.length) (hq : Digit q) (ht : Digit top)
    (hu : Digits us) (hv : Digits vs) (divisorPositive : 0 < value vs)
    (estimate : window us top/value vs ≤ q.toNat ∧ q.toNat ≤ window us top/value vs+1)
    (noBorrow : (mulSubDigits q us vs 0).2.toNat ≤ top.toNat) :
    q.toNat = window us top/value vs ∧
      (mulSubDigits q us vs 0).2.toNat = top.toNat ∧
      value (mulSubDigits q us vs 0).1 = window us top%value vs ∧
      low (top-(mulSubDigits q us vs 0).2) = 0 := by
  have spec := mulSubDigits_spec q us vs 0 sameLength hq hu hv (by simp)
  have equation := spec.2.2.2
  norm_num only [BitVec.toNat_ofNat,Nat.reduceMod,Nat.add_zero] at equation
  have outSmall : value (mulSubDigits q us vs 0).1 < base^us.length := by
    simpa only [spec.1] using value_bound _ spec.2.1
  have divisorSmall : value vs < base^us.length := by simpa only [sameLength] using value_bound vs hv
  have result := nonnegative (base^us.length) (value us) top.toNat
    (value (mulSubDigits q us vs 0).1) (mulSubDigits q us vs 0).2.toNat (value vs) q.toNat
    (pow_pos (by decide) _) divisorPositive divisorSmall outSmall equation estimate noBorrow
  refine ⟨result.1,result.2.1,result.2.2,?_⟩
  have carryEqual : (mulSubDigits q us vs 0).2 = top := BitVec.eq_of_toNat_eq result.2.1
  rw [carryEqual,BitVec.sub_self]
  rfl

theorem mulSub_negative (q top : Word) (us vs : List Word)
    (sameLength : us.length = vs.length) (hq : Digit q) (ht : Digit top)
    (hu : Digits us) (hv : Digits vs) (divisorPositive : 0 < value vs)
    (estimate : window us top/value vs ≤ q.toNat ∧ q.toNat ≤ window us top/value vs+1)
    (borrowed : top.toNat < (mulSubDigits q us vs 0).2.toNat) :
    let sub := mulSubDigits q us vs 0
    let added := addBackDigits sub.1 vs 0
    q.toNat = window us top/value vs+1 ∧ (q-1).toNat = window us top/value vs ∧
      sub.2.toNat = top.toNat+1 ∧ (low (top-sub.2)).toNat = base-1 ∧
      added.1.length = us.length ∧ Digits added.1 ∧ added.2 = 1 ∧
      value added.1 = window us top%value vs ∧ low (low (top-sub.2)+added.2) = 0 := by
  dsimp only
  have spec := mulSubDigits_spec q us vs 0 sameLength hq hu hv (by simp)
  have equation := spec.2.2.2
  norm_num only [BitVec.toNat_ofNat,Nat.reduceMod,Nat.add_zero] at equation
  have outSmall : value (mulSubDigits q us vs 0).1 < base^us.length := by
    simpa only [spec.1] using value_bound _ spec.2.1
  have divisorSmall : value vs < base^us.length := by simpa only [sameLength] using value_bound vs hv
  have result := negative (base^us.length) (value us) top.toNat
    (value (mulSubDigits q us vs 0).1) (mulSubDigits q us vs 0).2.toNat (value vs) q.toNat
    (pow_pos (by decide) _) divisorPositive divisorSmall outSmall equation estimate borrowed
  have carryDigit : Digit (mulSubDigits q us vs 0).2 := spec.2.2.1.trans_lt hq
  have maskedEquation := top_subtract top (mulSubDigits q us vs 0).2 ht carryDigit
  rw [if_pos borrowed] at maskedEquation
  have maximum : (low (top-(mulSubDigits q us vs 0).2)).toNat = base-1 := by
    rw [result.2.1] at maskedEquation
    omega
  have added := addBackDigits_spec (mulSubDigits q us vs 0).1 vs 0
    (spec.1.trans sameLength) spec.2.1 hv (by simp)
  have addedEquation := added.2.2.2
  norm_num only [BitVec.toNat_ofNat,Nat.reduceMod,Nat.add_zero] at addedEquation
  rw [spec.1] at addedEquation
  have addedSmall : value (addBackDigits (mulSubDigits q us vs 0).1 vs 0).1 < base^us.length := by
    simpa only [added.1,spec.1] using value_bound _ added.2.1
  have addedResult := addback (base^us.length) (value (mulSubDigits q us vs 0).1)
    (value vs) (window us top%value vs) (value (addBackDigits (mulSubDigits q us vs 0).1 vs 0).1)
    (addBackDigits (mulSubDigits q us vs 0).1 vs 0).2.toNat (pow_pos (by decide) _)
    ((Nat.mod_lt _ divisorPositive).trans divisorSmall) addedSmall result.2.2 addedEquation
  have carryOne : (addBackDigits (mulSubDigits q us vs 0).1 vs 0).2 = 1 :=
    BitVec.eq_of_toNat_eq addedResult.1
  have positive : 0 < q.toNat := by omega
  refine ⟨result.1,?_,result.2.1,maximum,added.1.trans spec.1,added.2.1,carryOne,addedResult.2,?_⟩
  · rw [decrement_toNat q positive,result.1,Nat.add_sub_cancel]
    rfl
  · rw [carryOne]
    exact top_add_one _ maximum

/-- Word-level arithmetic reference for one complete window. -/
def correctedWindow (q top : Word) (us vs : List Word) : Word×List Word×Word :=
  let sub := mulSubDigits q us vs 0
  let masked := low (top-sub.2)
  if top.toNat < sub.2.toNat then
    let added := addBackDigits sub.1 vs 0
    (q-1,added.1,low (masked+added.2))
  else (q,sub.1,masked)

theorem correctedWindow_exact (q top : Word) (us vs : List Word)
    (sameLength : us.length = vs.length) (hq : Digit q) (ht : Digit top)
    (hu : Digits us) (hv : Digits vs) (divisorPositive : 0 < value vs)
    (estimate : window us top/value vs ≤ q.toNat ∧ q.toNat ≤ window us top/value vs+1) :
    let result := correctedWindow q top us vs
    Digit result.1 ∧ result.2.1.length = us.length ∧ Digits result.2.1 ∧
      result.2.2 = 0 ∧ result.1.toNat = window us top/value vs ∧
      value result.2.1 = window us top%value vs := by
  dsimp only [correctedWindow]
  split
  · rename_i borrowed
    have result := mulSub_negative q top us vs sameLength hq ht hu hv divisorPositive estimate borrowed
    dsimp only at result ⊢
    refine ⟨?_,result.2.2.2.2.1,result.2.2.2.2.2.1,result.2.2.2.2.2.2.2.2,
      result.2.1,result.2.2.2.2.2.2.2.1⟩
    unfold Digit
    rw [result.2.1]
    exact estimate.1.trans_lt hq
  · rename_i notBorrowed
    have result := mulSub_nonnegative q top us vs sameLength hq ht hu hv divisorPositive estimate
      (Nat.le_of_not_gt notBorrowed)
    have spec := mulSubDigits_spec q us vs 0 sameLength hq hu hv (by simp)
    exact ⟨hq,spec.1,spec.2.1,result.2.2.2,result.1,result.2.2.1⟩

end HermiteSVP.Lll.NormalizedWindowArithmetic
