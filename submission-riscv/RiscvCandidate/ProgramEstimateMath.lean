import Mathlib
import RiscvCandidate.LimbAddSub
import RiscvCandidate.ProgramDivSeedMath
import RiscvCandidate.ProgramLeafShiftMath

namespace HermiteSVP.RiscvCandidate

/-- Track the left shift together with the partially normalized leading digit. -/
def normalizeStage (step : Nat) (state : Nat × Nat) : Nat × Nat :=
  if state.2 < 2^(32-step) then (state.1+step,state.2*2^step) else state

def normalizeLeadingDigit (top : Nat) : Nat × Nat :=
  normalizeStage 1 (normalizeStage 2 (normalizeStage 4 (normalizeStage 8
    (normalizeStage 16 (0,top)))))

theorem normalizeStage_width (step : Nat) (state : Nat × Nat)
    (range : 2*step ≤ 32)
    (low : 2^(32-2*step) ≤ state.2) (high : state.2 < 2^32) :
    2^(32-step) ≤ (normalizeStage step state).2 ∧
    (normalizeStage step state).2 < 2^32 ∧
    (normalizeStage step state).1 ≤ state.1+step := by
  unfold normalizeStage
  split
  · rename_i small
    have lowPower : 2^(32-2*step)*2^step = 2^(32-step) := by
      rw [← pow_add]
      congr 1
      omega
    have highPower : 2^(32-step)*2^step = 2^32 := by
      rw [← pow_add]
      congr 1
      omega
    exact ⟨by rw [← lowPower]; exact Nat.mul_le_mul_right _ low,
      by rw [← highPower]; exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _),le_rfl⟩
  · rename_i enough
    exact ⟨Nat.le_of_not_gt enough, high, by omega⟩

theorem normalizeStage_value (step : Nat) (state : Nat × Nat) (top : Nat)
    (model : state.2 = top * 2^state.1) :
    (normalizeStage step state).2 = top * 2^(normalizeStage step state).1 := by
  unfold normalizeStage
  split
  · simp only
    rw [model,pow_add,Nat.mul_assoc]
  · exact model

theorem normalizeLeadingDigit_spec (top : Nat) (positive : 0<top) (fits : top<2^32) :
    (normalizeLeadingDigit top).1≤31 ∧
    2^31 ≤ (normalizeLeadingDigit top).2 ∧
    (normalizeLeadingDigit top).2<2^32 ∧
    (normalizeLeadingDigit top).2 = top * 2^(normalizeLeadingDigit top).1 := by
  let a := normalizeStage 16 (0,top)
  let b := normalizeStage 8 a
  let c := normalizeStage 4 b
  let d := normalizeStage 2 c
  let e := normalizeStage 1 d
  have ha := normalizeStage_width 16 (0,top) (by decide) (by exact Nat.succ_le_of_lt positive) fits
  have hb := normalizeStage_width 8 a (by decide) ha.1 ha.2.1
  have hc := normalizeStage_width 4 b (by decide) hb.1 hb.2.1
  have hd := normalizeStage_width 2 c (by decide) hc.1 hc.2.1
  have he := normalizeStage_width 1 d (by decide) hd.1 hd.2.1
  have sa : a.1 ≤ 16 := ha.2.2
  have sb : b.1 ≤ a.1+8 := hb.2.2
  have sc : c.1 ≤ b.1+4 := hc.2.2
  have sd : d.1 ≤ c.1+2 := hd.2.2
  have se : e.1 ≤ d.1+1 := he.2.2
  change e.1≤31 ∧ 2^31≤e.2 ∧ e.2<2^32 ∧ e.2=top*2^e.1
  exact ⟨by omega,he.1,he.2.1,
    normalizeStage_value 1 d top (normalizeStage_value 2 c top
      (normalizeStage_value 4 b top (normalizeStage_value 8 a top
        (normalizeStage_value 16 (0,top) top (by simp)))))⟩

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate

/-- Interpret the common normalized prefix with one lowerDigit source limb. -/
theorem truncated_prefix (n lowerLimbs shift : Nat) (shiftBound : shift≤32) :
    let trailingBits := 32*lowerLimbs
    let block := n/2^trailingBits
    let above := block/2^32
    let low := block%2^32
    n/2^(trailingBits+(32-shift)) = above*2^shift + low/2^(32-shift) := by
  let t := 32*lowerLimbs
  let block := n/2^t
  let above := block/2^32
  let low := block%2^32
  let scale := 2^(32-shift)
  let factor := 2^shift
  have product : (2:Nat)^32 = factor*scale := by
    unfold factor scale
    rw [← pow_add]
    congr 1
    omega
  have split : block = (above*factor)*scale+low := by
    have division := Nat.div_add_mod block (2^32)
    change (2:Nat)^32*above+low=block at division
    rw [product] at division
    rw [← division]
    ring
  have scalePos : 0<scale := Nat.two_pow_pos _
  change n/2^(t+(32-shift))=above*factor+low/scale
  rw [pow_add,← Nat.div_div_eq_div_mul]
  change block/scale=_
  rw [split,Nat.mul_comm _ scale,Nat.mul_add_div scalePos]

/-- The leading of two prefix limbs controls whether left-normalizing their
packed value overflows a word. The lowerDigit low limb fits below the shift. -/
theorem normalized_word_fits (upper lower lowerDigit shift : Nat) (hs : shift≤32)
    (lo : lower<2^32) (partialBound : lowerDigit<2^32) :
    (2^32*upper+lower)*2^shift + lowerDigit/2^(32-shift) < 2^64 ↔
      upper < 2^(32-shift) := by
  let scale := 2^(32-shift)
  let factor := 2^shift
  have scalePos : 0<scale := Nat.two_pow_pos _
  have factorPos : 0<factor := Nat.two_pow_pos _
  have radix : scale*factor=(2:Nat)^32 := by
    unfold scale factor
    rw [← pow_add]
    congr 1
    omega
  have radixPos : (0:Nat)<2^32 := by decide
  have square : (2:Nat)^32*2^32 = 2^64 := by decide
  have carryBound : lowerDigit/scale<factor :=
    (Nat.div_lt_iff_lt_mul scalePos).mpr (by rwa [Nat.mul_comm factor scale,radix])
  change (2^32*upper+lower)*factor+lowerDigit/scale < 2^64 ↔ upper<scale
  constructor
  · intro fits
    by_contra! out
    have product := Nat.mul_le_mul_right factor (Nat.mul_le_mul_left (2^32) out)
    rw [Nat.mul_assoc,radix,square] at product
    have order : (2^32*upper)*factor ≤ (2^32*upper+lower)*factor :=
      Nat.mul_le_mul_right factor (Nat.le_add_right _ _)
    have widened := product.trans (order.trans (Nat.le_add_right _ (lowerDigit/scale)))
    exact (Nat.not_lt_of_ge widened) fits
  · intro okay
    have top : 2^32*(upper+1) ≤ 2^32*scale :=
      Nat.mul_le_mul_left (2^32) (Nat.succ_le_of_lt okay)
    rw [Nat.mul_add,Nat.mul_one] at top
    have increment : 2^32*upper+lower+1 ≤ 2^32*scale := by omega
    have scaled := Nat.mul_le_mul_right factor increment
    have capacity : (2^32*scale)*factor = 2^64 := by
      rw [Nat.mul_assoc,radix,square]
    have combined : (2^32*upper+lower)*factor + factor ≤ 2^64 := by
      calc
        _ = (2^32*upper+lower+1)*factor := by ring
        _ ≤ (2^32*scale)*factor := scaled
        _ = _ := capacity
    exact (Nat.add_lt_add_left carryBound _).trans_le combined

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate

open ProgramDiv

theorem limbValue_drop_prefix (digits : List Nat) (k : Nat) (inside : k ≤ digits.length)
    (valid : ValidLimbs digits) :
    limbValue (digits.drop k) = limbValue digits / 2^(32*k) := by
  have count : (digits.take k).length=k := by rw [List.length_take,Nat.min_eq_left inside]
  have fits : limbValue (digits.take k)<2^(32*k) := by
    have h := limbValue_lt_width (digits.take k) (fun d member => valid d (List.mem_of_mem_take member))
    simpa only [count] using h
  have split := limbValue_append (digits.take k) (digits.drop k)
  rw [List.take_append_drop,count,limbBase,← pow_mul] at split
  rw [split,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt fits,Nat.zero_add]

theorem limbValue_three_digits (digits : List Nat) (short : digits.length ≤ 3) :
    limbValue digits = digits[0]?.getD 0 + limbBase*(digits[1]?.getD 0 + limbBase*digits[2]?.getD 0) := by
  cases digits with
  | nil => simp [limbValue]
  | cons a digits =>
    cases digits with
    | nil => simp [limbValue]
    | cons b digits =>
      cases digits with
      | nil => simp [limbValue]
      | cons c digits =>
        cases digits with
        | nil => simp [limbValue]
        | cons _ _ => simp at short; omega

theorem limbValue_three_above (digits : List Nat) (k : Nat) (short : digits.length≤k+3) :
    limbValue (digits.drop k) = digits[k]?.getD 0 + limbBase*(digits[k+1]?.getD 0 + limbBase*digits[k+2]?.getD 0) := by
  rw [limbValue_three_digits _ (by rw [List.length_drop]; omega)]
  simp only [List.getElem?_drop,Nat.add_zero]

theorem optionalLimb_valid (digits : List Nat) (k : Nat) (valid : ValidLimbs digits) :
    digits[k]?.getD 0 < limbBase := by
  by_cases inside : k < digits.length
  · rw [List.getElem?_eq_getElem inside,Option.getD_some]
    exact valid _ (List.getElem_mem inside)
  · simp [List.getElem?_eq_none (by omega : digits.length ≤ k)]
    decide

theorem split_high_prefix (digits : List Nat) (k : Nat) (short : digits.length≤k+3)
    (valid : ValidLimbs digits) :
    limbValue (digits.drop k) / limbBase = digits[k+1]?.getD 0 + limbBase*digits[k+2]?.getD 0 ∧
    limbValue (digits.drop k) % limbBase = digits[k]?.getD 0 := by
  rw [limbValue_three_above digits k short]
  have pos : 0 < limbBase := by decide
  have low := optionalLimb_valid digits k valid
  constructor
  · rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt low,Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

/-- A dividend of either admitted limb count has the value of its low
divisor-width block followed by its optional high digit. -/
theorem limbValue_take_one_high (digits : List Nat) (count : Nat)
    (lower : count≤digits.length) (upper : digits.length≤count+1) :
    limbValue (digits.take count ++ [digits[count]?.getD 0]) = limbValue digits := by
  have split := limbValue_append (digits.take count) (digits.drop count)
  rw [List.take_append_drop] at split
  have short : (digits.drop count).length≤1 := by rw [List.length_drop]; omega
  have value : limbValue (digits.drop count) = digits[count]?.getD 0 := by
    have specific := limbValue_three_digits (digits.drop count) (short.trans (by decide))
    rw [List.getElem?_eq_none (by omega : (digits.drop count).length≤1),
      List.getElem?_eq_none (by omega : (digits.drop count).length≤2)] at specific
    simpa [List.getElem?_drop] using specific
  rw [limbValue_append,split,value]
  simp [limbValue]

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate

/-- A quotient below the leading divisor digit needs at most one correction. -/
theorem quotient_estimate_single_correction (scale numerator divisor : Nat)
    (scalePositive : 0 < scale) (divisorPositive : 0 < divisor)
    (small : numerator/divisor < divisor/scale) :
    let q := numerator/divisor
    let qhat := (numerator/scale)/(divisor/scale)
    q ≤ qhat ∧ qhat ≤ q+1 := by
  let q := numerator/divisor
  let a := numerator/scale
  let b := divisor/scale
  have bPos : 0<b := small.pos
  have qLow : q*divisor ≤ numerator := by
    simpa [q,Nat.mul_comm] using Nat.mul_div_le numerator divisor
  have qHigh : numerator < (q+1)*divisor := by
    simpa [q,Nat.mul_comm] using (Nat.div_lt_iff_lt_mul divisorPositive).mp
      (Nat.lt_succ_self (numerator/divisor))
  have bLow : b*scale ≤ divisor := by
    simpa [b,Nat.mul_comm] using Nat.mul_div_le divisor scale
  have bHigh : divisor < (b+1)*scale := by
    simpa [b,Nat.mul_comm] using (Nat.div_lt_iff_lt_mul scalePositive).mp
      (Nat.lt_succ_self (divisor/scale))
  have aLow : a*scale ≤ numerator := by
    simpa [a,Nat.mul_comm] using Nat.mul_div_le numerator scale
  have qhatLower : q≤a/b := by
    apply (Nat.le_div_iff_mul_le bPos).mpr
    apply (Nat.le_div_iff_mul_le scalePositive).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left q bLow).trans qLow
  refine ⟨qhatLower,?_⟩
  change a/b≤q+1
  by_contra! exceeds
  have big : (q+2)*b ≤ a := (Nat.le_div_iff_mul_le bPos).mp (by omega : q+2≤a/b)
  have low : ((q+2)*b)*scale ≤ numerator := (Nat.mul_le_mul_right _ big).trans aLow
  have high : numerator < ((q+1)*(b+1))*scale := by
    rw [Nat.mul_assoc]
    exact qHigh.trans (Nat.mul_lt_mul_of_pos_left bHigh (Nat.succ_pos q))
  have contradiction : (q+2)*b < (q+1)*(b+1) := Nat.lt_of_mul_lt_mul_right (low.trans_lt high)
  change q<b at small
  nlinarith

/-- Given an estimate at most one high, one multiplication comparison chooses
the exact quotient and remainder. -/
theorem correct_one_estimate (n d estimate : Nat) (positive : 0<d)
    (lower : n/d≤estimate) (upper : estimate≤n/d+1) :
    let q := if estimate*d≤n then estimate else estimate-1
    q=n/d ∧ n-q*d=n%d := by
  let actual := n/d
  have low : actual*d≤n := by simpa [actual,Nat.mul_comm] using Nat.mul_div_le n d
  have high : n<(actual+1)*d := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have bounds : estimate=actual ∨ estimate=actual+1 := by dsimp [actual]; omega
  have rem : n-actual*d=n%d := by
    have := Nat.div_add_mod n d
    rw [Nat.mul_comm d (n/d)] at this
    change actual*d+n%d=n at this
    omega
  rcases bounds with same | highOne
  · simp [same,low,rem,actual]
  · have tooHigh : ¬estimate*d≤n := by rw [highOne]; omega
    change (if estimate*d≤n then estimate else estimate-1) = actual ∧
      n-(if estimate*d≤n then estimate else estimate-1)*d=n%d
    rw [if_neg tooHigh,highOne,Nat.add_sub_cancel]
    exact ⟨rfl,rem⟩

/-- The optimized runtime guard always passes for the certified short quotient
cap once the leading divisor prefix has been normalized. -/
theorem normalized_prefix_fits (n d scale : Nat) (scalePos : 0<scale) (denPos : 0<d)
    (smallQ : n/d≤2^30) (normalizedLow : 2^31≤d/scale) (normalizedHigh : d/scale<2^32) :
    n/scale<2^64 ∧ (n/scale)/(d/scale)<2^31 := by
  have qLt : n/d < d/scale := by omega
  have estimate := (quotient_estimate_single_correction scale n d scalePos denPos qLt).2
  have highNum : n<(n/d+1)*d :=
    (Nat.div_lt_iff_lt_mul denPos).mp (Nat.lt_succ_self _)
  have denBound : d<2^32*scale :=
    (Nat.div_lt_iff_lt_mul scalePos).mp normalizedHigh
  have qPos : 0<n/d+1 := Nat.succ_pos _
  have widened : n<(n/d+1)*(2^32*scale) :=
    highNum.trans (Nat.mul_lt_mul_of_pos_left denBound qPos)
  rw [← Nat.mul_assoc] at widened
  have capacity : (n/d+1)*2^32 ≤ 2^64 := by omega
  refine ⟨(Nat.div_lt_iff_lt_mul scalePos).mpr
    (widened.trans_le (Nat.mul_le_mul_right scale capacity)),by omega⟩

/-- A borrowed raw difference requires one decrement and one modular addition
of the divisor. The last carry may be discarded because the corrected
remainder fits the original modulus. -/
theorem repair_scalar_difference (n d guess raw modulus borrow : Nat)
    (positive : 0<d) (dFits : d < modulus) (rawFits : raw < modulus) (borrowBit : borrow<2)
    (rawExact : raw+guess*d=n+modulus*borrow)
    (lower : n/d≤guess) (upper : guess≤n/d+1) :
    (if borrow=0 then guess else guess-1)=n/d ∧
    (if borrow=0 then raw else (raw+d)%modulus)=n%d := by
  have divEq := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n/d)] at divEq
  have remainder := Nat.mod_lt n positive
  have modulusFits := remainder.trans dFits
  by_cases zero : borrow=0
  · rw [zero,Nat.mul_zero,Nat.add_zero] at rawExact
    have available : guess*d≤n := by omega
    have exact := (correct_one_estimate n d guess positive lower upper)
    change (if guess*d≤n then guess else guess-1)=n/d ∧ _ at exact
    rw [if_pos available] at exact
    simp only [if_pos zero]
    exact ⟨exact.1,by
      have q := exact.1
      rw [q] at rawExact
      omega⟩
  · have one : borrow=1 := by omega
    rw [one,Nat.mul_one] at rawExact
    have unavailable : ¬guess*d≤n := by omega
    have exact := (correct_one_estimate n d guess positive lower upper)
    change (if guess*d≤n then guess else guess-1)=n/d ∧ _ at exact
    rw [if_neg unavailable] at exact
    have atLeastOne : 1≤guess := by
      by_contra! h
      have h0 : guess=0 := by omega
      simp [h0] at unavailable
    have next : guess=n/d+1 := by have same := exact.1; omega
    have ringEq : guess*d = (n/d)*d+d := by rw [next,Nat.add_mul,Nat.one_mul]
    rw [ringEq] at rawExact
    have restored : raw+d=modulus+n%d := by omega
    simp only [if_neg zero]
    exact ⟨exact.1,by rw [restored,Nat.add_mod_left,Nat.mod_eq_of_lt modulusFits]⟩

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate

structure ScalarSubtraction where
  digits : List Nat
  carry : Nat
  borrow : Nat

/-- Subtract a scalar multiple with separate product carry and subtraction borrow. -/
def fusedScaleSub (factor : Nat) : List Nat → List Nat → Nat → Nat → ScalarSubtraction
  | [], _, carry, borrow => ⟨[],carry,borrow⟩
  | a :: left, right, carry, borrow =>
    let product := factor*right.headD 0+carry
    let digit := subLimb a (product%limbBase) borrow
    let rest := fusedScaleSub factor left right.tail (product/limbBase) digit.2
    ⟨digit.1::rest.digits,rest.carry,rest.borrow⟩

theorem scaled_product_bounds (factor digit carry : Nat)
    (factorBound : factor<limbBase) (digitBound : digit<limbBase)
    (carryBound : carry≤factor) :
    factor*digit+carry < 2^64 ∧
    (factor*digit+carry)/limbBase ≤ factor := by
  have positive : 0<limbBase := by decide
  have upper : factor*digit+carry ≤ factor*limbBase := by
    have widened := Nat.mul_le_mul_left factor (Nat.succ_le_of_lt digitBound)
    rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at widened
    omega
  refine ⟨upper.trans_lt ?_,?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right factorBound positive).trans_le (by decide)
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    apply upper.trans_lt
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul]
    omega

theorem fusedScaleSub_spec (factor : Nat) (left right : List Nat) (carry borrow : Nat)
    (same : left.length=right.length) (leftValid : ValidLimbs left) (rightValid : ValidLimbs right)
    (factorBound : factor<limbBase) (carryBound : carry≤factor) (borrowBound : borrow<2) :
    let out := fusedScaleSub factor left right carry borrow
    ValidLimbs out.digits ∧ out.digits.length=left.length ∧ out.carry≤factor ∧ out.borrow<2 ∧
      limbValue out.digits + factor*limbValue right + carry + borrow =
        limbValue left + limbBase^left.length*(out.carry+out.borrow) := by
  induction left generalizing right carry borrow with
  | nil =>
    have empty : right=[] := List.eq_nil_of_length_eq_zero same.symm
    subst right
    simp [fusedScaleSub,ValidLimbs,limbValue,carryBound,borrowBound]
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      have aBound := leftValid a (by simp)
      have bBound := rightValid b (by simp)
      have tailLeft : ValidLimbs left := fun d h => leftValid d (by simp [h])
      have tailRight : ValidLimbs right := fun d h => rightValid d (by simp [h])
      let product := factor*b+carry
      let digit := subLimb a (product%limbBase) borrow
      have nextProduct := scaled_product_bounds factor b carry factorBound bBound carryBound
      have pos : 0<limbBase := by decide
      obtain ⟨newDigit,newBorrow,localDifference⟩ :=
        subLimb_correct a (product%limbBase) borrow aBound (Nat.mod_lt _ pos) borrowBound
      have result := ih right (product/limbBase) digit.2 (by simpa using same) tailLeft tailRight nextProduct.2 newBorrow
      let out := fusedScaleSub factor left right (product/limbBase) digit.2
      obtain ⟨valid,paid,carryDone,borrowDone,eqDone⟩ := result
      change ValidLimbs (digit.1::out.digits) ∧ (digit.1::out.digits).length=(a::left).length ∧
        out.carry≤factor ∧ out.borrow<2 ∧
        limbValue (digit.1::out.digits) + factor*limbValue (b::right) + carry+borrow =
          limbValue (a::left)+limbBase^(a::left).length*(out.carry+out.borrow)
      refine ⟨?_,by simpa only [List.length_cons] using congrArg Nat.succ paid,carryDone,borrowDone,?_⟩
      · intro d h
        rcases List.mem_cons.mp h with sameDigit | further
        · exact sameDigit ▸ newDigit
        · exact valid d further
      · simp only [limbValue,List.length_cons,pow_succ]
        have split := Nat.mod_add_div product limbBase
        have leftLocal : digit.1 + factor*b + carry + borrow =
            a + limbBase*(product/limbBase + digit.2) := by
          change digit.1 + product%limbBase + borrow = a+limbBase*digit.2 at localDifference
          calc
            _ = digit.1+product+borrow := by simp [product,Nat.add_assoc]
            _ = (digit.1+product%limbBase+borrow) + limbBase*(product/limbBase) := by omega
            _ = (a+limbBase*digit.2) + limbBase*(product/limbBase) := by rw [localDifference]
            _ = _ := by ring
        have scaled := congrArg (fun t => limbBase*t) eqDone
        change limbBase*(limbValue out.digits + factor*limbValue right + product/limbBase + digit.2) =
          limbBase*(limbValue left + limbBase^left.length*(out.carry+out.borrow)) at scaled
        nlinarith

/-- The extra high dividend digit consumes the remaining product carry. -/
theorem fused_terminal_spec (factor : Nat) (left right : List Nat) (high : Nat)
    (same : left.length=right.length) (leftValid : ValidLimbs left) (rightValid : ValidLimbs right)
    (factorBound : factor < limbBase) (highBound : high < limbBase) :
    let out := fusedScaleSub factor left right 0 0
    let last := subLimb high out.carry out.borrow
    let digits := out.digits++[last.1]
    ValidLimbs digits ∧ digits.length=left.length+1 ∧ last.2 < 2 ∧
      limbValue digits + factor*limbValue right =
        limbValue (left++[high]) + limbBase^(left.length+1)*last.2 := by
  dsimp only
  let out := fusedScaleSub factor left right 0 0
  let last := subLimb high out.carry out.borrow
  obtain ⟨valid,len,carry,borrow,relation⟩ := fusedScaleSub_spec factor left right 0 0 same
    leftValid rightValid factorBound (Nat.zero_le _) (by decide)
  change ValidLimbs out.digits at valid
  change out.digits.length=left.length at len
  change out.carry≤factor at carry
  change out.borrow<2 at borrow
  obtain ⟨lastValid,lastBorrow,terminal⟩ :=
    subLimb_correct high out.carry out.borrow highBound (carry.trans_lt factorBound) borrow
  refine ⟨?_,(by change (out.digits++[last.1]).length=left.length+1; simp [len]),lastBorrow,?_⟩
  · intro digit member
    rcases List.mem_append.mp member with lower|upper
    · exact valid digit lower
    · simp only [List.mem_singleton] at upper
      exact upper ▸ lastValid
  · change limbValue (out.digits++[last.1]) + factor*limbValue right =
      limbValue (left++[high]) + limbBase^(left.length+1)*last.2
    rw [limbValue_append,limbValue_append,len,pow_succ]
    simp only [limbValue,List.length_nil,Nat.mul_zero,Nat.add_zero]
    have mount := congrArg (fun n => limbBase^left.length*n) terminal
    change limbValue out.digits+factor*limbValue right+0+0 =
      limbValue left+limbBase^left.length*(out.carry+out.borrow) at relation
    change limbBase^left.length*(last.1+out.carry+out.borrow) =
      limbBase^left.length*(high+limbBase*last.2) at mount
    nlinarith

/-- Adding a divisor to the raw difference restores the remainder modulo
the width of the extra digit. -/
theorem add_repair_spec (left right : List Nat) (high : Nat)
    (same : left.length=right.length) (leftValid : ValidLimbs left) (rightValid : ValidLimbs right)
    (highBound : high < limbBase) :
    let out := addLimbs left right 0
    let total := high+out.2
    let repaired := out.1++[total%limbBase]
    ValidLimbs repaired ∧ repaired.length=left.length+1 ∧
      limbValue repaired = (limbValue (left++[high])+limbValue right) % limbBase^(left.length+1) := by
  dsimp only
  let out := addLimbs left right 0
  let total := high+out.2
  let repaired := out.1++[total%limbBase]
  have pos : 0<limbBase := by decide
  obtain ⟨valid,len,carry,relation⟩ := addLimbs_correct left right 0 same leftValid rightValid (by decide)
  change ValidLimbs out.1 at valid
  change out.1.length=left.length at len
  have repairedValid : ValidLimbs repaired := by
    intro d member
    rcases List.mem_append.mp member with lower | upper
    · exact valid d lower
    · simp only [List.mem_singleton] at upper
      exact upper ▸ Nat.mod_lt total pos
  have repairedLength : repaired.length=left.length+1 := by simp [repaired,len]
  refine ⟨repairedValid,repairedLength,?_⟩
  have identity : limbValue repaired + limbBase^(left.length+1)*(total/limbBase) =
      limbValue (left++[high])+limbValue right := by
    unfold repaired
    rw [limbValue_append,limbValue_append,len,pow_succ]
    simp only [limbValue,Nat.mul_zero,Nat.add_zero]
    have summation := congrArg (fun n => limbBase^left.length*n) (Nat.mod_add_div total limbBase)
    change limbValue out.1+limbBase^left.length*out.2=limbValue left+limbValue right+0 at relation
    change limbBase^left.length*(total%limbBase+limbBase*(total/limbBase)) =
      limbBase^left.length*(high+out.2) at summation
    nlinarith
  have fits : limbValue repaired<limbBase^(left.length+1) := by
    simpa only [repairedLength] using limbValue_lt_pow repaired repairedValid
  rw [← identity,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits]


open Riscv RiscvZkvm.Rv64 ProgramDivSeed

/-- The fused runtime digit splits an exact unsigned product and carry. -/
theorem scaled_product_word (factor digit carry : Nat)
    (factorBound : factor < limbBase) (digitBound : digit < limbBase)
    (carryBound : carry≤factor) :
    let p := BitVec.ofNat 64 factor * BitVec.ofNat 64 digit + BitVec.ofNat 64 carry
    p &&& 4294967295#64 = BitVec.ofNat 64 ((factor*digit+carry)%limbBase) ∧
    p >>> (32:Nat) = BitVec.ofNat 64 ((factor*digit+carry)/limbBase) := by
  let p := factor*digit+carry
  have fits : p<2^64 := (scaled_product_bounds factor digit carry factorBound digitBound carryBound).1
  have pos : 0<limbBase := by decide
  have lowFits : p%limbBase<2^64 := (Nat.mod_lt _ pos).trans (by decide : limbBase<2^64)
  have highFits : p/limbBase<2^64 := (Nat.div_le_self _ _).trans_lt fits
  dsimp only
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
  change BitVec.ofNat 64 p &&& 4294967295#64 = BitVec.ofNat 64 (p%limbBase) ∧ _
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [LeafShift.shiftWordMask,lowLimb32_toNat,wordNat fits,wordNat lowFits]
  · change (BitVec.ofNat 64 p >>> (32:Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,wordNat fits,wordNat highFits,limbBase]

end HermiteSVP.RiscvCandidate
