import RiscvCandidate.ProgramEstimateMath
import RiscvCandidate.ProgramRadixCommon

namespace HermiteSVP.RiscvCandidate

/-- If the highest divisor digit is normalized, a one-digit quotient can be
estimated from the leading dividend digits with at most two corrections. -/
theorem quotient_estimate (radix scale numerator divisor : Nat)
    (large : 2 ≤ radix) (scalePositive : 0 < scale)
    (divisorPositive : 0 < divisor)
    (normalized : radix ≤ 2 * (divisor / scale))
    (single : numerator / divisor < radix) :
    let exactQuotient := numerator / divisor
    let estimate := min (radix-1) ((numerator/scale)/(divisor/scale))
    exactQuotient ≤ estimate ∧ estimate ≤ exactQuotient + 2 := by
  let q := numerator / divisor
  let a := numerator / scale
  let b := divisor / scale
  have bPos : 0 < b := by dsimp [b]; omega
  have nLow : q * divisor ≤ numerator := by
    simpa [q, Nat.mul_comm] using Nat.mul_div_le numerator divisor
  have nHigh : numerator < (q+1) * divisor := by
    have h := (Nat.div_lt_iff_lt_mul divisorPositive).mp (show numerator/divisor < q+1 by omega)
    simpa [Nat.mul_comm] using h
  have bLow : b * scale ≤ divisor := by
    simpa [b,Nat.mul_comm] using Nat.mul_div_le divisor scale
  have bHigh : divisor < (b+1)*scale := by
    have h := (Nat.div_lt_iff_lt_mul scalePositive).mp (show divisor/scale < b+1 by omega)
    simpa [Nat.mul_comm] using h
  have aLow : a * scale ≤ numerator := by
    simpa [a,Nat.mul_comm] using Nat.mul_div_le numerator scale
  have qLower : q*b ≤ a := by
    apply (Nat.le_div_iff_mul_le scalePositive).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left q bLow).trans nLow
  have estimateLower : q ≤ a/b := (Nat.le_div_iff_mul_le bPos).mpr qLower
  change q ≤ min (radix-1) (a/b) ∧ min (radix-1) (a/b) ≤ q+2
  refine ⟨le_min (by omega) estimateLower, ?_⟩
  have estimateUpper : a/b ≤ q+2 := by
    by_contra! tooLarge
    have largeA : (q+3)*b ≤ a := (Nat.le_div_iff_mul_le bPos).mp (by omega : q+3 ≤ a/b)
    have low : ((q+3)*b)*scale ≤ numerator := (Nat.mul_le_mul_right scale largeA).trans aLow
    have high : numerator < ((q+1)*(b+1))*scale := by
      rw [Nat.mul_assoc]
      exact nHigh.trans (Nat.mul_lt_mul_of_pos_left bHigh (show 0 < q+1 from Nat.succ_pos q))
    have impossible : (q+3)*b < (q+1)*(b+1) := Nat.lt_of_mul_lt_mul_right (low.trans_lt high)
    change radix ≤ 2*b at normalized
    change q < radix at single
    nlinarith
  exact (min_le_right _ _).trans estimateUpper

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open ProgramMemory ProgramDivBody

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A clipped 64-bit division gives the same result as the mathematical
estimate, including when packing the numerator would overflow. -/
theorem clipped_prefix_of_overflow (radix n d : Nat) (radixPos : 0<radix)
    (denPos : 0<d) (denFits : d<radix) (overflow : radix*radix≤n) :
    min (radix-1) (n/d)=radix-1 := by
  apply min_eq_left
  have enough : radix≤n/d := by
    apply (Nat.le_div_iff_mul_le denPos).mpr
    exact (Nat.mul_le_mul_left radix denFits.le).trans overflow
  omega

/-- The division state before an offset holds the input minus the product of
the already-settled quotient settled. -/
def RadixInvariant (radix numerator divisor offset quotient residue : Nat) : Prop :=
  residue+quotient*divisor*radix^(offset+1)=numerator ∧ residue<divisor*radix^(offset+1)

theorem initial_radixInvariant (radix numerator divisor offset : Nat)
    (bounded : numerator<divisor*radix^(offset+1)) :
    RadixInvariant radix numerator divisor offset 0 numerator := by
  exact ⟨by simp,bounded⟩

theorem radix_window_step (radix numerator divisor offset settled residue : Nat)
    (radixPos : 0<radix) (denPos : 0<divisor)
    (state : RadixInvariant radix numerator divisor offset settled residue) :
    let scale := radix^offset
    let window := residue/scale
    let digit := window/divisor
    let next := (window%divisor)*scale+residue%scale
    digit<radix ∧ next+((settled*radix+digit)*divisor)*scale=numerator ∧ next<divisor*scale := by
  let scale := radix^offset
  let window := residue/scale
  let digit := window/divisor
  let next := (window%divisor)*scale+residue%scale
  have scalePos : 0<scale := pow_pos radixPos _
  have windowEq : window*scale+residue%scale=residue := by
    simpa [window,Nat.mul_comm] using Nat.div_add_mod residue scale
  have digitEq : digit*divisor+window%divisor=window := by
    simpa [digit,Nat.mul_comm] using Nat.div_add_mod window divisor
  have digitBound : digit<radix := by
    apply (Nat.div_lt_iff_lt_mul denPos).mpr
    apply (Nat.div_lt_iff_lt_mul scalePos).mpr
    calc
      residue < divisor*radix^(offset+1) := state.2
      _ = radix*divisor*scale := by simp [scale,pow_succ]; ac_rfl
  have update : next+digit*divisor*scale=residue := by
    calc
      next+digit*divisor*scale = (digit*divisor+window%divisor)*scale+residue%scale := by
        dsimp [next]; ring
      _ = residue := by rw [digitEq,windowEq]
  have remBound : next<divisor*scale := by
    have top : window%divisor<divisor := Nat.mod_lt _ denPos
    have bottom : residue%scale<scale := Nat.mod_lt _ scalePos
    calc
      next < (window%divisor+1)*scale := by rw [Nat.add_mul,one_mul]; dsimp [next]; omega
      _ ≤ divisor*scale := Nat.mul_le_mul_right _ (by omega)
  refine ⟨digitBound,?_,remBound⟩
  calc
    next+(settled*radix+digit)*divisor*scale =
        (next+digit*divisor*scale)+settled*divisor*radix^(offset+1) := by
      simp only [scale,pow_succ]
      ring
    _ = numerator := by rw [update]; exact state.1

theorem radix_window_done (n d q r : Nat) (positive : 0<d)
    (value : r+q*d=n) (small : r<d) : q=n/d ∧ r=n%d := by
  rw [← value,Nat.mul_comm q d,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt small,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  simp

/-- A borrowed digit and each add-back implement signed subtraction in the
same modulus. The final carry identifies the point where the remainder is valid. -/
theorem radix_repair_step (n d guess raw modulus borrow : Nat)
    (positive : 0<d) (dFits : d < modulus) (rawFits : raw < modulus)
    (borrowBit : borrow<2) (lower : n/d≤guess)
    (exactValue : raw+guess*d=n+modulus*borrow) :
    if borrow=0 then guess=n/d ∧ raw=n%d
    else
      let next := (raw+d)%modulus
      let carry := (raw+d)/modulus
      let nextBorrow := 1-carry
      0<guess ∧ carry<2 ∧ n/d≤guess-1 ∧
      next+(guess-1)*d=n+modulus*nextBorrow := by
  have qLower : n/d*d≤n := by simpa [Nat.mul_comm] using Nat.mul_div_le n d
  by_cases noBorrow : borrow=0
  · rw [if_pos noBorrow]
    have value : raw+guess*d=n := by simpa [noBorrow] using exactValue
    have product : guess*d≤n := by omega
    have aligned : guess=n/d := le_antisymm ((Nat.le_div_iff_mul_le positive).mpr product) lower
    have rem : n%d+guess*d=n := by
      simpa [aligned,Nat.mul_comm,Nat.add_comm] using Nat.div_add_mod n d
    exact ⟨aligned,by omega⟩
  · rw [if_neg noBorrow]
    have one : borrow=1 := by omega
    have nSmall : n<guess*d := by
      rw [one,mul_one] at exactValue
      omega
    have larger : n/d<guess := by
      by_contra! h
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right d h).trans qLower)) nSmall
    have carry : (raw+d)/modulus<2 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      omega
    have last := Nat.div_add_mod (raw+d) modulus
    have gEq : (guess-1)*d+d=guess*d := by
      have guessPos : 0<guess := (Nat.zero_le (n/d)).trans_lt larger
      have oneLess : guess-1+1=guess := Nat.sub_add_cancel guessPos
      calc
        (guess-1)*d+d = (guess-1+1)*d := by rw [Nat.add_mul,one_mul]
        _ = guess*d := congrArg (fun n => n*d) oneLess
    have carryEq : modulus*(1-(raw+d)/modulus)+modulus*((raw+d)/modulus)=modulus := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_one]
    dsimp
    rw [one,mul_one] at exactValue
    exact ⟨(Nat.zero_le (n/d)).trans_lt larger,carry,Nat.le_sub_of_add_le (Nat.succ_le_of_lt larger),by omega⟩

theorem borrow_zero_of_exact_quotient (n d raw modulus borrow : Nat) (fits : raw < modulus)
    (identity : raw+(n/d)*d=n+modulus*borrow) :
    borrow=0 := by
  have low : (n/d)*d≤n := by simpa [Nat.mul_comm] using Nat.mul_div_le n d
  by_contra nonzero
  have enough : modulus ≤ modulus*borrow := by
    have positive : 1≤borrow := Nat.pos_of_ne_zero nonzero
    simpa using Nat.mul_le_mul_left modulus positive
  omega

theorem add_back_carry (left right : List Nat) (high : Nat)
    (same : left.length=right.length) (leftValid : ValidLimbs left)
    (rightValid : ValidLimbs right) (highBound : high<limbBase) :
    let added := addLimbs left right 0
    let total := high+added.2
    (limbValue (left++[high])+limbValue right)/limbBase^(left.length+1)=total/limbBase := by
  let added := addLimbs left right 0
  let total := high+added.2
  let digits := added.1++[total%limbBase]
  obtain ⟨valid,len,carry,relation⟩ := addLimbs_correct left right 0 same leftValid rightValid (by decide)
  have digitSpec := add_repair_spec left right high same leftValid rightValid highBound
  have identity : limbValue digits + limbBase^(left.length+1)*(total/limbBase) =
      limbValue (left++[high])+limbValue right := by
    unfold digits
    rw [limbValue_append,limbValue_append,len,pow_succ]
    simp only [limbValue,Nat.mul_zero,Nat.add_zero]
    have summation := congrArg (fun n => limbBase^left.length*n) (Nat.mod_add_div total limbBase)
    change limbValue added.1+limbBase^left.length*added.2=limbValue left+limbValue right+0 at relation
    change limbBase^left.length*(total%limbBase+limbBase*(total/limbBase)) =
      limbBase^left.length*(high+added.2) at summation
    nlinarith
  have fits : limbValue digits<limbBase^(left.length+1) := by
    have test := limbValue_lt_pow digits digitSpec.1
    have length : digits.length=left.length+1 := digitSpec.2.1
    rwa [length] at test
  change (limbValue (left++[high])+limbValue right)/limbBase^(left.length+1)=total/limbBase
  rw [← identity,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<limbBase)),Nat.div_eq_of_lt fits,zero_add]

end HermiteSVP.RiscvCandidate.QuotientEstimate
