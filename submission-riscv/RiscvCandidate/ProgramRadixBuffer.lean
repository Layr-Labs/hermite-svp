import RiscvCandidate.ProgramRadixWindowMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open ProgramMemory ProgramDivBody

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem radix_buffer_low (digits : List Nat) (offset : Nat)
    (inside : offset≤digits.length) (valid : ValidLimbs digits) :
    limbValue (digits.take offset)=limbValue digits%limbBase^offset := by
  have keep : digits.take offset ++ digits.drop offset=digits := List.take_append_drop _ _
  have len : (digits.take offset).length=offset := by simp [Nat.min_eq_left inside]
  have low : ValidLimbs (digits.take offset) := fun x h => valid x (List.mem_of_mem_take h)
  have less : limbValue (digits.take offset)<limbBase^offset := by
    simpa only [len] using limbValue_lt_pow (digits.take offset) low
  have sum := limbValue_append (digits.take offset) (digits.drop offset)
  rw [keep,len] at sum
  rw [sum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]

theorem radix_trim (digits : List Nat) (width : Nat) (inside : width≤digits.length)
    (valid : ValidLimbs digits) (small : limbValue digits<limbBase^width) :
    limbValue (digits.take width)=limbValue digits := by
  rw [radix_buffer_low digits width inside valid,Nat.mod_eq_of_lt small]

theorem radix_buffer_initial (numerator divisor : List Nat)
    (nValid : ValidLimbs numerator) (nLong : divisor.length≤numerator.length)
    (positive : 0<divisor.length) (canonical : divisor≠[] → divisor.getLast!≠0) :
    limbValue numerator<limbValue divisor*limbBase^(numerator.length-divisor.length+1) := by
  have minD : limbBase^(divisor.length-1)≤limbValue divisor :=
    LimbCapacity.high_power_le_value divisor (by intro h; simp [h] at positive) canonical
  calc
    limbValue numerator < limbBase^numerator.length := limbValue_lt_pow _ nValid
    _ = limbBase^(divisor.length-1)*limbBase^(numerator.length-divisor.length+1) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ limbValue divisor*limbBase^(numerator.length-divisor.length+1) :=
      Nat.mul_le_mul_right _ minD

theorem radix_replace_value (before after : List Nat) (offset width : Nat)
    (beforeRoom : offset≤before.length) (afterRoom : width≤after.length)
    (beforeValid : ValidLimbs before) (afterValid : ValidLimbs after)
    (small : limbValue after<limbBase^width) :
    limbValue (before.take offset++after.take width)=
      limbValue after*limbBase^offset+limbValue before%limbBase^offset := by
  rw [limbValue_append,List.length_take,Nat.min_eq_left beforeRoom,
    radix_trim after width afterRoom afterValid small,radix_buffer_low before offset beforeRoom beforeValid]
  ring

end HermiteSVP.RiscvCandidate.RadixDivision
