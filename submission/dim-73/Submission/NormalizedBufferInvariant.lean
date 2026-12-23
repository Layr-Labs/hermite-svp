import Submission.Digit32MemorySplice
import Submission.NormalizedDivisionInvariant

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace HermiteSVP.Lll.NormalizedBufferInvariant
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 Digit32MemorySplice SignedMemory LimbMemory

structure Layout (u v q : Word) (m k : Nat) : Prop where
  mPositive : 0 < m
  kPositive : 0 < k
  uFits : u.toNat+8*(m+k) ≤ 2^64
  vFits : v.toNat+8*m ≤ 2^64
  qFits : q.toNat+8*k ≤ 2^64
  uv : ∀ i < m+k, ∀ j < m, atOffset u i ≠ atOffset v j
  qu : ∀ i < k, ∀ j < m+k, atOffset q i ≠ atOffset u j
  qv : ∀ i < k, ∀ j < m, atOffset q i ≠ atOffset v j

structure Header (s : State) (u v q : Word) (m remaining : Nat) : Prop where
  divisor : s.getReg .x19 = v
  quotient : s.getReg .x21 = q
  dimension : s.getReg .x22 = BitVec.ofNat 64 m
  mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)
  top : s.getReg .x27 = s.getMem (atOffset v (m-1))
  next : 2 ≤ m → s.getReg .x28 = s.getMem (atOffset v (m-2))
  normalized : base/2 ≤ (s.getReg .x27).toNat
  counter : 0 < remaining → s.getReg .x23 = BitVec.ofNat 64 (remaining-1)
  window : 0 < remaining → s.getReg .x24 = atOffset u (remaining-1)

structure Invariant (s : State) (u v q : Word) (m k remaining originalN originalV : Nat) : Prop where
  header : Header s u v q m remaining
  remaining_le : remaining ≤ k
  uDigits : Digits (s.readWords u (m+k))
  vDigits : Digits (s.readWords v m)
  qDigits : Digits (s.readWords q k)
  divisorValue : value (s.readWords v m) = originalV
  aligned : base^remaining ∣ value (s.readWords q k)
  arithmetic : NormalizedDivisionInvariant.Invariant base originalV originalN remaining
    (value (s.readWords q k)) (value (s.readWords u (m+k)))

theorem Invariant.initial {s : State} {u v q : Word} {m k : Nat}
    (header : Header s u v q m k)
    (uDigits : Digits (s.readWords u (m+k))) (vDigits : Digits (s.readWords v m))
    (qDigits : Digits (s.readWords q k)) (qZero : value (s.readWords q k) = 0)
    (bound : value (s.readWords u (m+k)) < value (s.readWords v m)*base^k) :
    Invariant s u v q m k k (value (s.readWords u (m+k))) (value (s.readWords v m)) := by
  refine ⟨header,le_rfl,uDigits,vDigits,qDigits,rfl,?_,?_,bound⟩
  · rw [qZero];exact dvd_zero _
  · rw [qZero,Nat.zero_mul,Nat.zero_add]

theorem offset_nat (address : Word) (count i : Nat)
    (fits : address.toNat+8*count ≤ 2^64) (inside : i < count) :
    (atOffset address i).toNat = address.toNat+8*i := by
  have indexFit : 8*i < 2^64 := by omega
  have fit : address.toNat+8*i < 2^64 := by omega
  rw [atOffset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt indexFit,Nat.mod_eq_of_lt fit]

theorem Layout.window {u v q : Word} {m k : Nat} (layout : Layout u v q m k)
    (j : Nat) (inside : j < k) : NormalizedRoundMemory.Layout (atOffset u j) v (atOffset q j) m := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [offset_nat u (m+k) j layout.uFits (by have positive := layout.mPositive;omega)]
    have fits := layout.uFits
    omega
  · intro i hi h hh
    change atOffset (atOffset u j) i ≠ atOffset v h
    rw [offset_add]
    exact layout.uv (j+i) (by omega) h hh
  · intro i hi
    change atOffset q j ≠ atOffset (atOffset u j) i
    rw [offset_add]
    exact layout.qu j inside (j+i) (by omega)
  · exact layout.qv j inside

theorem digits_of_mem (s : State) (address : Word) (count : Nat)
    (digits : ∀ i < count, Digit (s.getMem (atOffset address i))) : Digits (s.readWords address count) := by
  induction count generalizing address with
  | zero => simp [MachineState.readWords,Digits]
  | succ count ih =>
    rw [MachineState.readWords_succ]
    have head : Digit (s.getMem address) := by simpa [atOffset] using digits 0 (by omega)
    have tail : Digits (s.readWords (address+8) count) := by
      apply ih
      intro i hi
      have h := digits (i+1) (by omega)
      simpa only [atOffset,Digit32Loop.address_next] using h
    intro w member
    rcases List.mem_cons.mp member with same|member
    · subst w;exact head
    · exact tail w member

theorem digits_window (s : State) (address : Word) (count start width : Nat)
    (inside : start+width ≤ count) (digits : Digits (s.readWords address count)) :
    Digits (s.readWords (atOffset address start) width) := by
  apply digits_of_mem
  intro i hi
  rw [offset_add]
  exact NormalizedPrefixInputMemory.digit_mem s address count (start+i) (by omega) digits

theorem digits_splice (s t : State) (address : Word) (count start width : Nat)
    (inside : start+width ≤ count) (digits : Digits (s.readWords address count))
    (window : Digits (t.readWords (atOffset address start) width))
    (outside : Outside s t address count start width) : Digits (t.readWords address count) := by
  apply digits_of_mem
  intro i hi
  by_cases below : i < start
  · rw [outside i hi (Or.inl below)]
    exact NormalizedPrefixInputMemory.digit_mem s address count i hi digits
  by_cases above : start+width ≤ i
  · rw [outside i hi (Or.inr above)]
    exact NormalizedPrefixInputMemory.digit_mem s address count i hi digits
  have index : i = start+(i-start) := by omega
  rw [index,← offset_add]
  exact NormalizedPrefixInputMemory.digit_mem t (atOffset address start) width (i-start) (by omega) window

theorem Invariant.high_zero {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (current : Invariant s u v q m k (j+1) originalN originalV) :
    value (s.readWords u (m+k)) < base^(j+(m+1)) := by
  have divisorBound := value_bound _ current.vDigits
  rw [LimbMemory.readWords_length,current.divisorValue] at divisorBound
  calc
    value (s.readWords u (m+k)) < originalV*base^(j+1) := current.arithmetic.residual_lt
    _ < base^m*base^(j+1) := Nat.mul_lt_mul_of_pos_right divisorBound (pow_pos (by decide) _)
    _ = _ := by rw [← pow_add];congr 1;omega

theorem Header.quotientAddress {s : State} {u v q : Word} {m j : Nat}
    (header : Header s u v q m (j+1)) : NormalizedRound.quotientAddress s = atOffset q j := by
  rw [NormalizedRound.quotientAddress,header.counter (by omega),header.quotient,Nat.add_sub_cancel,
    BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 j*BitVec.ofNat 64 8+q = atOffset q j
  rw [← BitVec.ofNat_mul,Nat.mul_comm j 8,BitVec.add_comm]
  rfl

theorem Invariant.input {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    NormalizedPrefix.Input s (NormalizedPrefixInputMemory.numerator s m)
      (NormalizedPrefixInputMemory.denominator s m) m := by
  have inside : j < k := by have h := current.remaining_le;omega
  have windowReg : s.getReg .x24 = atOffset u j := by simpa using current.header.window (by omega)
  have numeratorEq : NormalizedPrefixInputMemory.numerator s m = value (s.readWords u (m+k))/base^j := by
    rw [NormalizedPrefixInputMemory.numerator,windowReg]
    exact window_div s u (m+k) j (m+1) (by omega) current.uDigits current.high_zero
  have denominatorEq : NormalizedPrefixInputMemory.denominator s m = originalV := by
    rw [NormalizedPrefixInputMemory.denominator,current.header.divisor,current.divisorValue]
  apply NormalizedPrefixInputMemory.from_memory s m layout.mPositive current.header.dimension
  · rw [windowReg]
    exact (layout.window j inside).nowrap
  · exact current.header.mask
  · rw [windowReg]
    exact digits_window s u (m+k) j (m+1) (by omega) current.uDigits
  · rw [current.header.divisor];exact current.vDigits
  · rw [current.header.divisor];exact current.header.top
  · intro two;rw [current.header.divisor];exact current.header.next two
  · exact current.header.normalized
  · rw [numeratorEq,denominatorEq]
    exact NormalizedDivisionInvariant.window_lt base originalV (value (s.readWords u (m+k))) j
      (by decide) current.arithmetic.residual_lt

theorem Invariant.quotient_zero {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (current : Invariant s u v q m k (j+1) originalN originalV) :
    s.getMem (atOffset q j) = 0 := by
  have inside : j < k := by have bound := current.remaining_le;omega
  apply BitVec.eq_of_toNat_eq
  have index := NormalizedPrefixInputMemory.digit_at s q k j inside current.qDigits
  have aligned := (NormalizedDivisionInvariant.quotient_digit base (value (s.readWords q k)) 0 j
    (by decide) current.aligned (by decide)).2
  simp only [Nat.zero_mul,Nat.add_zero] at aligned
  exact index.trans aligned

/-- A complete buffer step needs only the exact current-window result and
the frame supplied by the machine round. -/
theorem Invariant.step_of_window {s t : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV)
    (header : Header t u v q m j)
    (uOutside : Outside s t u (m+k) j (m+1)) (qOutside : Outside s t q k j 1)
    (vSame : t.readWords v m = s.readWords v m)
    (windowDigits : Digits (t.readWords (atOffset u j) (m+1)))
    (quotientDigit : Digit (t.getMem (atOffset q j)))
    (windowValue : value (t.readWords (atOffset u j) (m+1)) =
      (value (s.readWords u (m+k))/base^j)%originalV)
    (quotientValue : (t.getMem (atOffset q j)).toNat =
      (value (s.readWords u (m+k))/base^j)/originalV) :
    Invariant t u v q m k j originalN originalV := by
  have inside : j < k := by have bound := current.remaining_le;omega
  have extent : j+(m+1) ≤ m+k := by omega
  have input := current.input layout
  have divisorPositive : 0 < originalV := by
    have positive := input.vPositive
    rwa [NormalizedPrefixInputMemory.denominator,current.header.divisor,current.divisorValue] at positive
  have newU := replace_window s t u (m+k) j (m+1) extent current.uDigits current.high_zero uOutside
  have newQ := replace_zero_digit s t q k j inside qOutside current.quotient_zero
  have oneDigit : Digits (t.readWords (atOffset q j) 1) := by
    apply digits_of_mem
    intro i hi
    have zero : i = 0 := by omega
    simpa only [zero,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using quotientDigit
  have correction := NormalizedDivisionInvariant.step_of_divmod base originalV originalN j
    (value (s.readWords q k)) (value (s.readWords u (m+k))) (t.getMem (atOffset q j)).toNat
    (value (t.readWords (atOffset u j) (m+1))) (by decide) divisorPositive current.arithmetic
    (by rw [windowValue,quotientValue];exact (by simpa only [Nat.mul_comm] using
      (Nat.div_add_mod (value (s.readWords u (m+k))/base^j) originalV).symm))
    (by rw [windowValue];exact Nat.mod_lt _ divisorPositive)
  have alignment := (NormalizedDivisionInvariant.quotient_digit base (value (s.readWords q k))
    (t.getMem (atOffset q j)).toNat j (by decide) current.aligned quotientDigit).1
  refine ⟨header,by omega,digits_splice s t u (m+k) j (m+1) extent current.uDigits windowDigits uOutside,
    ?_,digits_splice s t q k j 1 (by omega) current.qDigits oneDigit qOutside,?_,?_,?_⟩
  · rw [vSame];exact current.vDigits
  · rw [vSame];exact current.divisorValue
  · rw [newQ]
    simpa only [Nat.mul_comm] using alignment
  · rw [newU,newQ]
    simpa only [Nat.mul_comm] using correction.2

theorem Invariant.complete {s : State} {u v q : Word} {m k originalN originalV : Nat}
    (current : Invariant s u v q m k 0 originalN originalV) :
    value (s.readWords q k) = originalN/originalV ∧
      value (s.readWords u (m+k)) = originalN%originalV := by
  have positive : 0 < originalV := by
    have bound := current.arithmetic.residual_lt
    simp only [pow_zero,Nat.mul_one] at bound
    omega
  exact NormalizedDivisionInvariant.invariant_zero base originalV originalN _ _ positive current.arithmetic

end HermiteSVP.Lll.NormalizedBufferInvariant
