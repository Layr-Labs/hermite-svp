import RiscvCandidate.ProgramEstimateCommon
import RiscvCandidate.ProgramEstimateMath

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift)

theorem prefix_digits_value (digits : List Nat) (k shift : Nat)
    (inside : k≤digits.length) (short : digits.length≤k+3)
    (smallShift : shift≤32) (valid : ValidLimbs digits) :
    limbValue digits/2^(32*k+(32-shift)) =
      (limbBase*digits[k+2]?.getD 0+digits[k+1]?.getD 0)*2^shift +
        digits[k]?.getD 0/2^(32-shift) := by
  have prefixValue := truncated_prefix (limbValue digits) k shift smallShift
  dsimp only at prefixValue
  rw [← limbValue_drop_prefix digits k inside valid] at prefixValue
  have fields := split_high_prefix digits k short valid
  change limbValue digits/2^(32*k+(32-shift)) =
    (limbValue (digits.drop k)/limbBase)*2^shift +
      (limbValue (digits.drop k)%limbBase)/2^(32-shift) at prefixValue
  rw [fields.1,fields.2,Nat.add_comm (digits[k+1]?.getD 0)] at prefixValue
  exact prefixValue

theorem canonical_top_positive (digits : List Nat) (nonempty : digits ≠ [])
    (canonical : digits ≠ [] → digits.getLast! ≠ 0) :
    0 < digits[digits.length-1]?.getD 0 := by
  have top := canonical nonempty
  rw [List.getLast!_eq_getLast?_getD,List.getLast?_eq_getElem?] at top
  exact Nat.pos_of_ne_zero top

/-- The normalized leading digit and the high part of its successor fit
in the 32-bit divisor prefixValue. -/
theorem normalized_divisor_digit_bounds (top below : Nat) (positive : 0<top)
    (topFits : top<2^32) (belowFits : below<2^32) :
    let s := (normalizeLeadingDigit top).1
    let normalized := (normalizeLeadingDigit top).2
    2^31≤normalized+below/2^(32-s) ∧ normalized+below/2^(32-s)<2^32 := by
  let s := (normalizeLeadingDigit top).1
  let normalized := (normalizeLeadingDigit top).2
  have model := normalizeLeadingDigit_spec top positive topFits
  have stride : s≤32 := model.1.trans (by decide)
  have value : normalized = top*2^s := model.2.2.2
  have fit : normalized<2^32 := model.2.2.1
  have low : 2^31≤normalized := model.2.1
  have baseEq : (2:Nat)^32=2^s*2^(32-s) := by
    rw [← pow_add]
    congr 1
    omega
  have room : top<2^(32-s) := by
    rw [value,baseEq,Nat.mul_comm (2^s)] at fit
    exact Nat.lt_of_mul_lt_mul_right fit
  have space : normalized+2^s≤2^32 := by
    rw [value,← Nat.succ_mul,baseEq,Nat.mul_comm (2^s)]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt room)
  have partialFit : below/2^(32-s)<2^s :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [← baseEq])
  exact ⟨low.trans (Nat.le_add_right _ _),(Nat.add_lt_add_left partialFit _).trans_le space⟩

theorem word_neq_of_nat {a b : Nat} (ha : a<2^64) (hb : b<2^64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b ↔ a≠b := by
  constructor
  · intro different eq
    exact different (congrArg (BitVec.ofNat 64) eq)
  · intro different eq
    have test := congrArg BitVec.toNat eq
    rw [wordNat ha,wordNat hb] at test
    exact different test

theorem read_present_digit (s : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores s base negative digits) (i : Nat) (inside : i<digits.length) :
    s.getMem (limbAddress base i)=BitVec.ofNat 64 (digits[i]?.getD 0) := by
  simpa only [List.getElem?_eq_getElem inside,Option.getD_some] using stored.2.2.2.2.2.2 ⟨i,inside⟩

theorem read_copy_at_start (s : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores s base negative digits) :
    DigitsFrom s base 0 digits := by
  intro i inside
  simpa only [Nat.zero_add] using read_present_digit s base negative digits stored i inside

theorem read_prefix_at_start (s : State) (base : Word) (negative : Bool) (digits : List Nat)
    (stored : Stores s base negative digits) (size : Nat) :
    DigitsFrom s base 0 (digits.take size) := by
  intro i inside
  have length : i<digits.length := by rw [List.length_take] at inside; omega
  have bound : i<size := by rw [List.length_take] at inside; omega
  simpa only [Nat.zero_add,List.getElem?_take,if_pos bound] using
    read_present_digit s base negative digits stored i length

end HermiteSVP.RiscvCandidate.QuotientEstimate
