import RiscvCandidate.ProgramMulProduct
import RiscvCandidate.ProgramNormalize

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

/-- Read the finite digit array already written by the machine. This is used
only in the proof's postcondition; the program still computes every digit. -/
def memoryDigits (state : State) (base : BitVec 64) (count : Nat) : List Nat :=
  List.ofFn (fun i : Fin count => (state.getMem (limbAddress base i.val)).toNat)

theorem memoryDigits_length (state : State) (base : BitVec 64) (count : Nat) :
    (memoryDigits state base count).length = count := by simp [memoryDigits]

theorem memoryDigits_get (state : State) (base : BitVec 64) (count i : Nat)
    (inside : i < count) :
    (memoryDigits state base count)[i]'(by rw [memoryDigits_length]; exact inside) =
      (state.getMem (limbAddress base i)).toNat := by
  simp [memoryDigits]

theorem memoryDigits_valid (state : State) (base : BitVec 64) (count : Nat)
    (digits : ∀ i < count, (state.getMem (limbAddress base i)).toNat < limbBase) :
    ValidLimbs (memoryDigits state base count) := by
  intro value member
  obtain ⟨i, inside, equal⟩ := List.getElem_of_mem member
  rw [memoryDigits_length] at inside
  rw [← equal, memoryDigits_get state base count i inside]
  exact digits i inside

theorem limbMemoryValue_list (state : State) (pointer : BitVec 64) (digits : List Nat)
    (stored : ∀ i : Fin digits.length,
      (state.getMem (pointer + BitVec.ofNat 64 (8 * i.val))).toNat = digits[i.val]) :
    limbMemoryValue state pointer digits.length = limbValue digits := by
  induction digits generalizing pointer with
  | nil => rfl
  | cons digit digits ih =>
    have first := stored ⟨0, by simp⟩
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at first
    have rest : ∀ i : Fin digits.length,
        (state.getMem (pointer + 8 + BitVec.ofNat 64 (8 * i.val))).toNat = digits[i.val] := by
      intro i
      rw [limbAddress_next]
      exact stored ⟨i.val + 1, by simp⟩
    rw [List.length_cons, limbMemoryValue, first, ih (pointer + 8) rest]
    rfl

theorem memoryDigits_value (state : State) (base : BitVec 64) (count : Nat) :
    limbValue (memoryDigits state base count) =
      limbMemoryValue state (wordAddress base 16) count := by
  have represented := limbMemoryValue_list state (wordAddress base 16)
    (memoryDigits state base count) (by
      intro i
      have inside : i.val < count := by simpa only [memoryDigits_length] using i.isLt
      rw [wordAddress_add, memoryDigits_get state base count i.val inside]
      rfl)
  simpa only [memoryDigits_length] using represented.symm

theorem memoryDigits_raw (state : State) (base : BitVec 64) (count : Nat) (negative : Bool)
    (sign : state.getMem base = if negative then 1 else 0)
    (length : state.getMem (base + 8) = BitVec.ofNat 64 count)
    (bounded : count ≤ Program.limbCapacity)
    (digits : ∀ i < count, (state.getMem (limbAddress base i)).toNat < limbBase) :
    ProgramNormalize.RawStores state base negative (memoryDigits state base count) := by
  refine ⟨sign, ?_, ?_, memoryDigits_valid state base count digits, ?_⟩
  · simpa only [memoryDigits_length] using length
  · simpa only [memoryDigits_length] using bounded
  · intro i
    have inside : i.val < count := by simpa only [memoryDigits_length] using i.isLt
    rw [memoryDigits_get state base count i.val inside, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem stored_digit_nat {state : State} {base : BitVec 64} {negative : Bool}
    {digits : List Nat} (stored : Stores state base negative digits) (i : Fin digits.length) :
    (state.getMem (limbAddress base i.val)).toNat = digits[i.val] := by
  have bound := stored.2.2.2.1 digits[i.val] (List.getElem_mem i.isLt)
  rw [stored.2.2.2.2.2.2 i, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have baseBound : limbBase < 2^64 := by decide
  omega

theorem stored_digit_bound {state : State} {base : BitVec 64} {negative : Bool}
    {digits : List Nat} (stored : Stores state base negative digits) (i : Nat)
    (inside : i < digits.length) :
    (state.getMem (limbAddress base i)).toNat < limbBase := by
  rw [stored_digit_nat stored ⟨i, inside⟩]
  exact stored.2.2.2.1 digits[i] (List.getElem_mem inside)

theorem stored_memory_value {state : State} {base : BitVec 64} {negative : Bool}
    {digits : List Nat} (stored : Stores state base negative digits) :
    limbMemoryValue state (wordAddress base 16) digits.length = limbValue digits := by
  apply limbMemoryValue_list
  intro i
  rw [wordAddress_add]
  exact stored_digit_nat stored i

theorem stored_frame {start finish : State} {base : BitVec 64} {negative : Bool}
    {digits : List Nat} (stored : Stores start base negative digits)
    (memory : ∀ offset < Program.integerBytes,
      finish.getMem (wordAddress base offset) = start.getMem (wordAddress base offset)) :
    Stores finish base negative digits := by
  obtain ⟨sign, length, bounded, valid, empty, last, cells⟩ := stored
  refine ⟨?_, ?_, bounded, valid, empty, last, ?_⟩
  · have same := memory 0 (by decide)
    have same' : finish.getMem base = start.getMem base := by simpa [wordAddress] using same
    exact same'.trans sign
  · exact (memory 8 (by decide)).trans length
  · intro i
    exact (memory (16 + 8 * i.val) (by
      change 16 + 8 * i.val < 4096
      change digits.length ≤ 256 at bounded
      have := i.isLt
      omega)).trans (cells i)

theorem sign_word_xor (left right : Bool) :
    ((if left then 1 else 0) : BitVec 64) ^^^ (if right then 1 else 0) =
      if Bool.xor left right then 1 else 0 := by
  cases left <;> cases right <;> decide

theorem signed_product (leftSign rightSign : Bool) (leftDigits rightDigits output : List Nat)
    (magnitude : limbValue output = limbValue leftDigits * limbValue rightDigits) :
    signedLimbValue (Bool.xor leftSign rightSign) output =
      signedLimbValue leftSign leftDigits * signedLimbValue rightSign rightDigits := by
  cases leftSign <;> cases rightSign <;>
    simp [signedLimbValue, magnitude, Nat.cast_mul]

end HermiteSVP.RiscvCandidate.ProgramMul
