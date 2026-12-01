import RiscvCandidate.ProgramDivBit

/-! Safe limb addressing and exact mathematical meaning of each scanned bit. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem bitIndex_eq (state : State) (bit : Nat)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1)) :
    bitIndex state = BitVec.ofNat 64 bit := by
  simp [bitIndex, counter, BitVec.ofNat_add, BitVec.add_assoc, signExtend12]

theorem bitAddress_eq_limb (state : State) (bit : Nat)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (bounded : bit < 8192) :
    bitAddress state = limbAddress (state.getReg .x17) (bit / 32) := by
  have bitBound : bit < 2 ^ 64 := by omega
  have shifted : ((BitVec.ofNat 64 bit >>> 5) <<< 3) =
      BitVec.ofNat 64 (8 * (bit / 32)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bitBound, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    congr 1
    omega
  rw [bitAddress, bitIndex_eq state bit counter, shifted]
  simp only [limbAddress, BitVec.ofNat_add, BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm]
  rfl

theorem bitAddress_access (state : State) (digits : List Nat) (negative : Bool)
    (stored : Stores state (state.getReg .x17) negative digits)
    (slot : SlotSafe (state.getReg .x17)) (bit : Nat)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * digits.length) :
    accessValid (bitAddress state) 8 = true := by
  have room := stored.2.2.1
  have bounded : bit < 8192 := by change digits.length ≤ 256 at room; omega
  rw [bitAddress_eq_limb state bit counter bounded]
  simpa [limbAddress, wordAddress] using slotLimb_access slot (bit / 32) (by
    change bit / 32 < 256
    omega)

theorem mask31_toNat (bit : Nat) (bounded : bit < 2 ^ 64) :
    (BitVec.ofNat 64 bit &&& 31).toNat = bit % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  change bit &&& (2 ^ 5 - 1) = bit % 2 ^ 5
  exact Nat.and_two_pow_sub_one_eq_mod bit 5

theorem selectedBit_lt_two (state : State) : (selectedBit state).toNat < 2 := by
  unfold selectedBit
  rw [BitVec.toNat_and]
  change _ &&& 1 < 2
  rw [Nat.and_one_is_mod]
  omega

private theorem bit_as_remainder (value bit : Nat) :
    (Nat.testBit value bit).toNat = value / 2 ^ bit % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (value / 2 ^ bit) with h | h <;>
    simp [h, Bool.toNat]

theorem selectedBit_toNat (state : State) (digits : List Nat) (negative : Bool)
    (stored : Stores state (state.getReg .x17) negative digits) (bit : Nat)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * digits.length) :
    (selectedBit state).toNat = (Nat.testBit (limbValue digits) bit).toNat := by
  have room := stored.2.2.1
  have bounded : bit < 8192 := by change digits.length ≤ 256 at room; omega
  have indexBound : bit / 32 < digits.length := by omega
  have word := stored.2.2.2.2.2.2 ⟨bit / 32, indexBound⟩
  have digitBound := stored.2.2.2.1 _ (List.getElem_mem indexBound)
  have digitWordBound : digits[bit / 32] < 2 ^ 64 := by
    change digits[bit / 32] < 2 ^ 32 at digitBound
    omega
  unfold selectedBit
  rw [bitAddress_eq_limb state bit counter bounded, word, bitIndex_eq state bit counter,
    mask31_toNat bit (by omega), BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt digitWordBound]
  change (digits[bit / 32] >>> (bit % 32)) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    limbValue_testBit digits stored.2.2.2.1 bit inside, bit_as_remainder]

theorem scanEnd_bit_toNat (state : State) (digits : List Nat) (negative : Bool)
    (stored : Stores state (state.getReg .x17) negative digits) (bit : Nat)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * digits.length) :
    ((scanEnd state).getReg .x11).toNat =
      (Nat.testBit (limbValue digits) bit).toNat := by
  rw [scanEnd_bit]
  exact selectedBit_toNat state digits negative stored bit counter inside

end HermiteSVP.RiscvCandidate.ProgramDiv
