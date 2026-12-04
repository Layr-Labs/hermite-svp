import RiscvCandidate.FwRoutine

/-!
Wide fused later-row path, main part A: helper facts for the operand loads, signs and divisor cache.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem lit_ne0 (P : Nat) (hP : P < 288) (h280 : P ≠ 280) (j : Nat) (hj : j < 4096)
    (x : BitVec 64) (hx : wordAddress (workSlot 280) j = x) : workSlot P ≠ x := by
  have := Fz.lit_ne P hP h280 0 j (by norm_num) hj x hx
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- Three masked words of a stored integer of at most six limbs. -/
theorem w3v_of (s : State) (P : BitVec 64) (neg : Bool) (L : List Nat) (st : Stores s P neg L) (hL : L.length ≤ 6)
    (w0 w1 w2 : BitVec 64) (h0 : w0 = BitVec.ofNat 64 (L.getD 0 0 + L.getD 1 0 * 2 ^ 32))
    (h1 : w1 = BitVec.ofNat 64 (L.getD 2 0 + L.getD 3 0 * 2 ^ 32))
    (h2 : w2 = BitVec.ofNat 64 (L.getD 4 0 + L.getD 5 0 * 2 ^ 32)) : w3v w0 w1 w2 = limbValue L := by
  have b0 := limb_lt s P neg L st 0; have b1 := limb_lt s P neg L st 1; have b2 := limb_lt s P neg L st 2
  have b3 := limb_lt s P neg L st 3; have b4 := limb_lt s P neg L st 4; have b5 := limb_lt s P neg L st 5
  subst h0 h1 h2; unfold w3v; rw [lv6 L hL]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring

theorem w2v_of (s : State) (P : BitVec 64) (neg : Bool) (L : List Nat) (st : Stores s P neg L) (hL : L.length ≤ 4)
    (w0 w1 : BitVec 64) (h0 : w0 = BitVec.ofNat 64 (L.getD 0 0 + L.getD 1 0 * 2 ^ 32))
    (h1 : w1 = BitVec.ofNat 64 (L.getD 2 0 + L.getD 3 0 * 2 ^ 32)) : w2v w0 w1 = limbValue L := by
  have b0 := limb_lt s P neg L st 0; have b1 := limb_lt s P neg L st 1; have b2 := limb_lt s P neg L st 2
  have b3 := limb_lt s P neg L st 3
  have e4 : L.getD 4 0 = 0 := List.getD_eq_default _ _ (by omega)
  have e5 : L.getD 5 0 = 0 := List.getD_eq_default _ _ (by omega)
  subst h0 h1; unfold w2v; rw [lv6 L (by omega), e4, e5]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring

theorem pack1_bits (a b c d : Bool) :
    (((if a then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0)) |||
      ((((if c then (1 : BitVec 64) else 0) ^^^ (if d then (1 : BitVec 64) else 0)) ^^^
        ((if a then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) &&&
      signExtend12 2 = (if ((a ^^ b) != (c ^^ d)) then 2#64 else 0#64) ∧
    (((if a then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0)) |||
      ((((if c then (1 : BitVec 64) else 0) ^^^ (if d then (1 : BitVec 64) else 0)) ^^^
        ((if a then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) &&&
      signExtend12 1 = signWordOf (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem pack2_bits (e b c a : Bool) :
    (((if e then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0)) |||
      (((((if c then (1 : BitVec 64) else 0) ^^^ (if a then (1 : BitVec 64) else 0)) ^^^ signExtend12 1) ^^^
        ((if e then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) &&&
      signExtend12 2 = (if ((e ^^ b) != !(c ^^ a)) then 2#64 else 0#64) ∧
    (((if e then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0)) |||
      (((((if c then (1 : BitVec 64) else 0) ^^^ (if a then (1 : BitVec 64) else 0)) ^^^ signExtend12 1) ^^^
        ((if e then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) &&&
      signExtend12 1 = signWordOf (e ^^ b) := by
  cases e <;> cases b <;> cases c <;> cases a <;> decide

theorem shift_word4 (a t : Nat) (ha : a ≤ 3) (ht : t < 32) :
    BitVec.ofNat 64 t + (wordAddress (workSlot 273) (16 + 8 * a) - 2166784#64 + signExtend12 (BitVec.ofInt 12 (-16))) <<<
      (2 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a + t) := by
  have e : ∀ c : Nat, c ≤ 3 → (wordAddress (workSlot 273) (16 + 8 * c) - 2166784#64 +
      signExtend12 (BitVec.ofInt 12 (-16))) <<< (2 : BitVec 6).toNat = BitVec.ofNat 64 (32 * c) := by
    intro c hc; interval_cases c <;> decide
  rw [e a ha]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem t_bits (t : Nat) (ht : t < 128) :
    (BitVec.ofNat 64 t >>> (6 : BitVec 6).toNat) <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * (t / 64)) ∧
    BitVec.ofNat 64 t &&& signExtend12 63 = BitVec.ofNat 64 (t % 64) ∧
    (BitVec.ofNat 64 t &&& signExtend12 63) ^^^ signExtend12 63 = BitVec.ofNat 64 (63 - t % 64) := by
  have s63 : signExtend12 (63 : BitVec 12) = 63#64 := by decide
  have a63 : BitVec.ofNat 64 t &&& 63#64 = BitVec.ofNat 64 (t % 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨?_, by rw [s63, a63], by rw [s63, a63, xor63_word _ (by omega)]⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  show t % 2 ^ 64 / 2 ^ 6 * 2 ^ 3 % 2 ^ 64 = 8 * (t / 64) % 2 ^ 64
  omega

/-- Cache facts for a prepared divisor of at most four limbs. -/
theorem prep_wide (s : State) (dd : List Nat) (st : Stores s (workSlot 273) false dd)
    (pd : ExactDiv.PreparedDigits s 273 dd) (h4 : dd.length ≤ 4) :
    ∃ a t, a ≤ 3 ∧ t < 32 ∧ a < dd.length ∧ s.getMem (ExactDiv.cAddr 4088) = BitVec.ofNat 64 t ∧
      s.getMem (ExactDiv.cAddr 4080) = wordAddress (workSlot 273) (16 + 8 * a) ∧
      2 ^ (32 * a + t) ∣ limbValue dd ∧ limbValue dd / 2 ^ (32 * a + t) % 2 = 1 ∧
      limbValue dd / 2 ^ (32 * a + t) % 2 ^ 64 * (s.getMem ExactDiv.inv64Addr).toNat % 2 ^ 64 = 1 := by
  have dvalid := st.2.2.2.1
  obtain ⟨a, haD, hlow, hwne, _, c1, c2, _, _, _, c6, _⟩ := pd
  set w := dd.getD a 0 with hwdef
  have hwB : w < 2 ^ 32 := by rw [hwdef, ← ExactDiv.limbValue_digit dd dvalid a]; exact Nat.mod_lt _ B_pos
  have hw0 : 0 < w := Nat.pos_of_ne_zero hwne
  obtain ⟨ht, _, _, _⟩ := ExactDiv.ctzAll_spec w hw0 hwB
  set t := (ExactDiv.ctzAll w).2
  obtain ⟨sdvd, sodd⟩ := ExactDiv.divisor_odd_part dd dvalid a hlow w hwdef.symm hw0
  have pair0 : pairF (ExactDiv.shiftedDigit (fun k => dd.getD k 0) dd.length a t) 0 =
      limbValue dd / 2 ^ (32 * a + t) % 2 ^ 64 := by
    have := ExactDiv.shifted_arrVal dd dvalid a t 2 ht
    simp only [arrVal, pow_zero, pow_one, mul_one, zero_add] at this
    unfold pairF; rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, this, ExactDiv.B_val]; norm_num
  refine ⟨a, t, by omega, ht, haD, c1, c2, sdvd, sodd, ?_⟩
  rw [← pair0]; exact c6

end HermiteSVP.RiscvCandidate.Fw
