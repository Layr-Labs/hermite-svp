import RiscvCandidate.H64Code
import RiscvCandidate.H64Math

/-!
Word arithmetic of the packed 64-bit column loop: the packed divisor word, the Newton lift of the inverse,
the three-word accumulator step, and the column tail (quotient word, limbs, next carry).
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath

/-! ### Addresses -/

theorem dAddr_ult (a b : Nat) (ha : a ≤ 508) (hb : b ≤ 508) :
    BitVec.ult (dAddr a) (dAddr b) = decide (a < b) := by
  simp only [dAddr, wordAddress, slot281, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [decide_eq_decide]
  omega

theorem qAddr_ult (dest a b : Nat) (hd : dest < 288) (ha : a ≤ 510) (hb : b ≤ 510) :
    BitVec.ult (qAddr dest a) (qAddr dest b) = decide (a < b) := by
  unfold qAddr
  simp only [wordAddress, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  have bound : (workSlot dest).toNat + 4096 < 2 ^ 64 := by
    unfold workSlot indexedSlot Program.basisBase
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  simp only [decide_eq_decide]
  omega

theorem dAddr_add8 (x : Nat) : dAddr x + 8#64 = dAddr (x + 1) := by
  unfold dAddr; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1

theorem dAddr_add16 (x : Nat) : dAddr x + 16#64 = dAddr (x + 2) := by
  unfold dAddr; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wordAddress_add]; congr 1

theorem pAddr_add8 (x : Nat) : pAddr x + 8#64 = pAddr (x + 1) := by
  unfold pAddr; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1

theorem qpAddr_add8 (x : Nat) : qpAddr x + 8#64 = qpAddr (x + 1) := by
  unfold qpAddr; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1

theorem qpAddr_sub8 (x : Nat) : qpAddr (x + 1) + -8#64 = qpAddr x := by
  rw [← qpAddr_add8, BitVec.add_assoc, show (8#64 + -8#64 : BitVec 64) = 0#64 from by decide, BitVec.add_zero]

theorem qAddr_add8 (dest x : Nat) : qAddr dest x + 8#64 = qAddr dest (x + 1) := by
  unfold qAddr; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1

theorem qAddr_add16 (dest x : Nat) : qAddr dest x + 16#64 = qAddr dest (x + 2) := by
  unfold qAddr; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wordAddress_add]; congr 1

theorem pAddr_ne (x y : Nat) (hx : x ≤ 128) (hy : y ≤ 128) (h : x ≠ y) : pAddr x ≠ pAddr y :=
  wordAddress_ne 281 _ _ (by decide) (by omega) (by omega) (by omega)

theorem pAddr_ne_d (x k : Nat) (hx : x ≤ 255) (hk : k ≤ 128) : dAddr x ≠ pAddr k :=
  wordAddress_ne 281 _ _ (by decide) (by omega) (by omega) (by omega)

theorem pAddr_ne_slot280 (k off : Nat) (hk : k ≤ 128) (hoff : off < 4096) :
    pAddr k ≠ wordAddress (workSlot 280) off :=
  slots_ne 281 280 _ _ (by decide) (by decide) (by omega) hoff (by decide)

theorem pAddr_ne_dest (dest k x : Nat) (hd : dest < 280) (hk : k ≤ 128) (hx : 16 + 8 * x < 4096) :
    pAddr k ≠ qAddr dest x :=
  slots_ne 281 dest _ _ (by decide) (by omega) (by omega) hx (by omega)

theorem qpAddr_ne (x y : Nat) (hx : x < 382) (hy : y < 382) (h : x ≠ y) : qpAddr x ≠ qpAddr y :=
  wordAddress_ne 280 _ _ (by decide) (by omega) (by omega) (by omega)

theorem pAddr_ne_qp (x y : Nat) (hx : x < 128) (hy : y < 382) : pAddr x ≠ qpAddr y :=
  pAddr_ne_slot280 x _ (by omega) (by omega)

theorem slot280_ne_dest (dest x off : Nat) (hd : dest < 280) (hx : 16 + 8 * x < 4096) (hoff : off < 4096) :
    qAddr dest x ≠ wordAddress (workSlot 280) off :=
  slots_ne dest 280 _ _ (by omega) (by decide) hx hoff (by omega)

theorem slot280_ne_d (x off : Nat) (hx : 16 + 8 * x < 4096) (hoff : off < 4096) :
    dAddr x ≠ wordAddress (workSlot 280) off :=
  slots_ne 281 280 _ _ (by decide) (by decide) hx hoff (by decide)

/-! ### Word facts -/

theorem addc (X y : Nat) (hy : y < W) :
    BitVec.ofNat 64 X + BitVec.ofNat 64 y = BitVec.ofNat 64 (X + y) ∧
    (if BitVec.ult (BitVec.ofNat 64 X + BitVec.ofNat 64 y) (BitVec.ofNat 64 y) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 ((X % W + y) / W) ∧
    (X % W + y) / W ≤ 1 ∧ (X + y) / W = X / W + (X % W + y) / W := by
  refine ⟨by rw [BitVec.ofNat_add_ofNat], ?_, by omega, by omega⟩
  rw [BitVec.ofNat_add_ofNat]
  have hlt : BitVec.ult (BitVec.ofNat 64 (X + y)) (BitVec.ofNat 64 y) = decide (X % 2 ^ 64 + y ≥ 2 ^ 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    simp only [decide_eq_decide]
    omega
  rw [hlt]
  by_cases h : X % 2 ^ 64 + y ≥ 2 ^ 64
  · rw [decide_eq_true h, if_pos rfl, show (X % 2 ^ 64 + y) / 2 ^ 64 = 1 by omega]; rfl
  · rw [decide_eq_false h, if_neg (by simp), show (X % 2 ^ 64 + y) / 2 ^ 64 = 0 by omega]; rfl

theorem ofNat_mul' (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

theorem ofNat_modW (n : Nat) : BitVec.ofNat 64 (n % W) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem prod_hi (a b : Nat) (ha : a < W) (hb : b < W) : a * b / W ≤ W - 2 := by
  have h1 : a * b ≤ (W - 1) * (W - 1) := Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul W_pos]
  have e : (W - 1) * (W - 1) < (W - 2).succ * W := by norm_num
  exact lt_of_le_of_lt h1 e

theorem mulhu_ofNat (a b : Nat) (ha : a < W) (hb : b < W) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b / W) := by
  have hi := prod_hi a b ha hb
  apply BitVec.eq_of_toNat_eq
  rw [mulhu_toNat', BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]

/-- One step of the three-word accumulator `(x4, x15, x12)`. -/
theorem acc3 (V a b : Nat) (ha : a < W) (hb : b < W) (P T : BitVec 64)
    (hP0 : P = BitVec.ofNat 64 a * BitVec.ofNat 64 b)
    (hT0 : T = rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) +
      (if BitVec.ult (BitVec.ofNat 64 V + P) P then (1 : BitVec 64) else 0)) :
    BitVec.ofNat 64 V + P = BitVec.ofNat 64 (V + a * b) ∧
    BitVec.ofNat 64 (V / W) + T = BitVec.ofNat 64 ((V + a * b) / W) ∧
    BitVec.ofNat 64 (V / W / W) +
      (if BitVec.ult (BitVec.ofNat 64 (V / W) + T) T then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 ((V + a * b) / W / W) := by
  have hP : P = BitVec.ofNat 64 (a * b % W) := by rw [hP0, ofNat_mul', ofNat_modW]
  have hpW : a * b % W < W := Nat.mod_lt _ W_pos
  obtain ⟨s1, c1, cb1, split1⟩ := addc V (a * b % W) hpW
  set cb := (V % W + a * b % W) / W
  have hi := prod_hi a b ha hb
  have hT : T = BitVec.ofNat 64 (a * b / W + cb) := by
    rw [hT0, mulhu_ofNat a b ha hb, hP, c1, BitVec.ofNat_add_ofNat]
  have hy : a * b / W + cb < W := by omega
  have total : (V + a * b) / W = V / W + (a * b / W + cb) := by
    have e1 := Nat.mod_add_div (a * b) W
    have e : V + a * b = (V + a * b % W) + W * (a * b / W) := by omega
    rw [e, Nat.add_mul_div_left _ _ W_pos, split1]; ring
  obtain ⟨s2, c2, _, split2⟩ := addc (V / W) (a * b / W + cb) hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, s1, ← ofNat_modW (V + a * b % W), ← ofNat_modW (V + a * b)]
    congr 1; omega
  · rw [hT, s2, total]
  · rw [hT, c2, BitVec.ofNat_add_ofNat, total, split2]

/-- The packed divisor word. -/
theorem pk_value (lo hi : Nat) (G : BitVec 64) (keep : Bool) (hlo : lo < B) (hhi : hi < B)
    (hG : keep = true → G = BitVec.ofNat 64 hi) (hz : keep = false → hi = 0) :
    BitVec.ofNat 64 lo + (G &&& (0#64 - (if keep then (1 : BitVec 64) else 0))) <<< (32 : BitVec 6).toNat =
      BitVec.ofNat 64 (lo + hi * B) := by
  cases keep
  · rw [hz rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0#64 : BitVec 64) - 0 = 0#64 from rfl, BitVec.and_zero, BitVec.zero_shiftLeft, BitVec.add_zero,
      zero_mul, add_zero]
  · rw [hG rfl]; simp only [↓reduceIte]
    rw [show (0#64 : BitVec 64) - 1 = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, sh32, Nat.shiftLeft_eq]
    have hB : B = 2 ^ 32 := rfl
    rw [hB] at hlo hhi ⊢
    omega

/-- One Newton step lifts a 32-bit inverse to a 64-bit one. -/
theorem newton64 (D0 : Nat) (inv : BitVec 64) (hD : D0 < W) (h : D0 % B * inv.toNat % B = 1) :
    D0 * (inv * (0#64 - BitVec.ofNat 64 D0 * inv + 2#64)).toNat % W = 1 := by
  have hB : B = 2 ^ 32 := rfl
  set e := BitVec.ofNat 64 D0 * inv with he
  have key : BitVec.ofNat 64 D0 * (inv * (0#64 - e + 2#64)) = 1 - (e - 1) * (e - 1) := by
    rw [he, show (0#64 : BitVec 64) = 0 from rfl, show (2#64 : BitVec 64) = 2 from rfl]; ring
  have e1 : e.toNat % B = 1 := by
    rw [he, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD]
    have hdvd : B ∣ W := ⟨B, W_eq_B⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    rw [Nat.mod_mul_mod] at h; exact h
  have hsq : (e - 1) * (e - 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    have he1 : 1 ≤ e.toNat := by
      have := e1; rw [hB] at this; omega
    have ht : (e - 1).toNat = e.toNat - 1 := by
      rw [BitVec.toNat_sub]; have := e.isLt
      show (2 ^ 64 - (1 : BitVec 64).toNat + e.toNat) % 2 ^ 64 = e.toNat - 1
      rw [show (1 : BitVec 64).toNat = 1 from rfl]
      omega
    have hm : (e.toNat - 1) % B = 0 := by rw [hB] at e1 ⊢; omega
    obtain ⟨m, hm'⟩ : B ∣ e.toNat - 1 := Nat.dvd_of_mod_eq_zero hm
    rw [BitVec.toNat_mul, ht, hm']
    show B * m * (B * m) % 2 ^ 64 = 0
    rw [show B * m * (B * m) = (B * B) * (m * m) by ring, ← W_eq_B, Nat.mul_mod_right]
  rw [hsq, sub_zero] at key
  have := congrArg BitVec.toNat key
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD] at this
  rw [this]; rfl

/-! ### The column tail -/

theorem tail_arith (S r0 D0 : Nat) (G inv : BitVec 64) (hr0 : r0 < B) (hD : D0 < W)
    (hinv : D0 * inv.toNat % W = 1) (R Qv H : BitVec 64) (Rw q : Nat)
    (hR0 : R = BitVec.ofNat 64 r0 + G <<< (32 : BitVec 6).toNat)
    (hRw0 : Rw = r0 + G.toNat % B * B)
    (hq0 : q = (Rw + W - S % W) % W * inv.toNat % W)
    (hQv0 : Qv = (R - BitVec.ofNat 64 S) * inv)
    (hH0 : H = rv64_mulhu Qv (BitVec.ofNat 64 D0) + (if BitVec.ult R (BitVec.ofNat 64 S) then (1 : BitVec 64) else 0)) :
    Rw < W ∧ Qv = BitVec.ofNat 64 q ∧
    Qv <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q % B) ∧
    Qv >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q / B) ∧
    BitVec.ofNat 64 (S / W) + H = BitVec.ofNat 64 ((S + q * D0) / W) ∧
    BitVec.ofNat 64 (S / W / W) + (if BitVec.ult (BitVec.ofNat 64 (S / W) + H) H then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 ((S + q * D0) / W / W) := by
  have hB : B = 2 ^ 32 := rfl
  have hgB : G.toNat % B < B := Nat.mod_lt _ B_pos
  have hRw : Rw < W := by
    rw [hRw0, W_eq_B]; have : G.toNat % B * B ≤ (B - 1) * B := Nat.mul_le_mul_right _ (by omega)
    have : (B - 1) * B + B = B * B := by rw [hB]; norm_num
    omega
  have hR : R = BitVec.ofNat 64 Rw := by
    rw [hR0, hRw0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, sh32, Nat.shiftLeft_eq]
    rw [hB] at hr0 ⊢
    have : G.toNat * 2 ^ 32 % 2 ^ 64 = G.toNat % 2 ^ 32 * 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
    rw [this]
    omega
  have hq : q < W := by rw [hq0]; exact Nat.mod_lt _ W_pos
  have hSW : S % W < W := Nat.mod_lt _ W_pos
  have hQv : Qv = BitVec.ofNat 64 q := by
    rw [hQv0, hR, hq0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hRw, Nat.mod_mod]
    congr 2; omega
  have lo : Qv <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q % B) := by
    rw [hQv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, sh32, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq]
    rw [hB]
    have : q * 2 ^ 32 % 2 ^ 64 = q % 2 ^ 32 * 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
    rw [this]
    omega
  have hi : Qv >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (q / B) := by
    rw [hQv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, sh32, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq]
    rw [hB]; omega
  -- the next carry
  set p := q * D0 with hp
  have hpW := prod_hi q D0 hq hD
  have hult : BitVec.ult R (BitVec.ofNat 64 S) = decide (Rw < S % W) := by
    rw [hR]; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRw]
  set b := (if Rw < S % W then 1 else 0) with hb
  have hb1 : b ≤ 1 := by rw [hb]; split <;> omega
  have hH : H = BitVec.ofNat 64 (p / W + b) := by
    rw [hH0, hQv, mulhu_ofNat q D0 hq hD, hult, ← BitVec.ofNat_add_ofNat]
    congr 1
    rw [hb]; by_cases h : Rw < S % W
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have pmod : p % W = (Rw + W - S % W) % W := by
    rw [hp, hq0, Nat.mod_mul_mod, mul_assoc, Nat.mul_mod,
      show inv.toNat * D0 % W = 1 by rw [mul_comm]; exact hinv, mul_one, Nat.mod_mod, Nat.mod_mod]
  have colsum : S % W + p % W = Rw + W * b := by
    rw [pmod, hb]
    by_cases h : Rw < S % W
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have total : (S + p) / W = S / W + (p / W + b) := by
    have e1 := Nat.mod_add_div S W
    have e2 := Nat.mod_add_div p W
    have e : S + p = Rw + W * (S / W + (p / W + b)) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    rw [e, Nat.add_mul_div_left _ _ W_pos, Nat.div_eq_of_lt hRw, zero_add]
  have hy : p / W + b < W := by omega
  obtain ⟨s2, c2, _, split2⟩ := addc (S / W) (p / W + b) hy
  refine ⟨hRw, hQv, lo, hi, ?_, ?_⟩
  · rw [hH, s2, total]
  · rw [hH, c2, BitVec.ofNat_add_ofNat, total, split2]

end HermiteSVP.RiscvCandidate.ExactDiv
