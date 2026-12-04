import RiscvCandidate.FwMainB

/-!
Wide fused later-row path, main part C: arithmetic glue for the core (signs, exact division, odd part).
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem sv_comb (s1 s2 : Bool) (P Q : Nat) :
    sv s1 P + sv s2 Q = svi s1 ((P : Int) + (if (s1 != s2) then -1 else 1) * (Q : Int)) := by
  cases s1 <;> cases s2 <;> simp [sv, svi] <;> ring

theorem svi_div (s : Bool) (Z D : Int) (h : D ∣ Z) : svi s Z / D = svi s (Z / D) := by
  cases s <;> simp [svi, Int.neg_ediv_of_dvd h]

theorem svi_dvd (s : Bool) (Z D : Int) (h : D ∣ svi s Z) : D ∣ Z := by
  cases s <;> simp only [svi] at h ⊢ <;> simp_all [Int.dvd_neg]

theorem svi_natAbs (s : Bool) (z : Int) : (svi s z).natAbs = z.natAbs := by
  cases s <;> simp [svi]

theorem w280_lit (j : Nat) : wordAddress (workSlot 280) j = BitVec.ofNat 64 (2195456 + j) := by
  unfold wordAddress; rw [ST_lit, BitVec.ofNat_add_ofNat]

theorem lit_ne_lit (i j : Nat) (hi : i < 4096) (hj : j < 4096) (h : i ≠ j) :
    BitVec.ofNat 64 (2195456 + i) ≠ BitVec.ofNat 64 (2195456 + j) := by
  intro e; have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- An address outside slot 280 differs from every stash literal. -/
theorem out280 (x : BitVec 64) (h : ∀ off < 4096, x ≠ wordAddress (workSlot 280) off) (j : Nat) (hj : j < 4096)
    (y : BitVec 64) (hy : BitVec.ofNat 64 (2195456 + j) = y) : x ≠ y := by
  rw [← hy, ← w280_lit]; exact h j hj

theorem den_read (s : State) (jw : Nat) (hjw : jw ≤ 1) :
    s.getMem (2195456#64 + BitVec.ofNat 64 (8 * jw) + 112#64) =
        (if jw = 0 then s.getMem 2195568#64 else s.getMem 2195576#64) ∧
      s.getMem (2195456#64 + BitVec.ofNat 64 (8 * jw) + 120#64) =
        (if jw = 0 then s.getMem 2195576#64 else s.getMem 2195584#64) := by
  rcases (by omega : jw = 0 ∨ jw = 1) with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem odd_parts (W0 W1 Z : BitVec 64) (hZ : Z = 0#64) (jw sh : Nat) (hjw : jw ≤ 1) (hsh : sh < 64)
    (a b : BitVec 64) (ha : a = if jw = 0 then W0 else W1) (hb : b = if jw = 0 then W1 else Z) :
    w2v ((a >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
        ((b <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - sh)).toNat % 64)))
      (b >>> ((BitVec.ofNat 64 sh).toNat % 64)) = w2v W0 W1 / 2 ^ (64 * jw + sh) := by
  rw [or_window_bv a b sh hsh]
  unfold w2v
  have e : (BitVec.ofNat 64 sh).toNat % 64 = sh := by rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  have h0 := W0.isLt; have h1 := W1.isLt
  rcases (by omega : jw = 0 ∨ jw = 1) with rfl | rfl
  · rw [ha, hb]; simp only [↓reduceIte, Nat.mod_mod]
    simp only [Nat.mul_zero, Nat.zero_add]
    set X := W0.toNat + W1.toNat * 2 ^ 64
    have hx : X / 2 ^ sh / 2 ^ 64 = W1.toNat / 2 ^ sh := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      congr 1; simp only [X]; omega
    rw [← hx]; exact Nat.mod_add_div' _ _
  · rw [ha, hb, if_neg (by decide), if_neg (by decide), hZ]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
    have hl : W1.toNat / 2 ^ sh < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) h1
    have d64 : (W0.toNat + W1.toNat * 2 ^ 64) / 2 ^ 64 = W1.toNat := by
      rw [Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hl, pow_add, ← Nat.div_div_eq_div_mul, d64]

end HermiteSVP.RiscvCandidate.Fw
