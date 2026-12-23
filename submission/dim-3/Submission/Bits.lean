import Submission.Greedy

/-!
# Bridge between machine words and integers

Every working register of the greedy loop holds `BitVec.ofInt 64 v` for a
mathematical integer `v`. Addition and multiplication commute with `BitVec.ofInt`
unconditionally, so the loop's arithmetic needs no side conditions. Bounds are
needed only where the machine *compares* (`BLT`, `BGE`, `BEQ`) or *divides*
(`DIVU`, `REMU`, and those only on the loop counter).
-/

namespace HermiteSVP.GreedyBits

/-- `BitVec.ofInt` is subtraction-preserving. -/
theorem ofInt_sub (x y : Int) :
    BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

/-- Values in the working range round-trip through `toInt`. -/
theorem toInt_ofInt {a : Int} (lo : -2 ^ 62 ≤ a) (hi : a < 2 ^ 62) :
    (BitVec.ofInt 64 a).toInt = a :=
  BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- Signed comparison of in-range values is comparison of the integers. -/
theorem sle_bridge {a b : Int} (la : -2 ^ 62 ≤ a) (ha : a < 2 ^ 62)
    (lb : -2 ^ 62 ≤ b) (hb : b < 2 ^ 62) :
    BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a ≤ b) := by
  simp [BitVec.sle, toInt_ofInt la ha, toInt_ofInt lb hb]

theorem slt_bridge {a b : Int} (la : -2 ^ 62 ≤ a) (ha : a < 2 ^ 62)
    (lb : -2 ^ 62 ≤ b) (hb : b < 2 ^ 62) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  simp [BitVec.slt, toInt_ofInt la ha, toInt_ofInt lb hb]

/-- Equality of in-range values. -/
theorem ofInt_inj {a b : Int} (la : -2 ^ 62 ≤ a) (ha : a < 2 ^ 62)
    (lb : -2 ^ 62 ≤ b) (hb : b < 2 ^ 62) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [toInt_ofInt la ha, toInt_ofInt lb hb] at this
  · exact congrArg _

/-- Nonnegative integers are natural-number words. -/
theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  simp

/-- Unsigned division of in-range words is division of naturals. -/
theorem udiv_bridge {U D : Nat} (hU : U < 2 ^ 63) (hD : D < 2 ^ 63) :
    BitVec.ofNat 64 U / BitVec.ofNat 64 D = BitVec.ofNat 64 (U / D) := by
  apply BitVec.eq_of_toNat_eq
  have hU' : U < 2 ^ 64 := by omega
  have hD' : D < 2 ^ 64 := by omega
  have hQ : U / D < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [BitVec.toNat_udiv]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hU', Nat.mod_eq_of_lt hD', Nat.mod_eq_of_lt hQ]

/-- Unsigned remainder of in-range words is remainder of naturals. -/
theorem umod_bridge {U D : Nat} (hU : U < 2 ^ 63) (hD : D < 2 ^ 63) :
    BitVec.ofNat 64 U % BitVec.ofNat 64 D = BitVec.ofNat 64 (U % D) := by
  apply BitVec.eq_of_toNat_eq
  have hU' : U < 2 ^ 64 := by omega
  have hD' : D < 2 ^ 64 := by omega
  have hR : U % D < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  rw [BitVec.toNat_umod]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hU', Nat.mod_eq_of_lt hD', Nat.mod_eq_of_lt hR]

/-- A nonzero in-range natural is a nonzero word. -/
theorem ofNat_ne_zero {n : Nat} (h0 : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0 := by
  intro hz
  have h := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  simp at h
  omega

/-- Words of distinct in-range naturals differ. -/
theorem ofNat_ne_ofNat {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : m ≠ n) :
    BitVec.ofNat 64 m ≠ BitVec.ofNat 64 n := by
  intro hz
  have := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this
  exact h this

end HermiteSVP.GreedyBits
