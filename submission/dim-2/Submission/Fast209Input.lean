import Submission.Input

namespace HermiteSVP.Fast209

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

theorem ofInt_neg (a : Int) : (0#64 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  have h0 : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [h0, ofInt_sub]; simp

theorem ofInt_slli (a : Int) (k : Nat) :
    (BitVec.ofInt 64 a) <<< k = BitVec.ofInt 64 (a * (2^k : Nat)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a * ((2 ^ (k + 1) : Nat) : Int) = 2 * (a * (2 ^ k : Nat)) by push_cast; ring]
    rw [← ofInt_slli1, ← ih]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

theorem ofInt_srli1 {a : Int} (ha0 : 0 ≤ a) (ha64 : a < 2^64) :
    (BitVec.ofInt 64 a) >>> 1 = BitVec.ofInt 64 (a / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  rw [hcast, Int.emod_eq_of_lt ha0 ha64, Int.emod_eq_of_lt (by omega) (by omega)]
  have : a.toNat / 2 = (a / 2).toNat := by omega
  simpa [Nat.shiftRight_eq_div_pow] using this

theorem ofInt_srai32 {y : Int} (hy1 : -(2^31 : Int) ≤ y) (hy2 : y < 2^31) :
    (BitVec.ofInt 64 (y * (2^32 : Nat))).sshiftRight 32 = BitVec.ofInt 64 y := by
  apply BitVec.eq_of_toInt_eq
  have hlo : -(2^63 : Int) ≤ y * (2^32 : Nat) := by
    have : ((2^32 : Nat) : Int) = 2^32 := by norm_num
    have : (2^31 : Int) * 2^32 = 2^63 := by norm_num
    nlinarith
  have hhi : y * (2^32 : Nat) < 2^63 := by
    have : ((2^32 : Nat) : Int) = 2^32 := by norm_num
    have : (2^31 : Int) * 2^32 = 2^63 := by norm_num
    nlinarith
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt_eq_self (by decide) hlo hhi,
    Int.shiftRight_eq_div_pow]
  have hdiv : (y * ((2^32 : Nat) : Int)) / ((2^32 : Nat) : Int) = y :=
    Int.mul_ediv_cancel y (by norm_num)
  rw [hdiv, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

theorem ofInt_addiw0 {x y : Int} (hx1 : -(2^31 : Int) ≤ x) (hx2 : x < 2^31) :
    (((BitVec.ofInt 64 (x + y * (2^32 : Nat))).truncate 32) +
      ((signExtend12 0#12).truncate 32)).signExtend 64 = BitVec.ofInt 64 x := by
  have hz : (signExtend12 0#12).truncate 32 = 0#32 := by decide
  rw [hz, BitVec.add_zero]
  have htr : (BitVec.ofInt 64 (x + y * (2^32 : Nat))).truncate 32 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
    have h32 : ((2^32 : Nat) : Int) = (2^32 : Int) := by norm_num
    rw [h64, h32]
    have hmod : ((x + y * (2^32 : Int)) % (2^64 : Int)) % (2^32 : Int) = x % (2^32 : Int) := by
      have hdvd : (2^32 : Int) ∣ (2^64 : Int) := ⟨2^32, by norm_num⟩
      rw [Int.emod_emod_of_dvd _ hdvd]
      exact Int.add_mul_emod_self_right x y (2^32)
    have hnn1 : 0 ≤ (x + y * (2^32 : Int)) % (2^64 : Int) := Int.emod_nonneg _ (by norm_num)
    have hnn2 : 0 ≤ x % (2^32 : Int) := Int.emod_nonneg _ (by norm_num)
    have hcast_eq : (((x + y * (2^32 : Nat)) % (2^64 : Int)).toNat % 2^32 : Int) =
        (x % (2^32 : Int)).toNat := by
      rw [Int.toNat_of_nonneg (by exact_mod_cast hnn1), Int.toNat_of_nonneg hnn2]
      simpa using hmod
    omega
  rw [htr]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

theorem ofInt_divu {a b : Int} (ha0 : 0 ≤ a) (ha64 : a < 2^64) (hb1 : 1 ≤ b) (hb64 : b < 2^64) :
    rv64_divu (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (a / b) := by
  unfold rv64_divu
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  have hta : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt, hcast, Int.emod_eq_of_lt ha0 ha64]
  have htb : (BitVec.ofInt 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt, hcast, Int.emod_eq_of_lt (by omega) hb64]
  have hnz : (BitVec.ofInt 64 b == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [htb] at this
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h0] at this; omega
  rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, hta, htb, BitVec.toNat_ofInt, hcast]
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha0 (by omega)
  have hq64 : a / b < 2^64 := by
    have : a / b ≤ a := Int.ediv_le_self b ha0
    omega
  rw [Int.emod_eq_of_lt hq0 hq64]
  have hnat : a.toNat / b.toNat = (a / b).toNat := by
    have h1 : (a.toNat : Int) = a := Int.toNat_of_nonneg ha0
    have h2 : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
    have h3 : ((a / b).toNat : Int) = a / b := Int.toNat_of_nonneg hq0
    have h4 : ((a.toNat / b.toNat : Nat) : Int) = (a.toNat : Int) / (b.toNat : Int) := Int.natCast_ediv _ _
    rw [h1, h2] at h4
    omega
  exact hnat

theorem ofInt_slt_iff {a b : Int} (ha1 : -(2^63 : Int) ≤ a) (ha2 : a < 2^63)
    (hb1 : -(2^63 : Int) ≤ b) (hb2 : b < 2^63) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_eq_decide,
    BitVec.toInt_ofInt_eq_self (by decide) ha1 ha2,
    BitVec.toInt_ofInt_eq_self (by decide) hb1 hb2]
  simp

end HermiteSVP.Fast209
