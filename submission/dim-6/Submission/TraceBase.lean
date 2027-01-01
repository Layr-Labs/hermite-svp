import Submission.Input
import Submission.Arith128
import Submission.Det
import RiscvArtifact

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 4000

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Riscv.Image := RiscvArtifact.image
abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev iword (x : Int) := BitVec.ofInt 64 x

def source (n i j : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * i + j)

structure StaticAccess (n : Nat) (regions : MemoryRegions) : Prop where
  inputAddress : ∀ i j : Fin n, regions.permits image (word (source n i.val j.val)).toNat 8 false = true

 theorem staticAccess {p n : Nat} (hn0 : 0 < n) (hn : n ≤ p) (hp : p ≤ 6) (S : Nat) :
    StaticAccess n (dimensionRegions p n image S 69241 1) := by
  have iw : inputLimbs p = 1 := by
    have hp0 : 0 < p := by omega
    interval_cases p <;> decide
  constructor
  intro i j
  have hmul : n * i.val ≤ 36 := by
    calc
      n * i.val ≤ 6 * i.val := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 6 * 6 := Nat.mul_le_mul (by omega) (by omega)
      _ = 36 := by decide
  have haddr : source n i.val j.val < 2^64 := by
    unfold source DIMENSION_INPUT_BASE
    omega
  have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i.val j.val) 8 = true := by
    have hrow : n * (i.val + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add] at hrow
    have hlt : n * i.val + j.val + 1 ≤ n * n := by omega
    simp [regionContains, source, inputBytes, iw]
    omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

 theorem initial_entry {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 6)
    (basis : Basis k) (S : Nat) (i j : Fin k) :
    (riscvDimensionInitial p image basis S 69241 1).getMem
      (word (source k i.val j.val)) = BitVec.ofInt 64 (basis i j) := by
  have iw : inputLimbs p = 1 := by
    have hk0 : 0 < k := Nat.zero_lt_of_lt i.isLt
    have hp0 : 0 < p := by omega
    interval_cases p <;> decide
  have h := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis S 69241 1 i j 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, signedLimb, source, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using h

 theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

 theorem ofInt_sub64 (x y : Int) : BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

 theorem ofInt_sub128 (x y : Int) : BitVec.ofInt 128 (x - y) = BitVec.ofInt 128 x - BitVec.ofInt 128 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

 theorem signExtend_ofInt64 (x : Int) (lo : -(2:Int)^63 ≤ x) (hi : x < 2^63) :
    (BitVec.ofInt 64 x).signExtend 128 = BitVec.ofInt 128 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)]
  rw [BitVec.toInt_ofInt_eq_self (w := 64) (n := x) (by decide) lo hi]
  exact (BitVec.toInt_ofInt_eq_self (w := 128) (n := x) (by decide) (by omega) (by omega)).symm

 theorem signExtend64_of_abs {x : Int} (h : |x| < (2:Int)^63) :
    (BitVec.ofInt 64 x).signExtend 128 = BitVec.ofInt 128 x := by
  apply signExtend_ofInt64
  · have hn := neg_abs_le x
    omega
  · have hp := le_abs_self x
    omega

 theorem toInt_signExtend64 (x : BitVec 64) : (x.signExtend 128).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)]

 theorem pack_inj {lo hi lo' hi' : BitVec 64} (h : pack lo hi = pack lo' hi') :
    lo = lo' ∧ hi = hi' := by
  have hl : lo = lo' := by
    have ht := congrArg (BitVec.truncate 64) h
    simpa only [pack_low] using ht
  subst lo'
  constructor
  · rfl
  · exact (BitVec.append_left_inj lo).mp h

 theorem basis_signExtend {p k : Nat} (hp : p ≤ 6) (basis : Basis k)
    (input : RiscvDimensionInput p basis) (i j : Fin k) :
    (BitVec.ofInt 64 (basis i j)).signExtend 128 = BitVec.ofInt 128 (basis i j) := by
  have he := input.2 i j
  have hb : riscvDimensionEntryBits p ≤ 18 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have hc : p ⌈/⌉ 4 ≤ 2 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
    omega
  have hn : (basis i j).natAbs ≤ 262143 := by
    have hp2 : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hb
    omega
  have ha : |basis i j| ≤ (262143 : Int) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  apply signExtend_ofInt64
  · have h := neg_abs_le (basis i j)
    omega
  · have h := le_abs_self (basis i j)
    omega

 theorem abs_word_natAbs (x : BitVec 64) :
    x.toInt.natAbs = (((x.sshiftRight 63) ^^^ x) - x.sshiftRight 63).toNat := by
  rw [BitVec.toInt_eq_msb_cond]
  by_cases hx : x.msb = true
  · have hb := BitVec.le_toNat_of_msb_true hx
    have hm : (((x.sshiftRight 63) ^^^ x) - x.sshiftRight 63) = -x := by
      have hs : x.sshiftRight 63 = BitVec.allOnes 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sshiftRight_of_msb_true hx]
        have hxb := x.isLt
        have hbt := BitVec.le_toNat_of_msb_true hx
        simp [Nat.shiftRight_eq_div_pow]
        norm_num at *
        omega
      rw [hs, BitVec.allOnes_xor, ← BitVec.neg_one_eq_allOnes, BitVec.sub_eq_add_neg]
      simp [BitVec.neg_eq_not_add]
    simp only [hx, if_true]
    rw [hm, BitVec.toNat_neg, Nat.mod_eq_of_lt]
    · have := x.isLt
      omega
    · have := x.isLt
      omega
  · have hx' : x.msb = false := by simpa using hx
    have hb := BitVec.toNat_lt_of_msb_false hx'
    have hm : (((x.sshiftRight 63) ^^^ x) - x.sshiftRight 63) = x := by
      rw [BitVec.sshiftRight_eq_of_msb_false hx']
      have hxb := BitVec.toNat_lt_of_msb_false hx'
      have hz : x >>> 63 = 0 := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftRight_eq_div_pow]
        norm_num at *
        omega
      rw [hz]
      simp
    simp only [hx, if_false, hm]
    rfl

/-- The unsigned threshold test limits the magnitude of a signed word. -/
theorem abs_le_of_threshold_false {x : BitVec 64}
    (h : BitVec.ult (BitVec.ofNat 64 642116)
      (((x.sshiftRight 63) ^^^ x) - x.sshiftRight 63) = false) :
    x.toInt.natAbs ≤ 642116 := by
  rw [abs_word_natAbs]
  rw [BitVec.ult_eq_decide] at h
  simp only [decide_eq_false_iff_not, not_lt] at h
  simpa using h

 theorem small_conditions {p k : Nat} (basis : Basis k) (input : RiscvDimensionInput p basis)
    (d : Int) (hd : d = basis.det) (lo hi : BitVec 64)
    (db128 : -(2:Int)^127 ≤ d ∧ d < 2^127)
    (hpack : pack lo hi = BitVec.ofInt 128 d) (hsmall : d.natAbs ≤ 642116) :
    hi = lo.sshiftRight 63 ∧
      BitVec.ult (BitVec.ofNat 64 642116)
        (((lo.sshiftRight 63) ^^^ lo) - lo.sshiftRight 63) = false := by
  have habs : |d| ≤ (642116 : Int) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hsmall
  have hdlo : -(2:Int)^63 ≤ d := by have h := neg_abs_le d; omega
  have hdhi : d < 2^63 := by have h := le_abs_self d; omega
  have hs : pack (BitVec.ofInt 64 d) ((BitVec.ofInt 64 d).sshiftRight 63) =
      BitVec.ofInt 128 d := by
    rw [pack_sign]
    exact signExtend_ofInt64 d hdlo hdhi
  obtain ⟨hl, hh⟩ := pack_inj (hpack.trans hs.symm)
  subst lo
  subst hi
  constructor
  · rfl
  · have hdint : (BitVec.ofInt 64 d).toInt = d := BitVec.toInt_ofInt_eq_self (by decide) hdlo hdhi
    have hmax : (BitVec.ofInt 64 d).toInt.natAbs ≤ 642116 := by simpa only [hdint] using hsmall
    cases hflag : BitVec.ult (BitVec.ofNat 64 642116)
        ((((BitVec.ofInt 64 d).sshiftRight 63) ^^^ BitVec.ofInt 64 d) - (BitVec.ofInt 64 d).sshiftRight 63)
    · rfl
    · have hb : 642116 < ((((BitVec.ofInt 64 d).sshiftRight 63) ^^^ BitVec.ofInt 64 d) -
          (BitVec.ofInt 64 d).sshiftRight 63).toNat := by
        rw [BitVec.ult_eq_decide] at hflag
        have ht : (BitVec.ofNat 64 642116).toNat = 642116 := by decide
        simpa [ht] using hflag
      rw [← abs_word_natAbs, hdint] at hb
      omega

 theorem toInt_of_pack_sign {d : Int} (lo hi : BitVec 64) (hh : hi = lo.sshiftRight 63)
    (db128 : -(2:Int)^127 ≤ d ∧ d < 2^127)
    (hpack : pack lo hi = BitVec.ofInt 128 d) : lo.toInt = d := by
  have hs : pack lo hi = lo.signExtend 128 := by subst hi; exact pack_sign lo
  have he : lo.signExtend 128 = BitVec.ofInt 128 d := hs.symm.trans hpack
  have ht := congrArg BitVec.toInt he
  rw [toInt_signExtend64, ofInt128_toInt d db128.1 db128.2] at ht
  exact ht

end HermiteSVP.RiscvChallenge
