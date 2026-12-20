import Submission.Input
import Submission.Enum26Existence

namespace HermiteSVP.Enum26

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- 26-instruction modular-wrap exhaustive RV64IM SVP solver (`S = 3392`, `W = 1059143200404406277`, `γ = 87967528/81863009`). -/
def image : Image := ⟨[
  0x00853403, --  0: 0x1000 ld    x8,  8(x10)
  0x01053483, --  1: 0x1004 ld    x9,  16(x10)
  0x01853903, --  2: 0x1008 ld    x18, 24(x10)
  0x02053983, --  3: 0x100c ld    x19, 32(x10)
  0x42055313, --  4: 0x1010 srai  x6,  x10, 32
  0x40a5529b, --  5: 0x1014 sraiw x5,  x10, 10
  0x028303b3, --  6: 0x1018 mul   x7,  x6,  x8
  0x02928e33, --  7: 0x101c mul   x28, x5,  x9
  0x01c38eb3, --  8: 0x1020 add   x29, x7,  x28
  0x02befc63, --  9: 0x1024 bgeu  x29, x11, +56 (-> 0x105c)
  0x032303b3, -- 10: 0x1028 mul   x7,  x6,  x18
  0x03328e33, -- 11: 0x102c mul   x28, x5,  x19
  0x01c38f33, -- 12: 0x1030 add   x30, x7,  x28
  0x000f039b, -- 13: 0x1034 addiw x7,  x30, 0
  0x03e39263, -- 14: 0x1038 bne   x7,  x30, +36 (-> 0x105c)
  0x03de83b3, -- 15: 0x103c mul   x7,  x29, x29
  0x03ef0e33, -- 16: 0x1040 mul   x28, x30, x30
  0x01c38fb3, -- 17: 0x1044 add   x31, x7,  x28
  0x41f00fb3, -- 18: 0x1048 sub   x31, x0,  x31
  0x01fa7863, -- 19: 0x104c bgeu  x20, x31, +16 (-> 0x105c)
  0x000f8a13, -- 20: 0x1050 addi  x20, x31, 0
  0x01d5b023, -- 21: 0x1054 sd    x29, 0(x11)
  0x01e5b423, -- 22: 0x1058 sd    x30, 8(x11)
  0x8a750513, -- 23: 0x105c addi  x10, x10, -1881
  0xfa0518e3, -- 24: 0x1060 bne   x10, x0,  -80 (-> 0x1010)
  0x00000073  -- 25: 0x1064 ecall
], []⟩

private abbrev word := BitVec.ofNat 64

def STEP : Nat := 1881
def N : Nat := 39227525940903936
def W : Nat := 1059143200404406277
def S : Nat := 3392

def iterA0 (t : Nat) : Word := word DIMENSION_INPUT_BASE - word t * word STEP

theorem iterA0_zero : iterA0 0 = word DIMENSION_INPUT_BASE := by simp [iterA0]

theorem iterA0_succ (t : Nat) : iterA0 (t + 1) = iterA0 t + signExtend12 (-1881#12) := by
  have hse : signExtend12 (-1881#12) = -word STEP := by decide
  rw [hse]
  simp only [iterA0, word, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul]
  bv_omega

theorem iterA0_end : iterA0 N = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [iterA0, word, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num [DIMENSION_INPUT_BASE, STEP, N]

theorem iterA0_last : iterA0 (N - 1) = word STEP := by
  apply BitVec.eq_of_toNat_eq
  simp only [iterA0, word, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num [DIMENSION_INPUT_BASE, STEP, N]

theorem iterA0_ne_zero {t : Nat} (ht : t < N) : iterA0 t ≠ 0 := by
  intro h0
  have hsub : word t * word STEP = word DIMENSION_INPUT_BASE := by
    unfold iterA0 at h0; bv_omega
  have hnat := congrArg BitVec.toNat hsub
  simp only [word, BitVec.toNat_mul, BitVec.toNat_ofNat] at hnat
  have hmod : (t * STEP) % 2^64 = DIMENSION_INPUT_BASE := by
    have hd : DIMENSION_INPUT_BASE % 2^64 = DIMENSION_INPUT_BASE := by norm_num [DIMENSION_INPUT_BASE]
    rw [← Nat.mul_mod, hd] at hnat
    exact hnat
  have hinv : (STEP * 14259205679518175465) % 2^64 = 1 := by norm_num [STEP]
  have hN : (DIMENSION_INPUT_BASE * 14259205679518175465) % 2^64 = N := by
    norm_num [DIMENSION_INPUT_BASE, N]
  have ht_eq : t % 2^64 = N := by
    calc t % 2^64 = (t * ((STEP * 14259205679518175465) % 2^64)) % 2^64 := by rw [hinv, Nat.mul_one]
      _ = ((t * STEP) % 2^64 * 14259205679518175465) % 2^64 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod,
            Nat.mod_eq_of_lt (by norm_num : 14259205679518175465 < 2^64)]
      _ = (DIMENSION_INPUT_BASE * 14259205679518175465) % 2^64 := by rw [hmod]
      _ = N := hN
  have hlt64 : N < 2^64 := by norm_num [N]
  rw [Nat.mod_eq_of_lt (ht.trans hlt64)] at ht_eq
  exact Nat.ne_of_lt ht ht_eq

/-! ### Unpacking `c0` (`srai 32`) and `c1` (`sraiw 10`) -/

def unpackC0 (z : Word) : Int := (z.sshiftRight 32).toInt
def unpackC1 (z : Word) : Int := (((z.truncate 32).sshiftRight 10).signExtend 64).toInt

lemma unpackC0_ofInt (z : Word) : z.sshiftRight 32 = BitVec.ofInt 64 (unpackC0 z) := by
  unfold unpackC0; exact BitVec.ofInt_toInt.symm

lemma unpackC1_ofInt (z : Word) :
    ((z.truncate 32).sshiftRight 10).signExtend 64 = BitVec.ofInt 64 (unpackC1 z) := by
  unfold unpackC1; exact BitVec.ofInt_toInt.symm

lemma unpackC0_bounds (z : Word) : -(2^31 : Int) ≤ unpackC0 z ∧ unpackC0 z < 2^31 := by
  unfold unpackC0
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo : -(2^63 : Int) ≤ z.toInt := z.le_toInt
  have hhi : z.toInt < 2^63 := z.toInt_lt
  have h32 : ((2^32 : Nat) : Int) = 2^32 := by norm_num
  rw [h32]
  constructor <;> omega

lemma unpackC1_bounds (z : Word) : -(2^21 : Int) ≤ unpackC1 z ∧ unpackC1 z < 2^21 := by
  unfold unpackC1
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo : -(2^31 : Int) ≤ (z.truncate 32).toInt := (z.truncate 32).le_toInt
  have hhi : (z.truncate 32).toInt < 2^31 := (z.truncate 32).toInt_lt
  have h10 : ((2^10 : Nat) : Int) = 2^10 := by norm_num
  rw [h10]
  constructor <;> omega

lemma unpackC1_last : unpackC1 (iterA0 (N - 1)) = 1 := by
  rw [iterA0_last]; decide

/-- Decode `unpackC0` and `unpackC1` on `word (hi * 2^32 + lo * 2^10 + off)`. -/
private lemma unpack_word_parts {hi lo off : Nat} (hhi : hi < 2^32) (hlo : lo < 2^22) (hoff : off < 2^10) :
    unpackC0 (word (hi * 2^32 + lo * 2^10 + off)) = (if hi < 2^31 then (hi : Int) else (hi : Int) - 2^32) ∧
    unpackC1 (word (hi * 2^32 + lo * 2^10 + off)) = (if lo < 2^21 then (lo : Int) else (lo : Int) - 2^22) := by
  have hlo_lt32 : lo * 2^10 + off < 2^32 := by linarith
  have hz_lt : hi * 2^32 + lo * 2^10 + off < 2^64 := by linarith
  have hz_toNat : (word (hi * 2^32 + lo * 2^10 + off)).toNat = hi * 2^32 + lo * 2^10 + off :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hz_lt)
  constructor
  · unfold unpackC0
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, hz_toNat]
    have hdiv : ((hi * 2^32 + lo * 2^10 + off : Nat) : Int) / ((2^32 : Nat) : Int) = (hi : Int) := by
      push_cast; omega
    split
    · rename_i hlt63
      have hhi31 : hi < 2^31 := by omega
      simp only [hhi31, ↓reduceIte, hdiv]
    · rename_i hge63
      have hhi31 : ¬ hi < 2^31 := by omega
      simp only [hhi31, ↓reduceIte]
      have hsub : (((hi * 2^32 + lo * 2^10 + off : Nat) : Int) - (2^64 : Int)) / ((2^32 : Nat) : Int) =
          (hi : Int) - 2^32 := by push_cast; omega
      simpa using hsub
  · unfold unpackC1
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have htr_toNat : ((word (hi * 2^32 + lo * 2^10 + off)).truncate 32).toNat = lo * 2^10 + off := by
      rw [BitVec.toNat_setWidth, hz_toNat]
      have h1 : hi * 2^32 + lo * 2^10 + off = (lo * 2^10 + off) + hi * 2^32 := by ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt32]
    rw [BitVec.toInt_eq_toNat_cond, htr_toNat]
    split
    · rename_i hlt31
      have hlo21 : lo < 2^21 := by omega
      simp only [hlo21, ↓reduceIte]; push_cast; omega
    · rename_i hge31
      have hlo21 : ¬ lo < 2^21 := by omega
      simp only [hlo21, ↓reduceIte]; push_cast; omega

private lemma add_sub_mod_eq (b m C : Nat) (hle : b % m ≤ C) :
    (b + (C - b % m)) % m = C % m := by
  have hdiv : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
  have hsum : b + (C - b % m) = m * (b / m) + C := by
    calc b + (C - b % m) = (m * (b / m) + b % m) + (C - b % m) := by rw [← hdiv]
      _ = m * (b / m) + (b % m + (C - b % m)) := Nat.add_assoc _ _ _
      _ = m * (b / m) + C := by rw [Nat.add_sub_of_le hle]
  rw [hsum, Nat.mul_add_mod]

private lemma sub_mod_zero_of_mod_eq {A B m : Nat} (hle : B ≤ A) (heq : A % m = B % m) :
    (A - B) % m = 0 := by
  have h1 : A = m * (A / m) + A % m := (Nat.div_add_mod A m).symm
  have h2 : B = m * (B / m) + B % m := (Nat.div_add_mod B m).symm
  have hq : B / m ≤ A / m := by
    by_contra hlt
    have : A / m + 1 ≤ B / m := Nat.lt_of_not_ge hlt
    have hmul : m * (A / m) + m ≤ m * (B / m) := by
      calc m * (A / m) + m = m * (A / m + 1) := by ring
        _ ≤ m * (B / m) := Nat.mul_le_mul_left m this
    have : A < B := by
      have : A % m = B % m := heq
      have hpos : 0 < m := by
        by_contra hm0; have hm : m = 0 := by omega
        subst hm; simp at hmul; omega
      omega
    omega
  have hdiff : A - B = m * (A / m - B / m) := by
    conv_lhs => rw [h1, h2]
    rw [heq, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
  rw [hdiff, Nat.mul_mod_right]

/-- Helper: given any `base` in `[1881, 2^64 - 1024]`, find `off < 1024` and `t < N`
such that `iterA0 t = word (base + off)`. -/
private lemma exists_off_for_base {base : Nat} (hbase_ge : 1881 ≤ base) (hbase_lt : base + 1024 ≤ 2^64) :
    ∃ off < 2^10, ∃ t < N, iterA0 t = word (base + off) := by
  have hr_lt : base % 1881 < 1881 := Nat.mod_lt base (by decide)
  have hm1 : (DIMENSION_INPUT_BASE + 1 * 2^64) % 1881 = 348 % 1881 := by norm_num [DIMENSION_INPUT_BASE]
  have hm2 : (DIMENSION_INPUT_BASE + 2 * 2^64) % 1881 = 859 % 1881 := by norm_num [DIMENSION_INPUT_BASE]
  have hm3 : (DIMENSION_INPUT_BASE + 3 * 2^64) % 1881 = 1370 % 1881 := by norm_num [DIMENSION_INPUT_BASE]
  have hm4 : (DIMENSION_INPUT_BASE + 4 * 2^64) % 1881 = 1881 % 1881 := by norm_num [DIMENSION_INPUT_BASE]
  have hfinish : ∀ (off k : Nat), off < 2^10 → 1 ≤ k → k ≤ 4 →
      (DIMENSION_INPUT_BASE + k * 2^64) % 1881 = (base + off) % 1881 →
      ∃ t < N, iterA0 t = word (base + off) := by
    intro off k hoff hk1 hk4 hmeq
    have hkz : base + off ≤ DIMENSION_INPUT_BASE + k * 2^64 := by
      have : 2^64 ≤ k * 2^64 := Nat.le_mul_of_pos_left _ (by omega)
      linarith
    have hdiv0 : (DIMENSION_INPUT_BASE + k * 2^64 - (base + off)) % 1881 = 0 :=
      sub_mod_zero_of_mod_eq hkz hmeq
    refine ⟨(DIMENSION_INPUT_BASE + k * 2^64 - (base + off)) / 1881, ?_, ?_⟩
    · have ht_mul : ((DIMENSION_INPUT_BASE + k * 2^64 - (base + off)) / 1881) * 1881 =
          DIMENSION_INPUT_BASE + k * 2^64 - (base + off) :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv0)
      have hN_eq : N * 1881 = DIMENSION_INPUT_BASE + 4 * 2^64 := by norm_num [N, DIMENSION_INPUT_BASE]
      have hk4_mul : k * 2^64 ≤ 4 * 2^64 := Nat.mul_le_mul_right _ hk4
      have hlt_mul : ((DIMENSION_INPUT_BASE + k * 2^64 - (base + off)) / 1881) * 1881 < N * 1881 := by
        rw [ht_mul, hN_eq]
        have hpos : 0 < base + off := by linarith
        have hposA : 0 < DIMENSION_INPUT_BASE + k * 2^64 := Nat.lt_of_lt_of_le hpos hkz
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hposA hpos) (Nat.add_le_add_left hk4_mul _)
      exact Nat.lt_of_mul_lt_mul_right hlt_mul
    · set t := (DIMENSION_INPUT_BASE + k * 2^64 - (base + off)) / 1881
      have ht_mul : t * 1881 = DIMENSION_INPUT_BASE + k * 2^64 - (base + off) :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv0)
      have hz_add : t * STEP + (base + off) = DIMENSION_INPUT_BASE + k * 2^64 := by
        show t * 1881 + (base + off) = _
        rw [ht_mul]; exact Nat.sub_add_cancel hkz
      have hbv : word (t * STEP) + word (base + off) = word DIMENSION_INPUT_BASE := by
        have h1 : word (t * STEP + (base + off)) = word (DIMENSION_INPUT_BASE + k * 2^64) :=
          congrArg word hz_add
        rw [word, BitVec.ofNat_add (t * STEP), BitVec.ofNat_add DIMENSION_INPUT_BASE] at h1
        have hk0 : BitVec.ofNat 64 (k * 2^64) = 0 := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod_left]
        rw [hk0] at h1
        simpa [word] using h1
      unfold iterA0
      rw [← hbv, ← BitVec.ofNat_mul]; bv_omega
  by_cases h1 : base % 1881 = 0
  · refine ⟨0, by decide, hfinish 0 4 (by decide) (by decide) (by decide) ?_⟩
    rw [hm4, Nat.add_zero, h1]
  · by_cases h2 : base % 1881 ≤ 348
    · refine ⟨348 - base % 1881, by omega, hfinish (348 - base % 1881) 1 (by omega) (by decide) (by decide) ?_⟩
      rw [hm1, add_sub_mod_eq base 1881 348 h2]
    · by_cases h3 : base % 1881 ≤ 859
      · refine ⟨859 - base % 1881, by omega, hfinish (859 - base % 1881) 2 (by omega) (by decide) (by decide) ?_⟩
        rw [hm2, add_sub_mod_eq base 1881 859 h3]
      · by_cases h4 : base % 1881 ≤ 1370
        · refine ⟨1370 - base % 1881, by omega, hfinish (1370 - base % 1881) 3 (by omega) (by decide) (by decide) ?_⟩
          rw [hm3, add_sub_mod_eq base 1881 1370 h4]
        · refine ⟨1881 - base % 1881, by omega, hfinish (1881 - base % 1881) 4 (by omega) (by decide) (by decide) ?_⟩
          rw [hm4, add_sub_mod_eq base 1881 1881 (Nat.le_of_lt hr_lt)]

/-- Full 4-wrap coverage: every nonzero `(c0, c1)` with `|c0| < 2^18` and `|c1| < 2^18`
is visited at some iteration `t < N`. -/
theorem exists_targetIdx (c0 c1 : Int)
    (hc0 : -(2^18 : Int) < c0 ∧ c0 < 2^18)
    (hc1 : -(2^18 : Int) < c1 ∧ c1 < 2^18)
    (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    ∃ t < N, unpackC0 (iterA0 t) = c0 ∧ unpackC1 (iterA0 t) = c1 := by
  by_cases h01 : c0 = 0 ∧ c1 = 1
  · rcases h01 with ⟨rfl, rfl⟩
    refine ⟨29420644455678230, by norm_num [N], ?_, ?_⟩
    · have hz : iterA0 29420644455678230 = word 1370 := by decide
      rw [hz]; decide
    · have hz : iterA0 29420644455678230 = word 1370 := by decide
      rw [hz]; decide
  · have hhi_ex : ∃ hi : Nat, hi < 2^32 ∧
        (if hi < 2^31 then (hi : Int) else (hi : Int) - 2^32) = c0 ∧ (c0 ≠ 0 → 1 ≤ hi) := by
      refine ⟨if 0 ≤ c0 then c0.toNat else (2^32 + c0).toNat, ?_, ?_, ?_⟩
      · split <;> omega
      · split <;> split <;> omega
      · intro h; split <;> omega
    have hlo_ex : ∃ lo : Nat, lo < 2^22 ∧
        (if lo < 2^21 then (lo : Int) else (lo : Int) - 2^22) = c1 ∧ (c1 ≠ 0 → c1 ≠ 1 → 2 ≤ lo) := by
      refine ⟨if 0 ≤ c1 then c1.toNat else (2^22 + c1).toNat, ?_, ?_, ?_⟩
      · split <;> omega
      · split <;> split <;> omega
      · intro h1 h2; split <;> omega
    rcases hhi_ex with ⟨hi, hhi, hhi_eq, hhi_pos⟩
    rcases hlo_ex with ⟨lo, hlo, hlo_eq, hlo_ge2⟩
    have hbase_ge : 1881 ≤ hi * 2^32 + lo * 2^10 := by
      by_cases h0 : c0 = 0
      · have hc1_ne : c1 ≠ 0 := by rcases hne with h | h; exact absurd h0 h; exact h
        have hc1_ne1 : c1 ≠ 1 := fun h => h01 ⟨h0, h⟩
        have := hlo_ge2 hc1_ne hc1_ne1
        omega
      · have := hhi_pos h0
        omega
    have hbase_lt : hi * 2^32 + lo * 2^10 + 1024 ≤ 2^64 := by omega
    obtain ⟨off, hoff_lt, t, ht_lt, ha0⟩ := exists_off_for_base hbase_ge hbase_lt
    have hunp := unpack_word_parts hhi hlo hoff_lt
    refine ⟨t, ht_lt, ?_, ?_⟩
    · rw [ha0, hunp.1, hhi_eq]
    · rw [ha0, hunp.2, hlo_eq]

/-! ### Machine execution helpers & loop invariant -/

private theorem permits_of_in (regions : MemoryRegions) (addr : Nat) (store : Bool)
    (hlt : addr < 2^64)
    (h : regionContains regions.input addr 8 = true ∨
         regionContains regions.output addr 8 = true ∨
         regionContains regions.scratch addr 8 = true) :
    regions.permits image (word addr).toNat 8 store = true := by
  have hw : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  rw [hw]
  rcases h with h | h | h <;> simp [MemoryRegions.permits, h]

private theorem accessValid_of_nat {addr : Nat} (hlt : addr + 8 ≤ MEMORY_BYTES) (hal : addr % 8 = 0) :
    accessValid (word addr) 8 = true := by
  have h64 : addr < 2^64 := by unfold MEMORY_BYTES at hlt; omega
  have hnat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, hlt, hal]

private lemma ofInt_neg_norm (n : Int) : (0#64 : Word) - BitVec.ofInt 64 n = BitVec.ofInt 64 (-n) := by
  have h0 : (0#64 : Word) = BitVec.ofInt 64 0 := rfl
  rw [h0, ofInt_sub]; simp

private lemma neg_norm_toNat {n : Int} (hn1 : 1 ≤ n) (hn_lt : n < 2^64) :
    (BitVec.ofInt 64 (-n)).toNat = 2^64 - n.toNat := by
  rw [BitVec.toNat_ofInt]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  rw [hcast]
  have hmod : (-n) % (2^64 : Int) = 2^64 - n := by
    have h1 : (-n) = (-1) * (2^64 : Int) + (2^64 - n) := by ring
    rw [h1, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod]; omega

private lemma addiw0_eq_self_iff {y : Int} (hy1 : -(2^63 : Int) ≤ y) (hy2 : y < 2^63) :
    ((((BitVec.ofInt 64 y).truncate 32) + ((signExtend12 0#12).truncate 32)).signExtend 64 ==
      BitVec.ofInt 64 y) = true ↔ -(2^31 : Int) ≤ y ∧ y < 2^31 := by
  have hz : (signExtend12 0#12).truncate 32 = 0#32 := by decide
  rw [hz, BitVec.add_zero, beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toInt h
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hy1 hy2] at ht
    have hlo := ((BitVec.ofInt 64 y).truncate 32).le_toInt
    have hhi := ((BitVec.ofInt 64 y).truncate 32).toInt_lt
    omega
  · rintro ⟨hlo, hhi⟩
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hy1 hy2]
    have htr : (BitVec.ofInt 64 y).truncate 32 = BitVec.ofInt 32 y := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
      have h32 : ((2^32 : Nat) : Int) = (2^32 : Int) := by norm_num
      rw [h64, h32]
      have hdvd : (2^32 : Int) ∣ (2^64 : Int) := ⟨2^32, by norm_num⟩
      have hmod : (y % (2^64 : Int)) % (2^32 : Int) = y % (2^32 : Int) :=
        Int.emod_emod_of_dvd y hdvd
      have hnn1 : 0 ≤ y % (2^64 : Int) := Int.emod_nonneg _ (by norm_num)
      have hnn2 : 0 ≤ y % (2^32 : Int) := Int.emod_nonneg _ (by norm_num)
      omega
    rw [htr, BitVec.toInt_ofInt_eq_self (by decide) hlo hhi]

private lemma ofInt_ult_outBase_iff {x : Int} {outBase : Nat}
    (hx1 : -(2^63 : Int) ≤ x) (hx2 : x < 2^63) (ho : outBase < 2^63) :
    (BitVec.ofInt 64 x).ult (word outBase) = true ↔ 0 ≤ x ∧ x < (outBase : Int) := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : outBase < 2^64)]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  rw [hcast]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega)]; omega
  · have hmod : x % (2^64 : Int) = 2^64 + x := by
      have h1 : x = (-1) * (2^64 : Int) + (2^64 + x) := by ring
      conv_lhs => rw [h1]
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega

/-- Loop invariant at PC `0x1010` (insn 4) on iteration `t ≤ N`. -/
structure LoopInv (ux vx uy vy : Int) (outBase : Nat) (t : Nat) (s : State) : Prop where
  pc  : s.pc = 0x1010
  a0  : s.getReg .x10 = iterA0 t
  a1  : s.getReg .x11 = word outBase
  rux : s.getReg .x8  = BitVec.ofInt 64 ux
  rvx : s.getReg .x9  = BitVec.ofInt 64 vx
  ruy : s.getReg .x18 = BitVec.ofInt 64 uy
  rvy : s.getReg .x19 = BitVec.ofInt 64 vy

/-- Semantic invariant for the best vector stored in `(x20, mem[outBase], mem[outBase+8])`
across all accepted candidates `0 ≤ i < t`. -/
def BestInv (ux vx uy vy : Int) (outBase : Nat) (t : Nat) (s : State) : Prop :=
  (s.getReg .x20 = 0 ∧
    ∀ i < t,
      0 ≤ unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx →
      unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx < (outBase : Int) →
      -(2^31 : Int) ≤ unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy →
      unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy < 2^31 →
      (unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx)^2 +
        (unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy)^2 = 0)
  ∨
  (∃ c0b c1b bx by_ : Int,
    bx = c0b * ux + c1b * vx ∧ by_ = c0b * uy + c1b * vy ∧
    0 ≤ bx ∧ bx < (outBase : Int) ∧ -(2^31 : Int) ≤ by_ ∧ by_ < 2^31 ∧
    1 ≤ bx^2 + by_^2 ∧
    s.getReg .x20 = BitVec.ofInt 64 (-(bx^2 + by_^2)) ∧
    s.getMem (word outBase) = BitVec.ofInt 64 bx ∧
    s.getMem (word (outBase + 8)) = BitVec.ofInt 64 by_ ∧
    ∀ i < t,
      0 ≤ unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx →
      unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx < (outBase : Int) →
      -(2^31 : Int) ≤ unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy →
      unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy < 2^31 →
      (unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx)^2 +
        (unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy)^2 = 0 ∨
      bx^2 + by_^2 ≤ (unpackC0 (iterA0 i) * ux + unpackC1 (iterA0 i) * vx)^2 +
        (unpackC0 (iterA0 i) * uy + unpackC1 (iterA0 i) * vy)^2)

/-- Instructions 4..5 (`srai x6, x10, 32; sraiw x5, x10, 10`). -/
private theorem step_decode {regions : MemoryRegions} {s : State} {a0 : Word}
    (hpc : s.pc = 0x1010) (ha0 : s.getReg .x10 = a0) :
    ∃ s2, GuardedRunsLE regions image s s2 2 2 ∧
      s2.pc = 0x1018 ∧
      s2.getReg .x6 = BitVec.ofInt 64 (unpackC0 a0) ∧
      s2.getReg .x5 = BitVec.ofInt 64 (unpackC1 a0) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s2.getReg r = s.getReg r) ∧
      (∀ a, s2.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.SRAI .x6 .x10 32)
  let s2 := ((s1.setReg .x5 (((s1.getReg .x10).truncate 32).sshiftRight (10#5).toNat |>.signExtend 64)).setPC (s1.pc + 4))
  have pc1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have r : GuardedRunsLE regions image s s2 2 2 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 4 (.base (.SRAI .x6 .x10 32)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 5 (.sraiw .x5 .x10 10) (by decide) pc1 rfl) rfl rfl)
  refine ⟨s2, r, pc2, ?_, ?_, ?_, fun _ => rfl⟩
  · change (s.getReg .x10).sshiftRight (32#6).toNat = _; rw [ha0]; exact unpackC0_ofInt _
  · change (((s.getReg .x10).truncate 32).sshiftRight (10#5).toNat).signExtend 64 = _
    rw [ha0]; exact unpackC1_ofInt _
  · intro r h5 h6
    simp [s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h5, h6]

/-- Instructions 6..8 (`mul x7, x6, x8; mul x28, x5, x9; add x29, x7, x28`). -/
private theorem step_tx {regions : MemoryRegions} {s : State} {c0 c1 ux vx : Int}
    (hpc : s.pc = 0x1018)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 c0) (hx5 : s.getReg .x5 = BitVec.ofInt 64 c1)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 ux) (hx9 : s.getReg .x9 = BitVec.ofInt 64 vx) :
    ∃ s3, GuardedRunsLE regions image s s3 3 5 ∧
      s3.pc = 0x1024 ∧
      s3.getReg .x29 = BitVec.ofInt 64 (c0 * ux + c1 * vx) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r) ∧
      (∀ a, s3.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x6 .x8)
  let s2 := execInstrBr s1 (.MUL .x28 .x5 .x9)
  let s3 := execInstrBr s2 (.ADD .x29 .x7 .x28)
  have pc1 : s1.pc = 0x101c := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1020 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1024 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 6 (.base (.MUL .x7 .x6 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 7 (.base (.MUL .x28 .x5 .x9)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 8 (.base (.ADD .x29 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_, fun _ => rfl⟩
  · change s.getReg .x6 * s.getReg .x8 + s.getReg .x5 * s.getReg .x9 = _
    rw [hx6, hx8, hx5, hx9, ofInt_mul, ofInt_mul, ofInt_add]
  · intro r h7 h28 h29
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h29]

/-- Instruction 9 (`bgeu x29, x11, +56`). -/
private theorem step_bgeu_tx {regions : MemoryRegions} {s : State}
    (hpc : s.pc = 0x1024) :
    ∃ s1, GuardedRunsLE regions image s s1 1 1 ∧
      ((s.getReg .x29).ult (s.getReg .x11) = true → s1.pc = 0x1028) ∧
      ((s.getReg .x29).ult (s.getReg .x11) = false → s1.pc = 0x105c) ∧
      (∀ r, s1.getReg r = s.getReg r) ∧ (∀ a, s1.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.BGEU .x29 .x11 56)
  have r : GuardedRunsLE regions image s s1 1 1 :=
    GuardedRunsLE.ordinary (fetch_of_code image s 9 (.base (.BGEU .x29 .x11 56)) (by decide) hpc rfl) rfl rfl
  refine ⟨s1, r, ?_, ?_, fun r => by dsimp [s1, execInstrBr]; split <;> simp, fun a => by dsimp [s1, execInstrBr]; split <;> simp⟩
  · intro h; dsimp [s1, execInstrBr]; simp only [h, not_true_eq_false, ↓reduceIte, MachineState.setPC, hpc]; rfl
  · intro h; dsimp [s1, execInstrBr]; simp only [h, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, MachineState.setPC, hpc]; rfl

/-- Instructions 10..13 (`mul x7, x6, x18; mul x28, x5, x19; add x30, x7, x28; addiw x7, x30, 0`). -/
private theorem step_ty {regions : MemoryRegions} {s : State} {c0 c1 uy vy : Int}
    (hpc : s.pc = 0x1028)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 c0) (hx5 : s.getReg .x5 = BitVec.ofInt 64 c1)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 uy) (hx19 : s.getReg .x19 = BitVec.ofInt 64 vy) :
    ∃ s4, GuardedRunsLE regions image s s4 4 6 ∧
      s4.pc = 0x1038 ∧
      s4.getReg .x30 = BitVec.ofInt 64 (c0 * uy + c1 * vy) ∧
      s4.getReg .x7 = (((BitVec.ofInt 64 (c0 * uy + c1 * vy)).truncate 32) + ((signExtend12 0#12).truncate 32)).signExtend 64 ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x30 → s4.getReg r = s.getReg r) ∧
      (∀ a, s4.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x6 .x18)
  let s2 := execInstrBr s1 (.MUL .x28 .x5 .x19)
  let s3 := execInstrBr s2 (.ADD .x30 .x7 .x28)
  let s4 := execInstrBr s3 (.ADDIW .x7 .x30 0)
  have pc1 : s1.pc = 0x102c := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1034 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1038 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 10 (.base (.MUL .x7 .x6 .x18)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 11 (.base (.MUL .x28 .x5 .x19)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 12 (.base (.ADD .x30 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 13 (.base (.ADDIW .x7 .x30 0)) (by decide) pc3 rfl) rfl rfl)
  have hx30 : s3.getReg .x30 = BitVec.ofInt 64 (c0 * uy + c1 * vy) := by
    change s.getReg .x6 * s.getReg .x18 + s.getReg .x5 * s.getReg .x19 = _
    rw [hx6, hx18, hx5, hx19, ofInt_mul, ofInt_mul, ofInt_add]
  refine ⟨s4, r, pc4, hx30, ?_, ?_, fun _ => rfl⟩
  · change (((s3.getReg .x30).truncate 32) + ((signExtend12 0#12).truncate 32)).signExtend 64 = _
    rw [hx30]
  · intro r h7 h28 h30
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h30]

/-- Instruction 14 (`bne x7, x30, +36`). -/
private theorem step_bne_ty {regions : MemoryRegions} {s : State}
    (hpc : s.pc = 0x1038) :
    ∃ s1, GuardedRunsLE regions image s s1 1 1 ∧
      ((s.getReg .x7 == s.getReg .x30) = true → s1.pc = 0x103c) ∧
      ((s.getReg .x7 == s.getReg .x30) = false → s1.pc = 0x105c) ∧
      (∀ r, s1.getReg r = s.getReg r) ∧ (∀ a, s1.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.BNE .x7 .x30 36)
  have r : GuardedRunsLE regions image s s1 1 1 :=
    GuardedRunsLE.ordinary (fetch_of_code image s 14 (.base (.BNE .x7 .x30 36)) (by decide) hpc rfl) rfl rfl
  refine ⟨s1, r, ?_, ?_, fun r => by dsimp [s1, execInstrBr]; split <;> simp, fun a => by dsimp [s1, execInstrBr]; split <;> simp⟩
  · intro h; dsimp [s1, execInstrBr]; simp only [bne, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineState.setPC, hpc]; rfl
  · intro h; dsimp [s1, execInstrBr]; simp only [bne, h, Bool.not_false, ↓reduceIte, MachineState.setPC, hpc]; rfl

/-- Instructions 15..18 (`mul x7, x29, x29; mul x28, x30, x30; add x31, x7, x28; sub x31, x0, x31`). -/
private theorem step_norm {regions : MemoryRegions} {s : State} {tx ty : Int}
    (hpc : s.pc = 0x103c)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 tx) (hx30 : s.getReg .x30 = BitVec.ofInt 64 ty) :
    ∃ s4, GuardedRunsLE regions image s s4 4 6 ∧
      s4.pc = 0x104c ∧
      s4.getReg .x31 = BitVec.ofInt 64 (-(tx^2 + ty^2)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x31 → s4.getReg r = s.getReg r) ∧
      (∀ a, s4.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x29 .x29)
  let s2 := execInstrBr s1 (.MUL .x28 .x30 .x30)
  let s3 := execInstrBr s2 (.ADD .x31 .x7 .x28)
  let s4 := execInstrBr s3 (.SUB .x31 .x0 .x31)
  have pc1 : s1.pc = 0x1040 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1044 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1048 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x104c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 15 (.base (.MUL .x7 .x29 .x29)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 16 (.base (.MUL .x28 .x30 .x30)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 17 (.base (.ADD .x31 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 18 (.base (.SUB .x31 .x0 .x31)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_, fun _ => rfl⟩
  · change 0#64 - (s.getReg .x29 * s.getReg .x29 + s.getReg .x30 * s.getReg .x30) = _
    rw [hx29, hx30, ofInt_mul, ofInt_mul, ofInt_add, ofInt_neg_norm]
    congr 1; ring
  · intro r h7 h28 h31
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h31]

/-- Instruction 19 (`bgeu x20, x31, +16`). -/
private theorem step_bgeu_norm {regions : MemoryRegions} {s : State}
    (hpc : s.pc = 0x104c) :
    ∃ s1, GuardedRunsLE regions image s s1 1 1 ∧
      ((s.getReg .x20).ult (s.getReg .x31) = true → s1.pc = 0x1050) ∧
      ((s.getReg .x20).ult (s.getReg .x31) = false → s1.pc = 0x105c) ∧
      (∀ r, s1.getReg r = s.getReg r) ∧ (∀ a, s1.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.BGEU .x20 .x31 16)
  have r : GuardedRunsLE regions image s s1 1 1 :=
    GuardedRunsLE.ordinary (fetch_of_code image s 19 (.base (.BGEU .x20 .x31 16)) (by decide) hpc rfl) rfl rfl
  refine ⟨s1, r, ?_, ?_, fun r => by dsimp [s1, execInstrBr]; split <;> simp, fun a => by dsimp [s1, execInstrBr]; split <;> simp⟩
  · intro h; dsimp [s1, execInstrBr]; simp only [h, not_true_eq_false, ↓reduceIte, MachineState.setPC, hpc]; rfl
  · intro h; dsimp [s1, execInstrBr]; simp only [h, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, MachineState.setPC, hpc]; rfl

/-- Instructions 20..22 (`addi x20, x31, 0; sd x29, 0(x11); sd x30, 8(x11)`). -/
private theorem step_store {regions : MemoryRegions} {s : State} {outBase : Nat} {tx ty negn : Int}
    (hpc : s.pc = 0x1050)
    (ha1 : s.getReg .x11 = word outBase)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 tx)
    (hx30 : s.getReg .x30 = BitVec.ofInt 64 ty)
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 negn)
    (halign : outBase % 8 = 0) (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regions.permits image (word outBase).toNat 8 true = true)
    (hp1 : regions.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ s3, GuardedRunsLE regions image s s3 3 3 ∧
      s3.pc = 0x105c ∧
      s3.getReg .x20 = BitVec.ofInt 64 negn ∧
      s3.getMem (word outBase) = BitVec.ofInt 64 tx ∧
      s3.getMem (word (outBase + 8)) = BitVec.ofInt 64 ty ∧
      (∀ r, r ≠ .x20 → s3.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.ADDI .x20 .x31 0)
  let s2 := execInstrBr s1 (.SD .x11 .x29 0)
  let s3 := execInstrBr s2 (.SD .x11 .x30 8)
  have pc1 : s1.pc = 0x1054 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1058 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x105c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have ha1_1 : s1.getReg .x11 = word outBase := ha1
  have ha1_2 : s2.getReg .x11 = word outBase := ha1
  have hbound : outBase + 8 < 2^64 := by unfold MEMORY_BYTES at hhi; omega
  have haddr0 : s1.getReg .x11 + 0#64 = word outBase := by rw [ha1_1]; simp
  have haddr1 : s2.getReg .x11 + 8#64 = word (outBase + 8) := by
    rw [ha1_2]; apply BitVec.eq_of_toNat_eq; simp [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hav0 : accessValid (word outBase) 8 = true := accessValid_of_nat (by omega) halign
  have hav1 : accessValid (word (outBase + 8)) 8 = true := accessValid_of_nat (by omega) (by omega)
  have r : GuardedRunsLE regions image s s3 3 3 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 20 (.base (.ADDI .x20 .x31 0)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 21 (.base (.SD .x11 .x29 0)) (by decide) pc1 rfl)
      (by change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hp0)
      (by change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = some s2; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 22 (.base (.SD .x11 .x30 8)) (by decide) pc2 rfl)
      (by change regions.permits image (s2.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hp1)
      (by change (if accessValid (s2.getReg .x11 + 8#64) 8 then some s3 else none) = some s3; rw [haddr1, hav1]; rfl))
  have hne_addr : word (outBase + 8) ≠ word outBase := by
    intro h; have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this; omega
  refine ⟨s3, r, pc3, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x31 + signExtend12 0#12 = _; rw [hx31]; simp [signExtend12]
  · change (s2.setMem (s2.getReg .x11 + 8#64) (s2.getReg .x30)).getMem (word outBase) = _
    rw [haddr1]; simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne_addr.symm, ↓reduceIte]
    change (s1.setMem (s1.getReg .x11 + 0#64) (s1.getReg .x29)).getMem (word outBase) = _
    rw [haddr0]; simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte]
    exact hx29
  · change (s2.setMem (s2.getReg .x11 + 8#64) (s2.getReg .x30)).getMem (word (outBase + 8)) = _
    rw [haddr1]; simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte]
    exact hx30
  · intro r hr
    change s1.getReg r = s.getReg r
    simp [s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, hr]

/-- Instructions 23..24 (`addi x10, x10, -1881; bne x10, x0, -80`). -/
private theorem step_tail {regions : MemoryRegions} {s : State} {t : Nat}
    (hpc : s.pc = 0x105c) (ha0 : s.getReg .x10 = iterA0 t) :
    ∃ fin, GuardedRunsLE regions image s fin 2 2 ∧
      fin.getReg .x10 = iterA0 (t + 1) ∧
      (∀ r, r ≠ .x10 → fin.getReg r = s.getReg r) ∧
      (∀ a, fin.getMem a = s.getMem a) ∧
      (t + 1 < N → fin.pc = 0x1010) ∧
      (t + 1 = N → fin.pc = 0x1064) := by
  let st1 := execInstrBr s (.ADDI .x10 .x10 (-1881))
  let fin := execInstrBr st1 (.BNE .x10 .x0 (-80))
  have pc1 : st1.pc = 0x1060 := by change s.pc + 4 = _; rw [hpc]; rfl
  have hst1_a0 : st1.getReg .x10 = iterA0 (t + 1) := by
    change s.getReg .x10 + signExtend12 (-1881#12) = _; rw [ha0, iterA0_succ]
  have rtail : GuardedRunsLE regions image s fin 2 2 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 23 (.base (.ADDI .x10 .x10 (-1881))) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image st1 24 (.base (.BNE .x10 .x0 (-80))) (by decide) pc1 rfl) rfl rfl)
  have hfin_reg : ∀ r, fin.getReg r = st1.getReg r := fun r => by dsimp [fin, execInstrBr]; split <;> simp
  have hfin_mem : ∀ a, fin.getMem a = s.getMem a := fun a => by dsimp [fin, execInstrBr]; split <;> simp [st1, execInstrBr]
  refine ⟨fin, rtail, by rw [hfin_reg]; exact hst1_a0, fun r hr => by rw [hfin_reg]; simp [st1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, hr], hfin_mem, ?_, ?_⟩
  · intro hltN
    have hbne : (iterA0 (t + 1) != 0) = true := bne_iff_ne.mpr (iterA0_ne_zero hltN)
    simp only [fin, execInstrBr, hst1_a0, show st1.getReg .x0 = 0 from rfl, hbne, ↓reduceIte, MachineState.setPC, pc1]; rfl
  · intro heqN
    have hz0 : iterA0 (t + 1) = 0 := heqN ▸ iterA0_end
    simp only [fin, execInstrBr, hst1_a0, hz0, show st1.getReg .x0 = 0 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, MachineState.setPC, pc1]; rfl

private lemma lincomb_bounds_63 {c0 c1 a b : Int}
    (hc0 : -(2^31 : Int) ≤ c0 ∧ c0 < 2^31) (hc1 : -(2^21 : Int) ≤ c1 ∧ c1 < 2^21)
    (ha : |a| < 2^17) (hb : |b| < 2^17) :
    -(2^63 : Int) ≤ c0 * a + c1 * b ∧ c0 * a + c1 * b < 2^63 := by
  have ha' := abs_lt.mp ha; have hb' := abs_lt.mp hb
  have h1 : |c0 * a| ≤ 2^31 * 2^17 := by
    rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (by omega) (abs_nonneg _) (by norm_num)
  have h2 : |c1 * b| ≤ 2^21 * 2^17 := by
    rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (by omega) (abs_nonneg _) (by norm_num)
  have h3 : |c0 * a + c1 * b| ≤ 2^31 * 2^17 + 2^21 * 2^17 := le_trans (abs_add_le _ _) (by linarith)
  have h4 : (2^31 * 2^17 + 2^21 * 2^17 : Int) < 2^63 := by norm_num
  rw [abs_le] at h3; constructor <;> linarith

private lemma sq_add_sq_lt_pow64 {x y : Int}
    (hx0 : 0 ≤ x) (hx : x < 2^22) (hy0 : -(2^31 : Int) ≤ y) (hy : y < 2^31) :
    x^2 + y^2 < 2^64 := by
  have hx2 : x^2 ≤ (2^22 : Int)^2 := pow_le_pow_left₀ hx0 (le_of_lt hx) 2
  have hy2 : y^2 ≤ (2^31 : Int)^2 := by
    have : |y| ≤ 2^31 := by rw [abs_le]; omega
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hnum : (2^22 : Int)^2 + (2^31)^2 < 2^64 := by norm_num
  linarith

private lemma norm_le_of_neg_le {a b : Int}
    (ha1 : 1 ≤ a) (ha64 : a < 2^64) (hb1 : 1 ≤ b) (hb64 : b < 2^64)
    (h : (BitVec.ofInt 64 (-b)).toNat ≤ (BitVec.ofInt 64 (-a)).toNat) : a ≤ b := by
  rw [neg_norm_toNat ha1 ha64, neg_norm_toNat hb1 hb64] at h
  omega

private lemma norm_lt_of_neg_gt {a b : Int}
    (ha1 : 1 ≤ a) (ha64 : a < 2^64) (hb1 : 1 ≤ b) (hb64 : b < 2^64)
    (h : ¬ (BitVec.ofInt 64 (-b)).toNat ≤ (BitVec.ofInt 64 (-a)).toNat) : b < a := by
  rw [neg_norm_toNat ha1 ha64, neg_norm_toNat hb1 hb64] at h
  omega

private lemma norm_eq_zero_of_neg_le_zero {n : Int}
    (hn0 : 0 ≤ n) (hn64 : n < 2^64)
    (h : (BitVec.ofInt 64 (-n)).toNat ≤ (0#64 : Word).toNat) : n = 0 := by
  by_contra hnz
  have hn1 : 1 ≤ n := by omega
  have htn := neg_norm_toNat hn1 hn64
  have h0 : (0#64 : Word).toNat = 0 := rfl
  rw [htn, h0] at h
  omega

/-- One complete iteration of the 26-instruction loop (`≤ 21` steps, `≤ 27` cycles)! -/
private theorem loop_step {regions : MemoryRegions} {ux vx uy vy : Int} {outBase t : Nat} {s : State}
    (hinv : LoopInv ux vx uy vy outBase t s)
    (hbest : BestInv ux vx uy vy outBase t s)
    (ht : t < N)
    (hfit : |ux| < 2^17 ∧ |vx| < 2^17 ∧ |uy| < 2^17 ∧ |vy| < 2^17)
    (halign : outBase % 8 = 0) (hhi : outBase + 16 ≤ MEMORY_BYTES) (ho22 : outBase < 2^22)
    (hp0 : regions.permits image (word outBase).toNat 8 true = true)
    (hp1 : regions.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regions image s fin 21 27 ∧
      BestInv ux vx uy vy outBase (t + 1) fin ∧
      fin.getReg .x10 = iterA0 (t + 1) ∧
      fin.getReg .x11 = word outBase ∧
      fin.getReg .x5  = BitVec.ofInt 64 (unpackC1 (iterA0 t)) ∧
      fin.getReg .x8  = BitVec.ofInt 64 ux ∧
      fin.getReg .x9  = BitVec.ofInt 64 vx ∧
      fin.getReg .x18 = BitVec.ofInt 64 uy ∧
      fin.getReg .x19 = BitVec.ofInt 64 vy ∧
      (t + 1 < N → fin.pc = 0x1010) ∧
      (t + 1 = N → fin.pc = 0x1064) := by
  set c0 : Int := unpackC0 (iterA0 t)
  set c1 : Int := unpackC1 (iterA0 t)
  set tx : Int := c0 * ux + c1 * vx
  set ty : Int := c0 * uy + c1 * vy
  have htx_b : -(2^63 : Int) ≤ tx ∧ tx < 2^63 :=
    lincomb_bounds_63 (unpackC0_bounds _) (unpackC1_bounds _) hfit.1 hfit.2.1
  have hty_b : -(2^63 : Int) ≤ ty ∧ ty < 2^63 :=
    lincomb_bounds_63 (unpackC0_bounds _) (unpackC1_bounds _) hfit.2.2.1 hfit.2.2.2
  obtain ⟨s2, r02, pc2, hx6_2, hx5_2, hs2_r, hs2_m⟩ := step_decode hinv.pc hinv.a0
  obtain ⟨s5, r25, pc5, hx29_5, hs5_r, hs5_m⟩ := step_tx pc2 hx6_2 hx5_2
    (by rw [hs2_r _ (by decide) (by decide), hinv.rux])
    (by rw [hs2_r _ (by decide) (by decide), hinv.rvx])
  obtain ⟨s6, r56, pc6_t, pc6_f, hs6_r, hs6_m⟩ := step_bgeu_tx pc5
  have r06 : GuardedRunsLE regions image s s6 6 8 := (r02.thenDo r25).thenDo r56
  have hs6_a0  : s6.getReg .x10 = iterA0 t := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.a0]
  have hs6_a1  : s6.getReg .x11 = word outBase := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.a1]
  have hs6_x5  : s6.getReg .x5  = BitVec.ofInt 64 c1 := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hx5_2]
  have hs6_x6  : s6.getReg .x6  = BitVec.ofInt 64 c0 := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hx6_2]
  have hs6_x8  : s6.getReg .x8  = BitVec.ofInt 64 ux := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.rux]
  have hs6_x9  : s6.getReg .x9  = BitVec.ofInt 64 vx := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.rvx]
  have hs6_x18 : s6.getReg .x18 = BitVec.ofInt 64 uy := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.ruy]
  have hs6_x19 : s6.getReg .x19 = BitVec.ofInt 64 vy := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.rvy]
  have hs6_x20 : s6.getReg .x20 = s.getReg .x20 := by rw [hs6_r, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide)]
  have hs6_x29 : s6.getReg .x29 = BitVec.ofInt 64 tx := by rw [hs6_r, hx29_5]
  have hs6_mem : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hs6_m, hs5_m, hs2_m]
  have ho63 : outBase < 2^63 := lt_trans ho22 (by norm_num)
  have hult_tx : (s5.getReg .x29).ult (s5.getReg .x11) = true ↔ 0 ≤ tx ∧ tx < (outBase : Int) := by
    rw [hx29_5, hs5_r _ (by decide) (by decide) (by decide), hs2_r _ (by decide) (by decide), hinv.a1]
    exact ofInt_ult_outBase_iff htx_b.1 htx_b.2 ho63
  by_cases htx_ok : 0 ≤ tx ∧ tx < (outBase : Int)
  · have pc6 : s6.pc = 0x1028 := pc6_t (hult_tx.mpr htx_ok)
    obtain ⟨s10, r6_10, pc10, hx30_10, hx7_10, hs10_r, hs10_m⟩ := step_ty pc6 hs6_x6 hs6_x5 hs6_x18 hs6_x19
    obtain ⟨s11, r10_11, pc11_t, pc11_f, hs11_r, hs11_m⟩ := step_bne_ty pc10
    have r0_11 : GuardedRunsLE regions image s s11 11 15 := (r06.thenDo r6_10).thenDo r10_11
    have hs11_a0  : s11.getReg .x10 = iterA0 t := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_a0]
    have hs11_a1  : s11.getReg .x11 = word outBase := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_a1]
    have hs11_x5  : s11.getReg .x5  = BitVec.ofInt 64 c1 := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x5]
    have hs11_x8  : s11.getReg .x8  = BitVec.ofInt 64 ux := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x8]
    have hs11_x9  : s11.getReg .x9  = BitVec.ofInt 64 vx := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x9]
    have hs11_x18 : s11.getReg .x18 = BitVec.ofInt 64 uy := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x18]
    have hs11_x19 : s11.getReg .x19 = BitVec.ofInt 64 vy := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x19]
    have hs11_x20 : s11.getReg .x20 = s.getReg .x20 := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x20]
    have hs11_x29 : s11.getReg .x29 = BitVec.ofInt 64 tx := by rw [hs11_r, hs10_r _ (by decide) (by decide) (by decide), hs6_x29]
    have hs11_x30 : s11.getReg .x30 = BitVec.ofInt 64 ty := by rw [hs11_r, hx30_10]
    have hs11_mem : ∀ a, s11.getMem a = s.getMem a := fun a => by rw [hs11_m, hs10_m, hs6_mem]
    have hbeq_ty : (s10.getReg .x7 == s10.getReg .x30) = true ↔ -(2^31 : Int) ≤ ty ∧ ty < 2^31 := by
      rw [hx7_10, hx30_10]; exact addiw0_eq_self_iff hty_b.1 hty_b.2
    by_cases hty_ok : -(2^31 : Int) ≤ ty ∧ ty < 2^31
    · have pc11 : s11.pc = 0x103c := pc11_t (hbeq_ty.mpr hty_ok)
      obtain ⟨s15, r11_15, pc15, hx31_15, hs15_r, hs15_m⟩ := step_norm pc11 hs11_x29 hs11_x30
      obtain ⟨s16, r15_16, pc16_t, pc16_f, hs16_r, hs16_m⟩ := step_bgeu_norm pc15
      have r0_16 : GuardedRunsLE regions image s s16 16 22 := (r0_11.thenDo r11_15).thenDo r15_16
      have hs16_a0  : s16.getReg .x10 = iterA0 t := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_a0]
      have hs16_a1  : s16.getReg .x11 = word outBase := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_a1]
      have hs16_x5  : s16.getReg .x5  = BitVec.ofInt 64 c1 := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x5]
      have hs16_x8  : s16.getReg .x8  = BitVec.ofInt 64 ux := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x8]
      have hs16_x9  : s16.getReg .x9  = BitVec.ofInt 64 vx := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x9]
      have hs16_x18 : s16.getReg .x18 = BitVec.ofInt 64 uy := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x18]
      have hs16_x19 : s16.getReg .x19 = BitVec.ofInt 64 vy := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x19]
      have hs16_x20 : s16.getReg .x20 = s.getReg .x20 := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x20]
      have hs16_x29 : s16.getReg .x29 = BitVec.ofInt 64 tx := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x29]
      have hs16_x30 : s16.getReg .x30 = BitVec.ofInt 64 ty := by rw [hs16_r, hs15_r _ (by decide) (by decide) (by decide), hs11_x30]
      have hs16_x31 : s16.getReg .x31 = BitVec.ofInt 64 (-(tx^2 + ty^2)) := by rw [hs16_r, hx31_15]
      have hs16_mem : ∀ a, s16.getMem a = s.getMem a := fun a => by rw [hs16_m, hs15_m, hs11_mem]
      have hs15_x20 : s15.getReg .x20 = s.getReg .x20 := by rw [hs15_r _ (by decide) (by decide) (by decide), hs11_x20]
      have hn_nn : 0 ≤ tx^2 + ty^2 := by positivity
      have htx22 : tx < (2^22 : Int) := lt_trans htx_ok.2 (by exact_mod_cast ho22)
      have hn_lt64 : tx^2 + ty^2 < 2^64 := sq_add_sq_lt_pow64 htx_ok.1 htx22 hty_ok.1 hty_ok.2
      by_cases hskip : (s15.getReg .x31).toNat ≤ (s15.getReg .x20).toNat
      · have hult_f : (s15.getReg .x20).ult (s15.getReg .x31) = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt]; exact Nat.not_lt.mpr hskip
        obtain ⟨fin, rtail, hfa0, hfr, hfm, hfpc_lt, hfpc_eq⟩ := step_tail (pc16_f hult_f) hs16_a0
        have hfx20' : fin.getReg .x20 = s.getReg .x20 := by rw [hfr _ (by decide), hs16_x20]
        have hfmem' : ∀ a, fin.getMem a = s.getMem a := fun a => by rw [hfm, hs16_mem]
        refine ⟨fin, (r0_16.thenDo rtail).weaken (by decide) (by decide), ?_, hfa0,
          by rw [hfr _ (by decide), hs16_a1], by rw [hfr _ (by decide), hs16_x5],
          by rw [hfr _ (by decide), hs16_x8], by rw [hfr _ (by decide), hs16_x9],
          by rw [hfr _ (by decide), hs16_x18], by rw [hfr _ (by decide), hs16_x19], hfpc_lt, hfpc_eq⟩
        rcases hbest with ⟨hb0, hball⟩ | ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos, hbx20, hbm0, hbm1, hball⟩
        · left
          refine ⟨by rw [hfx20', hb0], fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hball i hlt
          · intro _ _ _ _
            rw [hs15_x20, hb0, hx31_15] at hskip
            exact norm_eq_zero_of_neg_le_zero hn_nn hn_lt64 hskip
        · right
          refine ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos,
            by rw [hfx20', hbx20], by rw [hfmem', hbm0], by rw [hfmem', hbm1], fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hball i hlt
          · intro _ _ _ _
            by_cases hn0 : tx^2 + ty^2 = 0
            · exact Or.inl hn0
            · right
              have hn1 : 1 ≤ tx^2 + ty^2 := by linarith only [Int.add_one_le_of_lt (lt_of_le_of_ne hn_nn (Ne.symm hn0))]
              have hbn_lt : bx^2 + by_^2 < 2^64 :=
                sq_add_sq_lt_pow64 hbx0 (lt_trans hbx1 (by exact_mod_cast ho22)) hby0 hby1
              rw [hs15_x20, hbx20, hx31_15] at hskip
              exact norm_le_of_neg_le hbpos hbn_lt hn1 hn_lt64 hskip
      · have hult_t : (s15.getReg .x20).ult (s15.getReg .x31) = true := by
          rw [BitVec.ult_iff_toNat_lt]; exact Nat.lt_of_not_ge hskip
        have hn1 : 1 ≤ tx^2 + ty^2 := by
          by_contra hlt1
          have hn0 : tx^2 + ty^2 = 0 := le_antisymm (by linarith only [hlt1]) hn_nn
          have h31 : (s15.getReg .x31).toNat = 0 := by
            rw [hx31_15, show -(tx^2 + ty^2) = 0 by linarith only [hn0]]; decide
          exact hskip (h31 ▸ Nat.zero_le _)
        obtain ⟨s19, r16_19, pc19, hs19_x20, hs19_m0, hs19_m1, hs19_r⟩ :=
          step_store (pc16_t hult_t) hs16_a1 hs16_x29 hs16_x30 hs16_x31 halign hhi hp0 hp1
        obtain ⟨fin, rtail, hfa0, hfr, hfm, hfpc_lt, hfpc_eq⟩ :=
          step_tail pc19 (by rw [hs19_r _ (by decide), hs16_a0])
        refine ⟨fin, ((r0_16.thenDo r16_19).thenDo rtail).weaken (by decide) (by decide), ?_, hfa0,
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_a1],
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_x5],
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_x8],
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_x9],
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_x18],
          by rw [hfr _ (by decide), hs19_r _ (by decide), hs16_x19], hfpc_lt, hfpc_eq⟩
        right
        refine ⟨c0, c1, tx, ty, rfl, rfl, htx_ok.1, htx_ok.2, hty_ok.1, hty_ok.2, hn1,
          by rw [hfr _ (by decide), hs19_x20], by rw [hfm, hs19_m0], by rw [hfm, hs19_m1], fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · intro h1 h2 h3 h4
          rcases hbest with ⟨_, hball⟩ | ⟨_, _, bx, by_, _, _, hbx0, hbx1, hby0, hby1, hbpos, hbx20, _, _, hball⟩
          · exact Or.inl (hball i hlt h1 h2 h3 h4)
          · rcases hball i hlt h1 h2 h3 h4 with hz | hle
            · exact Or.inl hz
            · right
              have hbn_lt : bx^2 + by_^2 < 2^64 :=
                sq_add_sq_lt_pow64 hbx0 (lt_trans hbx1 (by exact_mod_cast ho22)) hby0 hby1
              rw [hs15_x20, hbx20, hx31_15] at hskip
              exact le_trans (le_of_lt (norm_lt_of_neg_gt hbpos hbn_lt hn1 hn_lt64 hskip)) hle
        · intro _ _ _ _; exact Or.inr le_rfl
    · have hbeq_f : (s10.getReg .x7 == s10.getReg .x30) = false := by
        rw [Bool.eq_false_iff, ne_eq, hbeq_ty]; exact hty_ok
      obtain ⟨fin, rtail, hfa0, hfr, hfm, hfpc_lt, hfpc_eq⟩ := step_tail (pc11_f hbeq_f) hs11_a0
      have hfx20' : fin.getReg .x20 = s.getReg .x20 := by rw [hfr _ (by decide), hs11_x20]
      have hfmem' : ∀ a, fin.getMem a = s.getMem a := fun a => by rw [hfm, hs11_mem]
      refine ⟨fin, (r0_11.thenDo rtail).weaken (by decide) (by decide), ?_, hfa0,
        by rw [hfr _ (by decide), hs11_a1], by rw [hfr _ (by decide), hs11_x5],
        by rw [hfr _ (by decide), hs11_x8], by rw [hfr _ (by decide), hs11_x9],
        by rw [hfr _ (by decide), hs11_x18], by rw [hfr _ (by decide), hs11_x19], hfpc_lt, hfpc_eq⟩
      rcases hbest with ⟨hb0, hball⟩ | ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos, hbx20, hbm0, hbm1, hball⟩
      · left; refine ⟨by rw [hfx20', hb0], fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hball i hlt
        · intro _ _ h3 h4; exact absurd ⟨h3, h4⟩ hty_ok
      · right; refine ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos,
          by rw [hfx20', hbx20], by rw [hfmem', hbm0], by rw [hfmem', hbm1], fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hball i hlt
        · intro _ _ h3 h4; exact absurd ⟨h3, h4⟩ hty_ok
  · have hult_f : (s5.getReg .x29).ult (s5.getReg .x11) = false := by
      rw [Bool.eq_false_iff, ne_eq, hult_tx]; exact htx_ok
    obtain ⟨fin, rtail, hfa0, hfr, hfm, hfpc_lt, hfpc_eq⟩ := step_tail (pc6_f hult_f) hs6_a0
    have hfx20' : fin.getReg .x20 = s.getReg .x20 := by rw [hfr _ (by decide), hs6_x20]
    have hfmem' : ∀ a, fin.getMem a = s.getMem a := fun a => by rw [hfm, hs6_mem]
    refine ⟨fin, (r06.thenDo rtail).weaken (by decide) (by decide), ?_, hfa0,
      by rw [hfr _ (by decide), hs6_a1], by rw [hfr _ (by decide), hs6_x5],
      by rw [hfr _ (by decide), hs6_x8], by rw [hfr _ (by decide), hs6_x9],
      by rw [hfr _ (by decide), hs6_x18], by rw [hfr _ (by decide), hs6_x19], hfpc_lt, hfpc_eq⟩
    rcases hbest with ⟨hb0, hball⟩ | ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos, hbx20, hbm0, hbm1, hball⟩
    · left; refine ⟨by rw [hfx20', hb0], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hball i hlt
      · intro h1 h2 _ _; exact absurd ⟨h1, h2⟩ htx_ok
    · right; refine ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos,
        by rw [hfx20', hbx20], by rw [hfmem', hbm0], by rw [hfmem', hbm1], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hball i hlt
      · intro h1 h2 _ _; exact absurd ⟨h1, h2⟩ htx_ok

/-- Run the loop for `m ≤ N` iterations (`m < N` stays at `0x1010`; `m = N` halts at `0x1064` with `x5 = 1, x10 = 0`). -/
private theorem loop_run {regions : MemoryRegions} {ux vx uy vy : Int} {outBase : Nat} {s0 : State}
    (hinv0 : LoopInv ux vx uy vy outBase 0 s0)
    (hbest0 : BestInv ux vx uy vy outBase 0 s0)
    (hfit : |ux| < 2^17 ∧ |vx| < 2^17 ∧ |uy| < 2^17 ∧ |vy| < 2^17)
    (halign : outBase % 8 = 0) (hhi : outBase + 16 ≤ MEMORY_BYTES) (ho22 : outBase < 2^22)
    (hp0 : regions.permits image (word outBase).toNat 8 true = true)
    (hp1 : regions.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∀ m ≤ N, ∃ fin, GuardedRunsLE regions image s0 fin (21 * m) (27 * m) ∧
      BestInv ux vx uy vy outBase m fin ∧
      fin.getReg .x10 = iterA0 m ∧
      (m < N → LoopInv ux vx uy vy outBase m fin) ∧
      (m = N → fin.pc = 0x1064 ∧ fin.getReg .x5 = 1#64 ∧ fin.getReg .x10 = 0#64) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨s0, GuardedRunsLE.zero _ _ _, hbest0, hinv0.a0, fun _ => hinv0, fun h => by norm_num [N] at h⟩
  | succ m ih =>
    intro hm
    have hlt : m < N := by omega
    obtain ⟨sm, rm, hbm, _, hinv_m, _⟩ := ih (by omega)
    obtain ⟨fin, rstep, hbfin, hfa0, hfa1, hfx5, hfx8, hfx9, hfx18, hfx19, hfpc_lt, hfpc_eq⟩ :=
      loop_step (hinv_m hlt) hbm hlt hfit halign hhi ho22 hp0 hp1
    refine ⟨fin, (rm.thenDo rstep).weaken (by omega) (by omega), hbfin, hfa0, ?_, ?_⟩
    · intro hlt'
      exact ⟨hfpc_lt hlt', hfa0, hfa1, hfx8, hfx9, hfx18, hfx19⟩
    · intro heq
      have hm_eq : m = N - 1 := by omega
      have hfx5_1 : fin.getReg .x5 = 1#64 := by
        rw [hfx5, hm_eq, unpackC1_last]; rfl
      have hfa0_0 : fin.getReg .x10 = 0#64 := by rw [hfa0, heq, iterA0_end]; rfl
      exact ⟨hfpc_eq heq, hfx5_1, hfa0_0⟩

/-- Unified 4-load prefix (insns 0..3: 4 steps, 4 cycles) for both `k = 1` and `k = 2`. -/
private theorem step_loads {regions : MemoryRegions} {s0 : State} {ux vx uy vy : Int} {outBase : Nat}
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word outBase)
    (hx20 : s0.getReg .x20 = 0)
    (hm0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8))  = BitVec.ofInt 64 ux)
    (hm1 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 vx)
    (hm2 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 uy)
    (hm3 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 vy)
    (hld0 : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat  8 false = true)
    (hld1 : regions.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true)
    (hld2 : regions.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true)
    (hld3 : regions.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true) :
    ∃ s4, GuardedRunsLE regions image s0 s4 4 4 ∧
      LoopInv ux vx uy vy outBase 0 s4 ∧
      BestInv ux vx uy vy outBase 0 s4 := by
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.LD .x9 .x10 16)
  let s3 := execInstrBr s2 (.LD .x18 .x10 24)
  let s4 := execInstrBr s3 (.LD .x19 .x10 32)
  have pc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have ha0_1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have r04 : GuardedRunsLE regions image s0 s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s0 0 (.base (.LD .x8 .x10 8)) (by decide) hpc rfl)
      (by change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hld0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 1 (.base (.LD .x9 .x10 16)) (by decide) pc1 rfl)
      (by change regions.permits image (s1.getReg .x10 + 16#64).toNat 8 false = true; rw [ha0_1]; exact hld1)
      (by change (if accessValid (s1.getReg .x10 + 16#64) 8 then some s2 else none) = _
          rw [ha0_1, show word DIMENSION_INPUT_BASE + 16#64 = word (DIMENSION_INPUT_BASE + 16) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 2 (.base (.LD .x18 .x10 24)) (by decide) pc2 rfl)
      (by change regions.permits image (s2.getReg .x10 + 24#64).toNat 8 false = true; rw [ha0_2]; exact hld2)
      (by change (if accessValid (s2.getReg .x10 + 24#64) 8 then some s3 else none) = _
          rw [ha0_2, show word DIMENSION_INPUT_BASE + 24#64 = word (DIMENSION_INPUT_BASE + 24) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 3 (.base (.LD .x19 .x10 32)) (by decide) pc3 rfl)
      (by change regions.permits image (s3.getReg .x10 + 32#64).toNat 8 false = true; rw [ha0_3]; exact hld3)
      (by change (if accessValid (s3.getReg .x10 + 32#64) 8 then some s4 else none) = _
          rw [ha0_3, show word DIMENSION_INPUT_BASE + 32#64 = word (DIMENSION_INPUT_BASE + 32) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
  refine ⟨s4, r04, ⟨pc4, ha0, ha1, ?_, ?_, ?_, ?_⟩, Or.inl ⟨hx20, fun i hi => by omega⟩⟩
  · change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hm0
  · change s0.getMem (s1.getReg .x10 + 16#64) = _; rw [ha0_1]; exact hm1
  · change s0.getMem (s2.getReg .x10 + 24#64) = _; rw [ha0_2]; exact hm2
  · change s0.getMem (s3.getReg .x10 + 32#64) = _; rw [ha0_3]; exact hm3

/-- `k = 1`, `p ∈ {1, 2}` certificate run (`W = 1059143200404406277`, `S = 3392`). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 87967528 81863009)
      (some (dimensionRegions p 1 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput p 1 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 87967528 81863009 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p ≤ 17 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inl (by decide)))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide)))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide)))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  -- Zero memory at offsets +16, +24, +32 for k = 1!
  have hmem_zero : ∀ off ∈ ([16, 24, 32] : List Nat),
      s0.getMem (word (DIMENSION_INPUT_BASE + off)) = BitVec.ofInt 64 0 := by
    intro off hoff
    have hoff_ge : 16 ≤ off := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
    have hoff_le : off ≤ 32 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
    have haddr : (word (DIMENSION_INPUT_BASE + off)).toNat = DIMENSION_INPUT_BASE + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num [DIMENSION_INPUT_BASE]; omega)]
    have hdb : dataBase image = MEMORY_BYTES := by decide
    change (if DIMENSION_INPUT_BASE ≤ (word (DIMENSION_INPUT_BASE + off)).toNat ∧
        (word (DIMENSION_INPUT_BASE + off)).toNat < riscvDimensionOutputBase p 1 then _
      else if dataBase image ≤ (word (DIMENSION_INPUT_BASE + off)).toNat then _ else 0) = _
    rw [haddr, hout, hdb]
    have h1 : ¬ (DIMENSION_INPUT_BASE ≤ DIMENSION_INPUT_BASE + off ∧ DIMENSION_INPUT_BASE + off < 0x200010) := by
      norm_num [DIMENSION_INPUT_BASE]; omega
    have h2 : ¬ (MEMORY_BYTES ≤ DIMENSION_INPUT_BASE + off) := by
      norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]; omega
    simp only [h1, h2, ↓reduceIte]; rfl
  have hm0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 (basis 0 0) :=
    initial_entry_k1 hp image basis S 87967528 81863009
  have hux_abs : |basis 0 0| < 2^17 := by
    have h0 := hfit 0 0
    have h17 : (2 ^ riscvDimensionEntryBits p : Nat) ≤ 2^17 := Nat.pow_le_pow_right (by omega) hbits
    have : (basis 0 0).natAbs < 2^17 := by omega
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  obtain ⟨s4, r04, hinv0, hbest0⟩ := step_loads (regions := regs) (s0 := s0) rfl rfl
    (by change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]) rfl
    hm0 (hmem_zero 16 (by simp)) (hmem_zero 24 (by simp)) (hmem_zero 32 (by simp))
    hld0 hld1 hld2 hld3
  obtain ⟨fin, rloop, hbfin, _, _, hfin_end⟩ := loop_run hinv0 hbest0
    ⟨hux_abs, by norm_num, by norm_num, by norm_num⟩ (by decide) (by norm_num [MEMORY_BYTES]) (by decide)
    hst0 hst1 N le_rfl
  obtain ⟨fpc, fx5, fx10⟩ := hfin_end rfl
  obtain ⟨hexit, hstate, hcyc⟩ := (r04.thenDo rloop).halt_success (fuel := W)
    (fetch_of_code image fin 25 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by norm_num [W, N])
  refine ⟨hexit, ?_, le_trans hcyc (by norm_num [W, N])⟩
  have hnz : basis 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
  -- Pick target c0 = sign(basis 0 0), c1 = 0 so tx = |basis 0 0| ∈ [1, 2^17) < 0x200010!
  let c0t : Int := if 0 < basis 0 0 then 1 else -1
  have hc0t_b : -(2^18 : Int) < c0t ∧ c0t < 2^18 := by dsimp only [c0t]; split <;> omega
  have hc0t_ne : c0t ≠ 0 := by dsimp only [c0t]; split <;> omega
  have htxt : c0t * basis 0 0 + 0 * 0 = |basis 0 0| := by
    dsimp only [c0t]; split
    · rw [one_mul, mul_zero, add_zero, abs_of_pos (by assumption)]
    · rw [neg_one_mul, mul_zero, add_zero, abs_of_neg (by omega)]
  obtain ⟨t0, ht0, hc0_t0, hc1_t0⟩ := exists_targetIdx c0t 0 hc0t_b (by norm_num) (Or.inl hc0t_ne)
  rcases hbfin with ⟨_, hball⟩ | ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos, _, hbm0, _, hball⟩
  · exfalso
    have h0 := hball t0 ht0
    simp only [hc0_t0, hc1_t0] at h0
    have h1 := h0 (by rw [htxt]; exact abs_nonneg _) (by rw [htxt]; omega) (by norm_num) (by norm_num)
    rw [htxt] at h1
    have h2 : |basis 0 0|^2 = 0 := by linarith
    have h3 : |basis 0 0| = 0 := sq_eq_zero_iff.mp h2
    exact hnz (abs_eq_zero.mp h3)
  · have hby_eq : by_ = 0 := by rw [hby]; ring
    have hbx_eq : bx = c0b * basis 0 0 := by rw [hbx]; ring
    have htarget := hball t0 ht0
    simp only [hc0_t0, hc1_t0] at htarget
    have hle : bx^2 + by_^2 ≤ |basis 0 0|^2 + (c0t * 0 + 0 * 0)^2 := by
      rcases htarget (by rw [htxt]; exact abs_nonneg _) (by rw [htxt]; omega) (by norm_num) (by norm_num) with hz | hle
      · rw [htxt] at hz
        exfalso; have : |basis 0 0|^2 = 0 := by linarith
        exact hnz (abs_eq_zero.mp (sq_eq_zero_iff.mp this))
      · rw [htxt] at hle; exact hle
    have hdec : riscvDimensionOutput p 1 87967528 81863009 (execute image W s0 (some regs)).state =
        fun _ => bx := by
      funext i; fin_cases i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
        hout, hstate]
      rw [hbm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hdec]
    have hbx_nz : bx ≠ 0 := by intro h; rw [h, hby_eq] at hbpos; omega
    refine ⟨fun h => hbx_nz (congrFun h 0), ⟨fun _ => c0b, fun i => by fin_cases i; simp [hbx_eq]; ring⟩, ?_⟩
    unfold HermiteLengthBound
    have hsq : squaredNorm (fun _ : Fin 1 => bx) = bx^2 := by simp [squaredNorm]
    rw [hsq, show ((1 : Nat) : ℝ) = 1 by norm_num, inv_one, Real.rpow_one, Matrix.det_fin_one,
      Int.cast_pow, Real.sqrt_sq_eq_abs]
    simp only [← Int.cast_abs]
    have hbx_le_abs : |bx| ≤ |basis 0 0| := by
      have : bx^2 ≤ (basis 0 0)^2 := by rw [hby_eq, sq_abs] at hle; linarith
      nlinarith [sq_abs bx, sq_abs (basis 0 0), abs_nonneg bx, abs_nonneg (basis 0 0)]
    have hbx_le_r : ((|bx| : Int) : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by exact_mod_cast hbx_le_abs
    have habs_nn : (0 : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by exact_mod_cast abs_nonneg (basis 0 0)
    have hratio : (1 : ℝ) ≤ (87967528 : ℝ) / (81863009 : ℝ) := by norm_num
    norm_num only [Nat.cast_ofNat]
    nlinarith

/-- `k = 2`, `p = 2` certificate run (`W = 1059143200404406277`, `S = 3392`, `γ = 87967528/81863009`). -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image W (riscvDimensionInitial 2 image basis S 87967528 81863009)
      (some (dimensionRegions 2 2 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput 2 2 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 87967528 81863009 = 1 := by decide
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have hregs : dimensionRegions 2 2 image S 87967528 81863009 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 87967528 81863009
  set regs := dimensionRegions 2 2 image S 87967528 81863009
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200028).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200028 + 8)).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hentry : ∀ i j : Fin 2, |basis i j| < 2^17 := fun i j => by
    have h := hfit i j; rw [← Int.natCast_natAbs]; exact_mod_cast h
  obtain ⟨s4, r04, hinv0, hbest0⟩ := step_loads (regions := regs) (s0 := s0) rfl rfl
    (by change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]) rfl
    (initial_entry_k2 image basis S 87967528 81863009 0 0)
    (initial_entry_k2 image basis S 87967528 81863009 0 1)
    (initial_entry_k2 image basis S 87967528 81863009 1 0)
    (initial_entry_k2 image basis S 87967528 81863009 1 1)
    hld0 hld1 hld2 hld3
  obtain ⟨fin, rloop, hbfin, _, _, hfin_end⟩ := loop_run hinv0 hbest0
    ⟨hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1⟩ (by decide) (by norm_num [MEMORY_BYTES]) (by decide)
    hst0 hst1 N le_rfl
  obtain ⟨fpc, fx5, fx10⟩ := hfin_end rfl
  obtain ⟨hexit, hstate, hcyc⟩ := (r04.thenDo rloop).halt_success (fuel := W)
    (fetch_of_code image fin 25 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by norm_num [W, N])
  refine ⟨hexit, ?_, le_trans hcyc (by norm_num [W, N])⟩
  obtain ⟨c0t, c1t, hc0t, hc0t', hc1t, hc1t', hnet, hwx0, hwx1, hwy0, hwy1, hpos_t, h34_t⟩ :=
    exists_target_k2 basis hdet hfit
  obtain ⟨t0, ht0, hc0_t0, hc1_t0⟩ := exists_targetIdx c0t c1t ⟨hc0t, hc0t'⟩ ⟨hc1t, hc1t'⟩ hnet
  rcases hbfin with ⟨_, hball⟩ | ⟨c0b, c1b, bx, by_, hbx, hby, hbx0, hbx1, hby0, hby1, hbpos, _, hbm0, hbm1, hball⟩
  · exfalso
    have h0 := hball t0 ht0
    rw [hc0_t0, hc1_t0] at h0
    have h1 := h0 hwx0 (by omega) (by omega) (by omega)
    omega
  · have htarget := hball t0 ht0
    rw [hc0_t0, hc1_t0] at htarget
    have hle : bx^2 + by_^2 ≤ (c0t * basis 0 0 + c1t * basis 0 1)^2 + (c0t * basis 1 0 + c1t * basis 1 1)^2 := by
      rcases htarget hwx0 (by omega) (by omega) (by omega) with hz | hle
      · omega
      · exact hle
    have h34_b : 3 * (bx^2 + by_^2)^2 ≤ 4 * (basis.det)^2 := by
      have hsq : (bx^2 + by_^2)^2 ≤ ((c0t * basis 0 0 + c1t * basis 0 1)^2 + (c0t * basis 1 0 + c1t * basis 1 1)^2)^2 :=
        pow_le_pow_left₀ (by omega) hle 2
      linarith
    have hdec : riscvDimensionOutput 2 2 87967528 81863009 (execute image W s0 (some regs)).state =
        fun i => match i with | ⟨0, _⟩ => bx | ⟨1, _⟩ => by_ := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
          hout, hstate]
        rw [hbm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero,
          hout, hstate]
        rw [hbm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hdec]
    have hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => bx | ⟨1, _⟩ => by_) := by
      refine ⟨fun j => match j with | ⟨0, _⟩ => c0b | ⟨1, _⟩ => c1b, fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two, hbx, hby] <;> ring
    exact hermite_of_sq_le basis bx by_ hlat hbpos h34_b

end HermiteSVP.Enum26
