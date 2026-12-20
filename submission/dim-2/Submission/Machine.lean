import Submission.Input
import Submission.Existence

namespace HermiteSVP.Enum23

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- 23-instruction `scratchBase`-step bounded RV64IM SVP solver (`S = 3296`, `γ = 9057/100`). -/
def image : Image := ⟨[
  0x00853403, --  0: 0x1000 ld    x8,  8(x10)
  0x01053483, --  1: 0x1004 ld    x9,  16(x10)
  0x01853903, --  2: 0x1008 ld    x18, 24(x10)
  0x02053983, --  3: 0x100c ld    x19, 32(x10)
  0x0155529b, --  4: 0x1010 srliw x5,  x10, 21
  0x43255313, --  5: 0x1014 srai  x6,  x10, 50
  0x028283b3, --  6: 0x1018 mul   x7,  x5,  x8
  0x02930e33, --  7: 0x101c mul   x28, x6,  x9
  0x01c38eb3, --  8: 0x1020 add   x29, x7,  x28
  0x032283b3, --  9: 0x1024 mul   x7,  x5,  x18
  0x03330e33, -- 10: 0x1028 mul   x28, x6,  x19
  0x01c38f33, -- 11: 0x102c add   x30, x7,  x28
  0x03de83b3, -- 12: 0x1030 mul   x7,  x29, x29
  0x03ef0e33, -- 13: 0x1034 mul   x28, x30, x30
  0x01c38fb3, -- 14: 0x1038 add   x31, x7,  x28
  0x41f00fb3, -- 15: 0x103c sub   x31, x0,  x31
  0x01fa7863, -- 16: 0x1040 bgeu  x20, x31, +16
  0x000f8a13, -- 17: 0x1044 addi  x20, x31, 0
  0x01d5b023, -- 18: 0x1048 sd    x29, 0(x11)
  0x01e5b423, -- 19: 0x104c sd    x30, 8(x11)
  0x40f50533, -- 20: 0x1050 sub   x10, x10, x15
  0xfa051ee3, -- 21: 0x1054 bne   x10, x0, -68
  0x00000073  -- 22: 0x1058 ecall
], []⟩

private abbrev word := BitVec.ofNat 64

/-- Exact iteration counts until `(0x200000 - N * step) mod 2^64 = 0`. -/
def STEP_K1 : Nat := 0x200018
def STEP_K2 : Nat := 0x200038
def N_K1 : Nat := 86068785243226112
def N_K2 : Nat := 396684406592110592

def iterA0 (step t : Nat) : BitVec 64 :=
  word DIMENSION_INPUT_BASE - word t * word step

theorem iterA0_zero (step : Nat) : iterA0 step 0 = word DIMENSION_INPUT_BASE := by
  simp [iterA0]

theorem iterA0_succ (step t : Nat) : iterA0 step (t + 1) = iterA0 step t - word step := by
  simp only [iterA0, word, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.sub_sub]

theorem iterA0_k1_end : iterA0 STEP_K1 N_K1 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [iterA0, word, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num [DIMENSION_INPUT_BASE, STEP_K1, N_K1]

theorem iterA0_k2_end : iterA0 STEP_K2 N_K2 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [iterA0, word, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num [DIMENSION_INPUT_BASE, STEP_K2, N_K2]

private theorem bv_eq_of_sub_eq_zero {a b : BitVec 64} (h : a - b = 0) : a = b := by
  calc a = a - b + b := (BitVec.sub_add_cancel a b).symm
    _ = 0 + b := by rw [h]
    _ = b := BitVec.zero_add b

theorem iterA0_k1_last : iterA0 STEP_K1 (N_K1 - 1) = word STEP_K1 := by
  have h := iterA0_succ STEP_K1 (N_K1 - 1)
  rw [show N_K1 - 1 + 1 = N_K1 by norm_num [N_K1], iterA0_k1_end] at h
  exact bv_eq_of_sub_eq_zero h.symm

theorem iterA0_k2_last : iterA0 STEP_K2 (N_K2 - 1) = word STEP_K2 := by
  have h := iterA0_succ STEP_K2 (N_K2 - 1)
  rw [show N_K2 - 1 + 1 = N_K2 by norm_num [N_K2], iterA0_k2_end] at h
  exact bv_eq_of_sub_eq_zero h.symm

theorem iterA0_k1_ne_zero {t : Nat} (ht : t < N_K1) : iterA0 STEP_K1 t ≠ 0 := by
  intro hz
  have hsub : (t * STEP_K1) % 2^64 = DIMENSION_INPUT_BASE := by
    have heq : word t * word STEP_K1 = word DIMENSION_INPUT_BASE :=
      (bv_eq_of_sub_eq_zero hz).symm
    have hnat := congrArg BitVec.toNat heq
    rw [← BitVec.ofNat_mul] at hnat
    simp only [word, BitVec.toNat_ofNat] at hnat
    have hlt : DIMENSION_INPUT_BASE < 2^64 := by norm_num [DIMENSION_INPUT_BASE]
    rw [Nat.mod_eq_of_lt hlt] at hnat
    exact hnat
  have h8 : (t * 262147) % 2^61 = 262144 := by
    have hmul : (8 * (t * 262147)) % (8 * 2^61) = 8 * 262144 := by
      have h1 : 8 * (t * 262147) = t * STEP_K1 := by
        rw [show STEP_K1 = 262147 * 8 by rfl, Nat.mul_comm 8, Nat.mul_assoc]
      have h2 : 8 * 2^61 = 2^64 := by norm_num
      have h3 : 8 * 262144 = DIMENSION_INPUT_BASE := by norm_num [DIMENSION_INPUT_BASE]
      rw [h1, h2, h3]; exact hsub
    rw [Nat.mul_mod_mul_left] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hmul
  have hinv : (262147 * 1508539077728053931) % 2^61 = 1 := by
    rw [show 262147 * 1508539077728053931 = 1 + 171503 * 2^61 by norm_num,
      Nat.add_mul_mod_self_right]; norm_num
  have hN : (262144 * 1508539077728053931) % 2^61 = N_K1 := by
    rw [show 262144 * 1508539077728053931 = N_K1 + 171501 * 2^61 by norm_num [N_K1],
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by norm_num [N_K1])]
  have ht_eq : t % 2^61 = N_K1 := by
    calc t % 2^61 = (t * ((262147 * 1508539077728053931) % 2^61)) % 2^61 := by rw [hinv, Nat.mul_one]
      _ = ((t * 262147) % 2^61 * 1508539077728053931) % 2^61 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod,
            Nat.mod_eq_of_lt (by norm_num : 1508539077728053931 < 2^61)]
      _ = (262144 * 1508539077728053931) % 2^61 := by rw [h8]
      _ = N_K1 := hN
  have hlt61 : N_K1 < 2^61 := by norm_num [N_K1]
  rw [Nat.mod_eq_of_lt (ht.trans hlt61)] at ht_eq
  exact Nat.ne_of_lt ht ht_eq

theorem iterA0_k2_ne_zero {t : Nat} (ht : t < N_K2) : iterA0 STEP_K2 t ≠ 0 := by
  intro hz
  have hsub : (t * STEP_K2) % 2^64 = DIMENSION_INPUT_BASE := by
    have heq : word t * word STEP_K2 = word DIMENSION_INPUT_BASE :=
      (bv_eq_of_sub_eq_zero hz).symm
    have hnat := congrArg BitVec.toNat heq
    rw [← BitVec.ofNat_mul] at hnat
    simp only [word, BitVec.toNat_ofNat] at hnat
    have hlt : DIMENSION_INPUT_BASE < 2^64 := by norm_num [DIMENSION_INPUT_BASE]
    rw [Nat.mod_eq_of_lt hlt] at hnat
    exact hnat
  have h8 : (t * 262151) % 2^61 = 262144 := by
    have hmul : (8 * (t * 262151)) % (8 * 2^61) = 8 * 262144 := by
      have h1 : 8 * (t * 262151) = t * STEP_K2 := by
        rw [show STEP_K2 = 262151 * 8 by rfl, Nat.mul_comm 8, Nat.mul_assoc]
      have h2 : 8 * 2^61 = 2^64 := by norm_num
      have h3 : 8 * 262144 = DIMENSION_INPUT_BASE := by norm_num [DIMENSION_INPUT_BASE]
      rw [h1, h2, h3]; exact hsub
    rw [Nat.mul_mod_mul_left] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hmul
  have hinv : (262151 * 1590361519925194167) % 2^61 = 1 := by
    rw [show 262151 * 1590361519925194167 = 1 + 180808 * 2^61 by norm_num,
      Nat.add_mul_mod_self_right]; norm_num
  have hN : (262144 * 1590361519925194167) % 2^61 = N_K2 := by
    rw [show 262144 * 1590361519925194167 = N_K2 + 180803 * 2^61 by norm_num [N_K2],
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by norm_num [N_K2])]
  have ht_eq : t % 2^61 = N_K2 := by
    calc t % 2^61 = (t * ((262151 * 1590361519925194167) % 2^61)) % 2^61 := by rw [hinv, Nat.mul_one]
      _ = ((t * 262151) % 2^61 * 1590361519925194167) % 2^61 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod,
            Nat.mod_eq_of_lt (by norm_num : 1590361519925194167 < 2^61)]
      _ = (262144 * 1590361519925194167) % 2^61 := by rw [h8]
      _ = N_K2 := hN
  have hlt61 : N_K2 < 2^61 := by norm_num [N_K2]
  rw [Nat.mod_eq_of_lt (ht.trans hlt61)] at ht_eq
  exact Nat.ne_of_lt ht ht_eq

/-- Single-wrap coverage at `k = 2`: every nonzero `(c0, c1)` with `0 ≤ c0 ≤ 2047` and `|c1| ≤ 2047`
is visited at some iteration `t < N_K2`. -/
theorem exists_targetIdx_k2 (c0 c1 : Int) (hc0 : 0 ≤ c0 ∧ c0 ≤ 2047)
    (hc1 : -2047 ≤ c1 ∧ c1 ≤ 2047) (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    ∃ t < N_K2, unpackC0 (iterA0 STEP_K2 t) = c0 ∧ unpackC1 (iterA0 STEP_K2 t) = c1 := by
  let topNat : Nat := if 0 ≤ c1 then c1.toNat else (16384 + c1).toNat
  have htop_lt : topNat < 16384 := by dsimp only [topNat]; split <;> omega
  let c0Nat : Nat := c0.toNat
  have hc0_lt : c0Nat < 2048 := by omega
  let base0 : Nat := topNat * 2^50 + c0Nat * 2^21
  let b : Nat := if base0 % STEP_K2 ≥ 1 ∧ base0 % STEP_K2 ≤ 56 then 1 else 0
  let base : Nat := base0 + b * 2^32
  have hrem_ok : base % STEP_K2 = 0 ∨ base % STEP_K2 ≥ 57 := by
    dsimp only [base, b]
    by_cases hbad : base0 % STEP_K2 ≥ 1 ∧ base0 % STEP_K2 ≤ 56
    · rw [if_pos hbad, Nat.one_mul, Nat.add_mod]
      have hr32 : 2^32 % STEP_K2 = 1982520 := by norm_num [STEP_K2]
      rw [hr32]
      have hlt : base0 % STEP_K2 + 1982520 < STEP_K2 := by
        have h2 : base0 % STEP_K2 ≤ 56 := hbad.2
        have hd : STEP_K2 = 2097208 := rfl
        omega
      rw [Nat.mod_eq_of_lt hlt]
      right; have := hbad.1; omega
    · rw [if_neg hbad, Nat.zero_mul, Nat.add_zero]
      omega
  let addLow : Nat := if base % STEP_K2 = 0 then 0 else STEP_K2 - base % STEP_K2
  have haddLow_lt : addLow < 2^21 := by
    dsimp only [addLow]
    rcases hrem_ok with h0 | h57
    · rw [if_pos h0]; norm_num
    · rw [if_neg (by omega)]
      have hd : STEP_K2 = 2097208 := rfl
      omega
  let z : Nat := base + addLow
  have hz_dvd : STEP_K2 ∣ z := by
    dsimp only [z, addLow]
    by_cases h0 : base % STEP_K2 = 0
    · rw [if_pos h0, Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero h0
    · rw [if_neg h0]
      apply Nat.dvd_of_mod_eq_zero
      have hlt : base % STEP_K2 < STEP_K2 := Nat.mod_lt _ (by norm_num [STEP_K2])
      have hpos : 0 < base % STEP_K2 := Nat.pos_of_ne_zero h0
      have hsub_lt : STEP_K2 - base % STEP_K2 < STEP_K2 := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]
  have hz_pos : 0 < z := by
    have hbase_pos : 0 < base0 := by
      dsimp only [base0]
      rcases hne with h | h
      · have hc0p : 0 < c0Nat := by dsimp only [c0Nat]; omega
        exact Nat.add_pos_right _ (Nat.mul_pos hc0p (by norm_num))
      · have htopp : 0 < topNat := by dsimp only [topNat]; split <;> omega
        exact Nat.add_pos_left (Nat.mul_pos htopp (by norm_num)) _
    exact Nat.lt_of_lt_of_le hbase_pos (by dsimp only [z, base]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hb1 : b ≤ 1 := by dsimp only [b]; split <;> omega
  have hz_lt64 : z < 2^64 := by
    have h1 : topNat * 2^50 ≤ 16383 * 2^50 := Nat.mul_le_mul_right _ (by omega)
    have h2 : c0Nat * 2^21 ≤ 2047 * 2^21 := Nat.mul_le_mul_right _ (by omega)
    have h3 : b * 2^32 ≤ 1 * 2^32 := Nat.mul_le_mul_right _ hb1
    have h4 : 16383 * 2^50 + 2047 * 2^21 + 1 * 2^32 + 2^21 < 2^64 := by norm_num
    have hz_eq : z = topNat * 2^50 + c0Nat * 2^21 + b * 2^32 + addLow := rfl
    linarith
  let m : Nat := z / STEP_K2
  have hm_eq : m * STEP_K2 = z := Nat.div_mul_cancel hz_dvd
  have hm_pos : 1 ≤ m := by
    have hlt : STEP_K2 ≤ z := Nat.le_of_dvd hz_pos hz_dvd
    exact (Nat.le_div_iff_mul_le (by norm_num [STEP_K2])).mpr (by simpa using hlt)
  have hm_lt : m < N_K2 := by
    have h1 : m ≤ 2^64 / STEP_K2 := Nat.div_le_div_right (Nat.le_of_lt hz_lt64)
    have h2 : 2^64 / STEP_K2 < N_K2 := by norm_num [STEP_K2, N_K2]
    exact Nat.lt_of_le_of_lt h1 h2
  have ha0 : iterA0 STEP_K2 (N_K2 - m) = word z := by
    have heq : iterA0 STEP_K2 (N_K2 - m) = iterA0 STEP_K2 N_K2 + word m * word STEP_K2 := by
      simp only [iterA0, word]
      have hN : N_K2 = (N_K2 - m) + m := by omega
      conv_rhs => rw [hN, BitVec.ofNat_add, BitVec.add_mul, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [heq, iterA0_k2_end, show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_add,
      ← BitVec.ofNat_mul, hm_eq]
  have hz_toNat : (word z).toNat = z := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hz_lt64)
  refine ⟨N_K2 - m, by omega, ?_, ?_⟩
  · rw [ha0]
    unfold unpackC0
    rw [hz_toNat]
    have hmod32 : z % 2^32 = c0Nat * 2^21 + addLow := by
      dsimp only [z, base, base0]
      have h1 : topNat * 2^50 + c0Nat * 2^21 + b * 2^32 + addLow =
          (c0Nat * 2^21 + addLow) + (topNat * 2^18 + b) * 2^32 := by
        have h50 : 2^50 = 2^18 * 2^32 := by norm_num
        rw [h50]; ring
      have hlt32 : c0Nat * 2^21 + addLow < 2^32 := by
        have : c0Nat * 2^21 ≤ 2047 * 2^21 := Nat.mul_le_mul_right _ (by omega)
        have : 2047 * 2^21 + 2^21 = 2^32 := by norm_num
        linarith
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    rw [hmod32]
    have hdiv : (c0Nat * 2^21 + addLow) / 2^21 = c0Nat := by
      rw [Nat.mul_comm c0Nat, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt haddLow_lt, Nat.add_zero]
    rw [hdiv]
    dsimp only [c0Nat]; omega
  · rw [ha0]
    unfold unpackC1
    have hrem50_lt : c0Nat * 2^21 + b * 2^32 + addLow < 2^50 := by
      have h2 : c0Nat * 2^21 ≤ 2047 * 2^21 := Nat.mul_le_mul_right _ (by omega)
      have h3 : b * 2^32 ≤ 1 * 2^32 := Nat.mul_le_mul_right _ hb1
      have h4 : 2047 * 2^21 + 1 * 2^32 + 2^21 < 2^50 := by norm_num
      linarith
    have hdiv50 : z / 2^50 = topNat := by
      have hz_eq : z = topNat * 2^50 + (c0Nat * 2^21 + b * 2^32 + addLow) := by
        dsimp only [z, base, base0]; ring
      rw [hz_eq, Nat.mul_comm topNat, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hrem50_lt, Nat.add_zero]
    have htoInt : (word z).toInt = if z < 2^63 then (z : Int) else (z : Int) - 2^64 := by
      rw [BitVec.toInt_eq_toNat_cond, hz_toNat]
      by_cases h : z < 2^63
      · rw [if_pos (by linarith), if_pos h]
      · rw [if_neg (by linarith), if_neg h]; norm_num
    rw [htoInt]
    by_cases hc1_nn : 0 ≤ c1
    · have htop_eq : topNat = c1.toNat := if_pos hc1_nn
      have hz63 : z < 2^63 := by
        have h1 : topNat * 2^50 ≤ 2047 * 2^50 := Nat.mul_le_mul_right _ (by rw [htop_eq]; omega)
        have h2 : 2047 * 2^50 + 2^50 < 2^63 := by norm_num
        have hz_eq : z = topNat * 2^50 + (c0Nat * 2^21 + b * 2^32 + addLow) := by
          dsimp only [z, base, base0]; ring
        linarith
      rw [if_pos hz63]
      have : (z : Int) / 2^50 = (topNat : Int) := by exact_mod_cast hdiv50
      rw [this, htop_eq]; omega
    · have htop_eq : topNat = (16384 + c1).toNat := if_neg hc1_nn
      have htop_ge : 8192 ≤ topNat := by rw [htop_eq]; omega
      have hz63 : ¬ z < 2^63 := by
        have h1 : 8192 * 2^50 ≤ topNat * 2^50 := Nat.mul_le_mul_right _ htop_ge
        have h2 : 8192 * 2^50 = 2^63 := by norm_num
        have h3 : topNat * 2^50 ≤ z := by
          dsimp only [z, base, base0]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        linarith
      rw [if_neg hz63]
      have hmod50 : z % 2^50 < 2^50 := Nat.mod_lt _ (by norm_num)
      have hrem : (z : Int) = (topNat : Int) * 2^50 + (z % 2^50 : Nat) := by
        have h := Nat.div_add_mod z (2^50)
        rw [hdiv50, Nat.mul_comm] at h
        exact_mod_cast h.symm
      have hsub : (z : Int) - 2^64 = ((z % 2^50 : Nat) : Int) + ((topNat : Int) - 16384) * 2^50 := by
        rw [hrem]; ring
      rw [hsub, Int.add_mul_ediv_right _ _ (by norm_num : (2^50 : Int) ≠ 0),
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hmod50), zero_add, htop_eq]
      omega

/-! ## Memory access and loop invariant -/

private structure ProgramAccess (outBase : Nat) (regions : MemoryRegions) : Prop where
  load0 : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true
  load1 : regions.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true
  load2 : regions.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true
  load3 : regions.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true
  store0 : regions.permits image (word outBase).toNat 8 true = true
  store1 : regions.permits image (word (outBase + 8)).toNat 8 true = true

private theorem permits_of_in (regions : MemoryRegions) (addr : Nat) (store : Bool)
    (hlt : addr < 2^64)
    (h : regionContains regions.input addr 8 = true ∨
         regionContains regions.output addr 8 = true ∨
         regionContains regions.scratch addr 8 = true) :
    regions.permits image (word addr).toNat 8 store = true := by
  have hw : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  rw [hw]
  rcases h with h | h | h <;> simp [MemoryRegions.permits, h]

private theorem access_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) :
    ProgramAccess (riscvDimensionOutputBase p 1) (dimensionRegions p 1 image 3296 9057 100) := by
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 9057 100 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hregs : dimensionRegions p 1 image 3296 9057 100 =
      { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, iw, ow]
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by
    simp [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, iw]
  rw [hregs, hout]
  exact ⟨
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide)),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inl (by decide))),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide))),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide))),
    permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide))),
    permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))⟩

private theorem access_k2 :
    ProgramAccess (riscvDimensionOutputBase 2 2) (dimensionRegions 2 2 image 3296 9057 100) := by
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 9057 100 = 1 := by decide
  have hregs : dimensionRegions 2 2 image 3296 9057 100 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by
    simp [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, iw]
  rw [hregs, hout]
  exact ⟨
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide)),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide)),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide)),
    permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide)),
    permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide))),
    permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))⟩

private theorem accessValid_of_nat {addr : Nat} (hlt : addr + 8 ≤ MEMORY_BYTES) (hal : addr % 8 = 0) :
    accessValid (word addr) 8 = true := by
  have h64 : addr < 2^64 := by unfold MEMORY_BYTES at hlt; omega
  have hnat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, hlt, hal]

private structure LoopInv (ux vx uy vy : Int) (outBase step : Nat) (t : Nat) (s : State) : Prop where
  pc : s.pc = 0x1010
  a0 : s.getReg .x10 = iterA0 step t
  a1 : s.getReg .x11 = word outBase
  a5 : s.getReg .x15 = word step
  rux : s.getReg .x8 = BitVec.ofInt 64 ux
  rvx : s.getReg .x9 = BitVec.ofInt 64 vx
  ruy : s.getReg .x18 = BitVec.ofInt 64 uy
  rvy : s.getReg .x19 = BitVec.ofInt 64 vy
  best_valid :
    (s.getReg .x20 = 0 ∧ ∀ i < t,
      let c0 := unpackC0 (iterA0 step i)
      let c1 := unpackC1 (iterA0 step i)
      (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2 = 0) ∨
    (∃ bx by_ : Int, ∃ c0b c1b : Int,
      bx = c0b * ux + c1b * vx ∧ by_ = c0b * uy + c1b * vy ∧
      (c0b ≠ 0 ∨ c1b ≠ 0) ∧
      0 < bx^2 + by_^2 ∧ bx^2 + by_^2 < 2^63 ∧
      -2^63 ≤ bx ∧ bx < 2^63 ∧ -2^63 ≤ by_ ∧ by_ < 2^63 ∧
      s.getReg .x20 = BitVec.ofInt 64 (-(bx^2 + by_^2)) ∧
      s.getMem (word outBase) = BitVec.ofInt 64 bx ∧
      s.getMem (word (outBase + 8)) = BitVec.ofInt 64 by_ ∧
      ∀ i < t,
        let c0 := unpackC0 (iterA0 step i)
        let c1 := unpackC1 (iterA0 step i)
        let n := (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2
        n = 0 ∨ bx^2 + by_^2 ≤ n)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem out_ne (outBase : Nat) (hlt : outBase + 16 ≤ 2^64) :
    word outBase ≠ word (outBase + 8) := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outBase < 2^64),
    Nat.mod_eq_of_lt (by omega : outBase + 8 < 2^64)] at h
  omega

/-- Instructions 4..5 (`srliw x5, x10, 21; srai x6, x10, 50`). -/
private theorem step_decode {regions : MemoryRegions} {s : State} {a0 : Word}
    (hpc : s.pc = 0x1010) (ha0 : s.getReg .x10 = a0) :
    ∃ s2, GuardedRunsLE regions image s s2 2 2 ∧
      s2.pc = 0x1018 ∧
      s2.getReg .x5 = BitVec.ofInt 64 (unpackC0 a0) ∧
      s2.getReg .x6 = BitVec.ofInt 64 (unpackC1 a0) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s2.getReg r = s.getReg r) ∧
      (∀ a, s2.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.SRLIW .x5 .x10 21)
  let s2 := execInstrBr s1 (.SRAI .x6 .x10 50)
  have pc1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have r : GuardedRunsLE regions image s s2 2 2 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 4 (.base (.SRLIW .x5 .x10 21)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 5 (.base (.SRAI .x6 .x10 50)) (by decide) pc1 rfl) rfl rfl)
  refine ⟨s2, r, pc2, ?_, ?_, ?_, fun _ => rfl⟩
  · change (((s.getReg .x10).truncate 32 : BitVec 32) >>> 21).signExtend 64 = _
    rw [ha0]; exact srliw21_eq_ofInt _
  · change (s.getReg .x10).sshiftRight 50 = _
    rw [ha0]; exact srai50_eq_ofInt _
  · intro r hr5 hr6
    simp [s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, hr5, hr6]

/-- Instructions 6..8 (`mul x7, x5, x8; mul x28, x6, x9; add x29, x7, x28`). -/
private theorem step_tx {regions : MemoryRegions} {s : State} {c0 c1 ux vx : Int}
    (hpc : s.pc = 0x1018)
    (hx5 : s.getReg .x5 = BitVec.ofInt 64 c0) (hx6 : s.getReg .x6 = BitVec.ofInt 64 c1)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 ux) (hx9 : s.getReg .x9 = BitVec.ofInt 64 vx) :
    ∃ s3, GuardedRunsLE regions image s s3 3 5 ∧
      s3.pc = 0x1024 ∧
      s3.getReg .x29 = BitVec.ofInt 64 (c0 * ux + c1 * vx) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r) ∧
      (∀ a, s3.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x5 .x8)
  let s2 := execInstrBr s1 (.MUL .x28 .x6 .x9)
  let s3 := execInstrBr s2 (.ADD .x29 .x7 .x28)
  have pc1 : s1.pc = 0x101c := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1020 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1024 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 6 (.base (.MUL .x7 .x5 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 7 (.base (.MUL .x28 .x6 .x9)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 8 (.base (.ADD .x29 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_, fun _ => rfl⟩
  · change s.getReg .x5 * s.getReg .x8 + s.getReg .x6 * s.getReg .x9 = _
    rw [hx5, hx6, hx8, hx9, ofInt_mul, ofInt_mul, ofInt_add]
  · intro r h7 h28 h29
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h29]

/-- Instructions 9..11 (`mul x7, x5, x18; mul x28, x6, x19; add x30, x7, x28`). -/
private theorem step_ty {regions : MemoryRegions} {s : State} {c0 c1 uy vy : Int}
    (hpc : s.pc = 0x1024)
    (hx5 : s.getReg .x5 = BitVec.ofInt 64 c0) (hx6 : s.getReg .x6 = BitVec.ofInt 64 c1)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 uy) (hx19 : s.getReg .x19 = BitVec.ofInt 64 vy) :
    ∃ s3, GuardedRunsLE regions image s s3 3 5 ∧
      s3.pc = 0x1030 ∧
      s3.getReg .x30 = BitVec.ofInt 64 (c0 * uy + c1 * vy) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x30 → s3.getReg r = s.getReg r) ∧
      (∀ a, s3.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x5 .x18)
  let s2 := execInstrBr s1 (.MUL .x28 .x6 .x19)
  let s3 := execInstrBr s2 (.ADD .x30 .x7 .x28)
  have pc1 : s1.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x102c := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1030 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 9 (.base (.MUL .x7 .x5 .x18)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 10 (.base (.MUL .x28 .x6 .x19)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 11 (.base (.ADD .x30 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_, fun _ => rfl⟩
  · change s.getReg .x5 * s.getReg .x18 + s.getReg .x6 * s.getReg .x19 = _
    rw [hx5, hx6, hx18, hx19, ofInt_mul, ofInt_mul, ofInt_add]
  · intro r h7 h28 h30
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h30]

/-- Instructions 12..15 (`mul x7, x29, x29; mul x28, x30, x30; add x31, x7, x28; sub x31, x0, x31`). -/
private theorem step_norm {regions : MemoryRegions} {s : State} {tx ty : Int}
    (hpc : s.pc = 0x1030)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 tx) (hx30 : s.getReg .x30 = BitVec.ofInt 64 ty) :
    ∃ s4, GuardedRunsLE regions image s s4 4 6 ∧
      s4.pc = 0x1040 ∧
      s4.getReg .x31 = BitVec.ofInt 64 (-(tx^2 + ty^2)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x31 → s4.getReg r = s.getReg r) ∧
      (∀ a, s4.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.MUL .x7 .x29 .x29)
  let s2 := execInstrBr s1 (.MUL .x28 .x30 .x30)
  let s3 := execInstrBr s2 (.ADD .x31 .x7 .x28)
  let s4 := execInstrBr s3 (.SUB .x31 .x0 .x31)
  have pc1 : s1.pc = 0x1034 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x103c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1040 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 12 (.base (.MUL .x7 .x29 .x29)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 13 (.base (.MUL .x28 .x30 .x30)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 14 (.base (.ADD .x31 .x7 .x28)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 15 (.base (.SUB .x31 .x0 .x31)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_, fun _ => rfl⟩
  · change 0#64 - (s.getReg .x29 * s.getReg .x29 + s.getReg .x30 * s.getReg .x30) = _
    rw [hx29, hx30, ofInt_mul, ofInt_mul, ofInt_add,
      show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ofInt_sub]
    congr 1; ring
  · intro r h7 h28 h31
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h31]

private theorem le_of_neg_norm_ge {a b : Int} (ha0 : 0 < a) (ha63 : a < 2^63)
    (hb0 : 0 < b) (hb63 : b < 2^63)
    (h : (BitVec.ofInt 64 (-a)).toNat ≥ (BitVec.ofInt 64 (-b)).toNat) : a ≤ b := by
  rw [ofInt_neg_norm_toNat (by omega) ha63, ofInt_neg_norm_toNat (by omega) hb63,
    if_neg (by omega), if_neg (by omega)] at h
  have h1 : (2^64 - b : Int) ≤ (2^64 - a : Int) := by
    have := Int.ofNat_le.mpr h
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    exact this
  linarith

private theorem lt_of_neg_norm_lt {a b : Int} (ha0 : 0 < a) (ha63 : a < 2^63)
    (hb0 : 0 < b) (hb63 : b < 2^63)
    (h : (BitVec.ofInt 64 (-a)).toNat < (BitVec.ofInt 64 (-b)).toNat) : b < a := by
  rw [ofInt_neg_norm_toNat (by omega) ha63, ofInt_neg_norm_toNat (by omega) hb63,
    if_neg (by omega), if_neg (by omega)] at h
  have h1 : (2^64 - a : Int) < (2^64 - b : Int) := by
    have := Int.ofNat_lt.mpr h
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    exact this
  linarith

private theorem eq_zero_of_neg_norm_le_zero {n : Int} (h0 : 0 ≤ n) (hlt : n < 2^63)
    (h : (0 : BitVec 64).toNat ≥ (BitVec.ofInt 64 (-n)).toNat) : n = 0 := by
  by_contra hnz
  rw [ofInt_neg_norm_toNat h0 hlt, if_neg hnz] at h
  have hpos : (0 : Int) < 2^64 - n := by linarith [show (2^63 : Int) < 2^64 by norm_num]
  have hnat : 0 < (2^64 - n).toNat := by omega
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  omega

private theorem lincomb_bounds {c0 c1 ux vx uy vy : Int}
    (hc0 : 0 ≤ c0 ∧ c0 ≤ 2047) (hc1 : -8192 ≤ c1 ∧ c1 ≤ 8191)
    (hfit : |ux| ≤ 131071 ∧ |vx| ≤ 131071 ∧ |uy| ≤ 131071 ∧ |vy| ≤ 131071) :
    let tx := c0 * ux + c1 * vx
    let ty := c0 * uy + c1 * vy
    (-2^63 ≤ tx ∧ tx < 2^63) ∧ (-2^63 ≤ ty ∧ ty < 2^63) ∧
    0 ≤ tx^2 + ty^2 ∧ tx^2 + ty^2 < 2^63 := by
  intro tx ty
  have h1 : |c0| ≤ 2047 := abs_le.mpr ⟨by omega, hc0.2⟩
  have h2 : |c1| ≤ 8192 := abs_le.mpr ⟨hc1.1, by omega⟩
  have htx_b : |tx| ≤ 10239 * 131071 := by
    calc |c0 * ux + c1 * vx| ≤ |c0 * ux| + |c1 * vx| := abs_add_le _ _
      _ = |c0| * |ux| + |c1| * |vx| := by rw [abs_mul, abs_mul]
      _ ≤ 2047 * 131071 + 8192 * 131071 :=
          add_le_add (mul_le_mul h1 hfit.1 (abs_nonneg _) (by norm_num))
                     (mul_le_mul h2 hfit.2.1 (abs_nonneg _) (by norm_num))
      _ = 10239 * 131071 := by ring
  have hty_b : |ty| ≤ 10239 * 131071 := by
    calc |c0 * uy + c1 * vy| ≤ |c0 * uy| + |c1 * vy| := abs_add_le _ _
      _ = |c0| * |uy| + |c1| * |vy| := by rw [abs_mul, abs_mul]
      _ ≤ 2047 * 131071 + 8192 * 131071 :=
          add_le_add (mul_le_mul h1 hfit.2.2.1 (abs_nonneg _) (by norm_num))
                     (mul_le_mul h2 hfit.2.2.2 (abs_nonneg _) (by norm_num))
      _ = 10239 * 131071 := by ring
  have hlim1 : (10239 * 131071 : Int) < 2^63 := by norm_num
  have hlim2 : 2 * (10239 * 131071 : Int)^2 < 2^63 := by norm_num
  have hx2 : tx^2 ≤ (10239 * 131071)^2 := by
    rw [← sq_abs tx]; exact pow_le_pow_left₀ (abs_nonneg _) htx_b 2
  have hy2 : ty^2 ≤ (10239 * 131071)^2 := by
    rw [← sq_abs ty]; exact pow_le_pow_left₀ (abs_nonneg _) hty_b 2
  rw [abs_le] at htx_b hty_b
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by positivity, by linarith⟩

/-- Single iteration of the 23-instruction loop: executes in at most 18 steps / 24 cycles. -/
private theorem loop_step {ux vx uy vy : Int} {outBase step t N : Nat} {s : State}
    {regions : MemoryRegions}
    (acc : ProgramAccess outBase regions)
    (hout_al : outBase % 8 = 0) (hout_lt : outBase + 16 ≤ MEMORY_BYTES)
    (hfit : |ux| ≤ 131071 ∧ |vx| ≤ 131071 ∧ |uy| ≤ 131071 ∧ |vy| ≤ 131071)
    (ht : t < N) (hinv : LoopInv ux vx uy vy outBase step t s)
    (hnext_nz : t + 1 < N → iterA0 step (t + 1) ≠ 0)
    (hnext_z : t + 1 = N → iterA0 step (t + 1) = 0) :
    ∃ next, GuardedRunsLE regions image s next 18 24 ∧
      (t + 1 < N → LoopInv ux vx uy vy outBase step (t + 1) next) ∧
      (t + 1 = N → next.pc = 0x1058 ∧ next.getReg .x10 = 0 ∧
        next.getReg .x5 = BitVec.ofInt 64 (unpackC0 (iterA0 step t)) ∧
        ((next.getReg .x20 = 0 ∧ ∀ i < N,
          let c0 := unpackC0 (iterA0 step i)
          let c1 := unpackC1 (iterA0 step i)
          (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2 = 0) ∨
        (∃ bx by_ : Int, ∃ c0b c1b : Int,
          bx = c0b * ux + c1b * vx ∧ by_ = c0b * uy + c1b * vy ∧
          (c0b ≠ 0 ∨ c1b ≠ 0) ∧
          0 < bx^2 + by_^2 ∧ bx^2 + by_^2 < 2^63 ∧
          -2^63 ≤ bx ∧ bx < 2^63 ∧ -2^63 ≤ by_ ∧ by_ < 2^63 ∧
          next.getMem (word outBase) = BitVec.ofInt 64 bx ∧
          next.getMem (word (outBase + 8)) = BitVec.ofInt 64 by_ ∧
          ∀ i < N,
            let c0 := unpackC0 (iterA0 step i)
            let c1 := unpackC1 (iterA0 step i)
            let n := (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2
            n = 0 ∨ bx^2 + by_^2 ≤ n))) := by
  let c0 : Int := unpackC0 (iterA0 step t)
  let c1 : Int := unpackC1 (iterA0 step t)
  let tx : Int := c0 * ux + c1 * vx
  let ty : Int := c0 * uy + c1 * vy
  let n  : Int := tx^2 + ty^2
  obtain ⟨sd, rd, pcd, hdx5, hdx6, hdreg, hdmem⟩ := step_decode hinv.pc hinv.a0
  obtain ⟨sx, rx, pcx, hsx29, hxreg, hxmem⟩ := step_tx pcd hdx5 hdx6
    (by rw [hdreg .x8 (by decide) (by decide)]; exact hinv.rux)
    (by rw [hdreg .x9 (by decide) (by decide)]; exact hinv.rvx)
  obtain ⟨sy, ry, pcy, hsy30, hyreg, hymem⟩ := step_ty pcx
    (by rw [hxreg .x5 (by decide) (by decide) (by decide)]; exact hdx5)
    (by rw [hxreg .x6 (by decide) (by decide) (by decide)]; exact hdx6)
    (by rw [hxreg .x18 (by decide) (by decide) (by decide), hdreg .x18 (by decide) (by decide)]; exact hinv.ruy)
    (by rw [hxreg .x19 (by decide) (by decide) (by decide), hdreg .x19 (by decide) (by decide)]; exact hinv.rvy)
  obtain ⟨s12, rn, pc12, hs12_x31, hnreg, hnmem⟩ := step_norm pcy
    (by rw [hyreg .x29 (by decide) (by decide) (by decide)]; exact hsx29)
    hsy30
  let s13 := execInstrBr s12 (.BGEU .x20 .x31 16)
  have r_pre : GuardedRunsLE regions image s s13 13 19 :=
    (rd.thenDo rx |>.thenDo ry |>.thenDo rn |>.thenDo
      (GuardedRunsLE.ordinary (fetch_of_code image s12 16 (.base (.BGEU .x20 .x31 16)) (by decide) pc12 rfl) rfl rfl))

  have hc0_b := unpackC0_bounds (iterA0 step t)
  have hc1_b := unpackC1_bounds (iterA0 step t)
  obtain ⟨htx_i64, hty_i64, hn_nn, hn_lt⟩ := lincomb_bounds hc0_b hc1_b hfit

  have hs12_x5 : s12.getReg .x5 = BitVec.ofInt 64 c0 := by
    rw [hnreg .x5 (by decide) (by decide) (by decide), hyreg .x5 (by decide) (by decide) (by decide),
      hxreg .x5 (by decide) (by decide) (by decide)]; exact hdx5
  have hs12_x29 : s12.getReg .x29 = BitVec.ofInt 64 tx := by
    rw [hnreg .x29 (by decide) (by decide) (by decide), hyreg .x29 (by decide) (by decide) (by decide)]; exact hsx29
  have hs12_x30 : s12.getReg .x30 = BitVec.ofInt 64 ty := by
    rw [hnreg .x30 (by decide) (by decide) (by decide)]; exact hsy30
  have hs12_x20 : s12.getReg .x20 = s.getReg .x20 := by
    rw [hnreg .x20 (by decide) (by decide) (by decide), hyreg .x20 (by decide) (by decide) (by decide),
      hxreg .x20 (by decide) (by decide) (by decide), hdreg .x20 (by decide) (by decide)]
  have hs12_x10 : s12.getReg .x10 = iterA0 step t := by
    rw [hnreg .x10 (by decide) (by decide) (by decide), hyreg .x10 (by decide) (by decide) (by decide),
      hxreg .x10 (by decide) (by decide) (by decide), hdreg .x10 (by decide) (by decide)]; exact hinv.a0
  have hs12_x11 : s12.getReg .x11 = word outBase := by
    rw [hnreg .x11 (by decide) (by decide) (by decide), hyreg .x11 (by decide) (by decide) (by decide),
      hxreg .x11 (by decide) (by decide) (by decide), hdreg .x11 (by decide) (by decide)]; exact hinv.a1
  have hs12_x15 : s12.getReg .x15 = word step := by
    rw [hnreg .x15 (by decide) (by decide) (by decide), hyreg .x15 (by decide) (by decide) (by decide),
      hxreg .x15 (by decide) (by decide) (by decide), hdreg .x15 (by decide) (by decide)]; exact hinv.a5
  have hs12_x8 : s12.getReg .x8 = BitVec.ofInt 64 ux := by
    rw [hnreg .x8 (by decide) (by decide) (by decide), hyreg .x8 (by decide) (by decide) (by decide),
      hxreg .x8 (by decide) (by decide) (by decide), hdreg .x8 (by decide) (by decide)]; exact hinv.rux
  have hs12_x9 : s12.getReg .x9 = BitVec.ofInt 64 vx := by
    rw [hnreg .x9 (by decide) (by decide) (by decide), hyreg .x9 (by decide) (by decide) (by decide),
      hxreg .x9 (by decide) (by decide) (by decide), hdreg .x9 (by decide) (by decide)]; exact hinv.rvx
  have hs12_x18 : s12.getReg .x18 = BitVec.ofInt 64 uy := by
    rw [hnreg .x18 (by decide) (by decide) (by decide), hyreg .x18 (by decide) (by decide) (by decide),
      hxreg .x18 (by decide) (by decide) (by decide), hdreg .x18 (by decide) (by decide)]; exact hinv.ruy
  have hs12_x19 : s12.getReg .x19 = BitVec.ofInt 64 vy := by
    rw [hnreg .x19 (by decide) (by decide) (by decide), hyreg .x19 (by decide) (by decide) (by decide),
      hxreg .x19 (by decide) (by decide) (by decide), hdreg .x19 (by decide) (by decide)]; exact hinv.rvy
  have hs12_mem : ∀ a, s12.getMem a = s.getMem a := fun a => by
    rw [hnmem, hymem, hxmem, hdmem]

  -- Tail helper from any state `st` at pc = 0x1050 matching registers
  have tail : ∀ (st : State), st.pc = 0x1050 →
      st.getReg .x10 = iterA0 step t →
      st.getReg .x11 = word outBase →
      st.getReg .x15 = word step →
      st.getReg .x5 = BitVec.ofInt 64 c0 →
      st.getReg .x8 = BitVec.ofInt 64 ux →
      st.getReg .x9 = BitVec.ofInt 64 vx →
      st.getReg .x18 = BitVec.ofInt 64 uy →
      st.getReg .x19 = BitVec.ofInt 64 vy →
      ∃ fin, GuardedRunsLE regions image st fin 2 2 ∧
        fin.getReg .x10 = iterA0 step (t + 1) ∧
        fin.getReg .x11 = word outBase ∧
        fin.getReg .x15 = word step ∧
        fin.getReg .x5 = BitVec.ofInt 64 c0 ∧
        fin.getReg .x8 = BitVec.ofInt 64 ux ∧
        fin.getReg .x9 = BitVec.ofInt 64 vx ∧
        fin.getReg .x18 = BitVec.ofInt 64 uy ∧
        fin.getReg .x19 = BitVec.ofInt 64 vy ∧
        fin.getReg .x20 = st.getReg .x20 ∧
        (∀ a, fin.getMem a = st.getMem a) ∧
        (t + 1 < N → fin.pc = 0x1010) ∧
        (t + 1 = N → fin.pc = 0x1058) := by
    intro st hpc ha0 ha1 ha5 hx5 hx8 hx9 hx18 hx19
    let st1 := execInstrBr st (.SUB .x10 .x10 .x15)
    let fin := execInstrBr st1 (.BNE .x10 .x0 (-68))
    have hpc1 : st1.pc = 0x1054 := by change st.pc + 4 = _; rw [hpc]; rfl
    have hst1_a0 : st1.getReg .x10 = iterA0 step (t + 1) := by
      change st.getReg .x10 - st.getReg .x15 = _
      rw [ha0, ha5, iterA0_succ]
    have rtail : GuardedRunsLE regions image st fin 2 2 :=
      (GuardedRunsLE.ordinary (fetch_of_code image st 20 (.base (.SUB .x10 .x10 .x15)) (by decide) hpc rfl) rfl rfl)
      |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image st1 21 (.base (.BNE .x10 .x0 (-68))) (by decide) hpc1 rfl) rfl rfl)
    have hfin_reg : ∀ r, fin.getReg r = st1.getReg r := fun r => by
      dsimp [fin, execInstrBr]; split <;> simp
    have hfin_mem : ∀ a, fin.getMem a = st.getMem a := fun a => by
      dsimp [fin, execInstrBr]; split <;> simp [st1, execInstrBr]
    refine ⟨fin, rtail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfin_mem, ?_, ?_⟩
    · rw [hfin_reg]; exact hst1_a0
    · rw [hfin_reg]; exact ha1
    · rw [hfin_reg]; exact ha5
    · rw [hfin_reg]; exact hx5
    · rw [hfin_reg]; exact hx8
    · rw [hfin_reg]; exact hx9
    · rw [hfin_reg]; exact hx18
    · rw [hfin_reg]; exact hx19
    · rw [hfin_reg]; rfl
    · intro hltN
      have hne0 := hnext_nz hltN
      have hbne : (iterA0 step (t + 1) != 0) = true := bne_iff_ne.mpr hne0
      simp only [fin, execInstrBr, hst1_a0, show st1.getReg .x0 = 0 from rfl, hbne,
        ↓reduceIte, MachineState.setPC, hpc1]
      rfl
    · intro heqN
      have hz0 := hnext_z heqN
      simp only [fin, execInstrBr, hst1_a0, hz0, show st1.getReg .x0 = 0 from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, MachineState.setPC, hpc1]
      rfl

  -- Case split on BGEU x20, x31, +16
  by_cases hskip : (s12.getReg .x20).toNat ≥ (s12.getReg .x31).toNat
  · -- Branch taken: jump directly to 0x1050 (15 steps, 21 cycles ≤ 18 steps, 24 cycles)
    have hs13_pc : s13.pc = 0x1050 := by
      have hnot : ¬(s12.getReg .x20).ult (s12.getReg .x31) = true := by
        rw [BitVec.ult_iff_toNat_lt]; omega
      dsimp [s13, execInstrBr]
      rw [if_pos hnot, MachineState.setPC, pc12]; rfl
    have hs13_reg : ∀ r, s13.getReg r = s12.getReg r := fun r => by
      dsimp [s13, execInstrBr]; split <;> simp
    have hs13_mem : ∀ a, s13.getMem a = s.getMem a := fun a => by
      dsimp [s13, execInstrBr]; split <;> simp [hs12_mem]
    obtain ⟨fin, rtail, hfa0, hfa1, hfa5, hfx5, hfx8, hfx9, hfx18, hfx19, hfx20, hfmem, hfpc_lt, hfpc_eq⟩ :=
      tail s13 hs13_pc (by rw [hs13_reg]; exact hs12_x10) (by rw [hs13_reg]; exact hs12_x11)
        (by rw [hs13_reg]; exact hs12_x15) (by rw [hs13_reg]; exact hs12_x5)
        (by rw [hs13_reg]; exact hs12_x8) (by rw [hs13_reg]; exact hs12_x9)
        (by rw [hs13_reg]; exact hs12_x18) (by rw [hs13_reg]; exact hs12_x19)
    have hfx20' : fin.getReg .x20 = s.getReg .x20 := by rw [hfx20, hs13_reg, hs12_x20]
    have hfmem' : ∀ a, fin.getMem a = s.getMem a := fun a => by rw [hfmem, hs13_mem]
    have hbest_pres :
        (fin.getReg .x20 = 0 ∧ ∀ i < t + 1,
          let c0 := unpackC0 (iterA0 step i); let c1 := unpackC1 (iterA0 step i)
          (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2 = 0) ∨
        (∃ bx by_ : Int, ∃ c0b c1b : Int,
          bx = c0b * ux + c1b * vx ∧ by_ = c0b * uy + c1b * vy ∧ (c0b ≠ 0 ∨ c1b ≠ 0) ∧
          0 < bx^2 + by_^2 ∧ bx^2 + by_^2 < 2^63 ∧
          -2^63 ≤ bx ∧ bx < 2^63 ∧ -2^63 ≤ by_ ∧ by_ < 2^63 ∧
          fin.getReg .x20 = BitVec.ofInt 64 (-(bx^2 + by_^2)) ∧
          fin.getMem (word outBase) = BitVec.ofInt 64 bx ∧
          fin.getMem (word (outBase + 8)) = BitVec.ofInt 64 by_ ∧
          ∀ i < t + 1,
            let c0 := unpackC0 (iterA0 step i); let c1 := unpackC1 (iterA0 step i)
            let nv := (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2
            nv = 0 ∨ bx^2 + by_^2 ≤ nv) := by
      rcases hinv.best_valid with ⟨h20z, hall0⟩ | ⟨bx, by_, c0b, c1b, hbx, hby, hneb, hbn0, hbn63, hbxlo, hbxhi, hbylo, hbyhi, h20eq, hm0, hm1, hall⟩
      · left
        rw [hfx20']
        refine ⟨h20z, fun i hi => ?_⟩
        by_cases hit : i < t
        · exact hall0 i hit
        · have hieq : i = t := by omega
          subst hieq
          rw [hs12_x20, h20z, hs12_x31] at hskip
          exact eq_zero_of_neg_norm_le_zero hn_nn hn_lt hskip
      · right
        refine ⟨bx, by_, c0b, c1b, hbx, hby, hneb, hbn0, hbn63, hbxlo, hbxhi, hbylo, hbyhi,
          by rw [hfx20', h20eq], by rw [hfmem', hm0], by rw [hfmem', hm1], fun i hi => ?_⟩
        by_cases hit : i < t
        · exact hall i hit
        · have hieq : i = t := by omega
          subst hieq
          by_cases hnz : n = 0
          · exact Or.inl hnz
          · right
            rw [hs12_x20, h20eq, hs12_x31] at hskip
            exact le_of_neg_norm_ge hbn0 hbn63 (lt_of_le_of_ne hn_nn (Ne.symm hnz)) hn_lt hskip
    refine ⟨fin, (r_pre.thenDo rtail).weaken (by omega) (by omega), ?_, ?_⟩
    · intro hltN
      exact ⟨hfpc_lt hltN, hfa0, hfa1, hfa5, hfx8, hfx9, hfx18, hfx19, hbest_pres⟩
    · intro heqN
      refine ⟨hfpc_eq heqN, by rw [hfa0, hnext_z heqN], hfx5, ?_⟩
      rcases hbest_pres with ⟨h20z, hall0⟩ | ⟨bx, by_, c0b, c1b, hbx, hby, hneb, hbn0, hbn63, hbxlo, hbxhi, hbylo, hbyhi, _, hm0, hm1, hall⟩
      · left; exact ⟨h20z, by simpa [heqN] using hall0⟩
      · right; exact ⟨bx, by_, c0b, c1b, hbx, hby, hneb, hbn0, hbn63, hbxlo, hbxhi, hbylo, hbyhi, hm0, hm1, by simpa [heqN] using hall⟩
  · -- Branch not taken: update best (x20), store tx to 0(x11), store ty to 8(x11)
    have hlt_u : (s12.getReg .x20).toNat < (s12.getReg .x31).toNat := by omega
    have hs13_pc : s13.pc = 0x1044 := by
      have hult : (s12.getReg .x20).ult (s12.getReg .x31) = true :=
        BitVec.ult_iff_toNat_lt.mpr hlt_u
      dsimp [s13, execInstrBr]
      rw [if_neg (by simp [hult]), MachineState.setPC, pc12]; rfl
    have hs13_reg : ∀ r, s13.getReg r = s12.getReg r := fun r => by
      dsimp [s13, execInstrBr]; split <;> simp
    have hs13_mem : ∀ a, s13.getMem a = s.getMem a := fun a => by
      dsimp [s13, execInstrBr]; split <;> simp [hs12_mem]
    let s14 := execInstrBr s13 (.ADDI .x20 .x31 0)
    let s15 := execInstrBr s14 (.SD .x11 .x29 0)
    let s16 := execInstrBr s15 (.SD .x11 .x30 8)
    have pc14 : s14.pc = 0x1048 := by change s13.pc + 4 = _; rw [hs13_pc]; rfl
    have pc15 : s15.pc = 0x104c := by change s14.pc + 4 = _; rw [pc14]; rfl
    have pc16 : s16.pc = 0x1050 := by change s15.pc + 4 = _; rw [pc15]; rfl
    have ha1_14 : s14.getReg .x11 = word outBase := by change s13.getReg .x11 = _; rw [hs13_reg]; exact hs12_x11
    have ha1_15 : s15.getReg .x11 = word outBase := ha1_14
    have hst0_ok : accessValid (s14.getReg .x11 + 0#64) 8 = true := by
      rw [BitVec.add_zero, ha1_14]; exact accessValid_of_nat (by omega) hout_al
    have haddr1 : s15.getReg .x11 + 8#64 = word (outBase + 8) := by
      rw [ha1_15]; change word outBase + word 8 = _; rw [← BitVec.ofNat_add]
    have hst1_ok : accessValid (s15.getReg .x11 + 8#64) 8 = true := by
      rw [haddr1]; exact accessValid_of_nat (by omega) (by omega)
    have r_upd : GuardedRunsLE regions image s13 s16 3 3 :=
      (GuardedRunsLE.ordinary (fetch_of_code image s13 17 (.base (.ADDI .x20 .x31 0)) (by decide) hs13_pc rfl) rfl rfl)
      |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s14 18 (.base (.SD .x11 .x29 0)) (by decide) pc14 rfl)
        (by change regions.permits image (s14.getReg .x11 + 0#64).toNat 8 true = true
            rw [BitVec.add_zero, ha1_14]; exact acc.store0)
        (by change (if accessValid (s14.getReg .x11 + 0#64) 8 then some s15 else none) = _; rw [hst0_ok]; rfl))
      |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s15 19 (.base (.SD .x11 .x30 8)) (by decide) pc15 rfl)
        (by change regions.permits image (s15.getReg .x11 + 8#64).toNat 8 true = true
            rw [haddr1]; exact acc.store1)
        (by change (if accessValid (s15.getReg .x11 + 8#64) 8 then some s16 else none) = _; rw [hst1_ok]; rfl))
    obtain ⟨fin, rtail, hfa0, hfa1, hfa5, hfx5, hfx8, hfx9, hfx18, hfx19, hfx20, hfmem, hfpc_lt, hfpc_eq⟩ :=
      tail s16 pc16 (by change s13.getReg .x10 = _; rw [hs13_reg]; exact hs12_x10)
        ha1_15 (by change s13.getReg .x15 = _; rw [hs13_reg]; exact hs12_x15)
        (by change s13.getReg .x5 = _; rw [hs13_reg]; exact hs12_x5)
        (by change s13.getReg .x8 = _; rw [hs13_reg]; exact hs12_x8)
        (by change s13.getReg .x9 = _; rw [hs13_reg]; exact hs12_x9)
        (by change s13.getReg .x18 = _; rw [hs13_reg]; exact hs12_x18)
        (by change s13.getReg .x19 = _; rw [hs13_reg]; exact hs12_x19)
    have hn_pos : 0 < n := by
      by_contra hle0
      have hnz : n = 0 := le_antisymm (not_lt.mp hle0) hn_nn
      rw [hs12_x31, ofInt_neg_norm_toNat hn_nn hn_lt, if_pos hnz] at hlt_u
      omega
    have hne_c : c0 ≠ 0 ∨ c1 ≠ 0 := by
      by_contra h
      push_neg at h
      have : n = 0 := by dsimp only [n, tx, ty]; rw [h.1, h.2]; ring
      omega
    have hfx20' : fin.getReg .x20 = BitVec.ofInt 64 (-n) := by
      rw [hfx20]
      change s13.getReg .x31 + 0#64 = _
      rw [BitVec.add_zero, hs13_reg, hs12_x31]
    have hfm0 : fin.getMem (word outBase) = BitVec.ofInt 64 tx := by
      rw [hfmem]
      change ((s14.setMem (s14.getReg .x11 + 0#64) (s14.getReg .x29)).setMem
        (s15.getReg .x11 + 8#64) (s15.getReg .x30)).getMem (word outBase) = _
      rw [readMem_writeMem, haddr1, if_neg (out_ne outBase (by unfold MEMORY_BYTES at hout_lt; omega)),
        readMem_writeMem, BitVec.add_zero, ha1_14, if_pos rfl]
      change s13.getReg .x29 = _; rw [hs13_reg]; exact hs12_x29
    have hfm1 : fin.getMem (word (outBase + 8)) = BitVec.ofInt 64 ty := by
      rw [hfmem]
      change ((s14.setMem (s14.getReg .x11 + 0#64) (s14.getReg .x29)).setMem
        (s15.getReg .x11 + 8#64) (s15.getReg .x30)).getMem (word (outBase + 8)) = _
      rw [readMem_writeMem, haddr1, if_pos rfl]
      change s13.getReg .x30 = _; rw [hs13_reg]; exact hs12_x30
    have hall_new : ∀ i < t + 1,
        let c0i := unpackC0 (iterA0 step i); let c1i := unpackC1 (iterA0 step i)
        let ni := (c0i * ux + c1i * vx)^2 + (c0i * uy + c1i * vy)^2
        ni = 0 ∨ n ≤ ni := by
      intro i hi
      by_cases hit : i < t
      · rcases hinv.best_valid with ⟨_, hall0⟩ | ⟨bx, by_, _, _, _, _, _, hbn0, hbn63, _, _, _, _, h20eq, _, _, hall⟩
        · exact Or.inl (hall0 i hit)
        · rcases hall i hit with hz | hge
          · exact Or.inl hz
          · right
            rw [hs12_x20, h20eq, hs12_x31] at hlt_u
            exact (le_of_lt (lt_of_neg_norm_lt hbn0 hbn63 hn_pos hn_lt hlt_u)).trans hge
      · have hieq : i = t := by omega
        subst hieq; exact Or.inr le_rfl
    refine ⟨fin, (r_pre.thenDo r_upd |>.thenDo rtail).weaken (by omega) (by omega), ?_, ?_⟩
    · intro hltN
      exact ⟨hfpc_lt hltN, hfa0, hfa1, hfa5, hfx8, hfx9, hfx18, hfx19,
        Or.inr ⟨tx, ty, c0, c1, rfl, rfl, hne_c, hn_pos, hn_lt, htx_i64.1, htx_i64.2,
          hty_i64.1, hty_i64.2, hfx20', hfm0, hfm1, hall_new⟩⟩
    · intro heqN
      refine ⟨hfpc_eq heqN, by rw [hfa0, hnext_z heqN], hfx5, Or.inr ?_⟩
      exact ⟨tx, ty, c0, c1, rfl, rfl, hne_c, hn_pos, hn_lt, htx_i64.1, htx_i64.2,
        hty_i64.1, hty_i64.2, hfm0, hfm1, by simpa [heqN] using hall_new⟩

/-- Run `t` iterations (`0 ≤ t < N`) maintaining `LoopInv`. -/
private theorem loop_prefix {ux vx uy vy : Int} {outBase step N : Nat} {s0 : State}
    {regions : MemoryRegions}
    (acc : ProgramAccess outBase regions)
    (hout_al : outBase % 8 = 0) (hout_lt : outBase + 16 ≤ MEMORY_BYTES)
    (hfit : |ux| ≤ 131071 ∧ |vx| ≤ 131071 ∧ |uy| ≤ 131071 ∧ |vy| ≤ 131071)
    (hinv0 : LoopInv ux vx uy vy outBase step 0 s0)
    (hstep_nz : ∀ i < N, iterA0 step i ≠ 0)
    (hstep_z : iterA0 step N = 0) :
    ∀ t < N, ∃ st, GuardedRunsLE regions image s0 st (18 * t) (24 * t) ∧
      LoopInv ux vx uy vy outBase step t st := by
  intro t
  induction t with
  | zero => intro _; exact ⟨s0, GuardedRunsLE.zero _ _ _, hinv0⟩
  | succ t ih =>
    intro ht
    obtain ⟨sm, hm, him⟩ := ih (by omega)
    obtain ⟨sn, hn, hinv', _⟩ := loop_step acc hout_al hout_lt hfit (by omega) him
      (fun h => hstep_nz (t + 1) h) (fun h => h ▸ hstep_z)
    exact ⟨sn, by simpa only [Nat.mul_succ] using hm.thenDo hn, hinv' ht⟩

/-- Execute the 4 entry loads and all `N` loop iterations, halting with `ECALL`. -/
private theorem execute_full {ux vx uy vy : Int} {outBase step N W : Nat} {s0 : State}
    {regions : MemoryRegions}
    (acc : ProgramAccess outBase regions)
    (hout_al : outBase % 8 = 0) (hout_lt : outBase + 16 ≤ MEMORY_BYTES)
    (hfit : |ux| ≤ 131071 ∧ |vx| ≤ 131071 ∧ |uy| ≤ 131071 ∧ |vy| ≤ 131071)
    (hN_pos : 0 < N) (hW : 4 + 24 * N + 1 ≤ W)
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word outBase)
    (ha5 : s0.getReg .x15 = word step)
    (hx20 : s0.getReg .x20 = 0)
    (hm0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 ux)
    (hm1 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 vx)
    (hm2 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 uy)
    (hm3 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 vy)
    (hstep_nz : ∀ i < N, iterA0 step i ≠ 0)
    (hstep_z : iterA0 step N = 0)
    (hlast_c0 : unpackC0 (iterA0 step (N - 1)) = 1) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧ res.cycles ≤ W ∧
      ((res.state.getReg .x20 = 0 ∧ ∀ i < N,
          let c0 := unpackC0 (iterA0 step i); let c1 := unpackC1 (iterA0 step i)
          (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2 = 0) ∨
       (∃ bx by_ : Int, ∃ c0b c1b : Int,
          bx = c0b * ux + c1b * vx ∧ by_ = c0b * uy + c1b * vy ∧ (c0b ≠ 0 ∨ c1b ≠ 0) ∧
          0 < bx^2 + by_^2 ∧ bx^2 + by_^2 < 2^63 ∧
          -2^63 ≤ bx ∧ bx < 2^63 ∧ -2^63 ≤ by_ ∧ by_ < 2^63 ∧
          res.state.getMem (word outBase) = BitVec.ofInt 64 bx ∧
          res.state.getMem (word (outBase + 8)) = BitVec.ofInt 64 by_ ∧
          ∀ i < N,
            let c0 := unpackC0 (iterA0 step i); let c1 := unpackC1 (iterA0 step i)
            let n := (c0 * ux + c1 * vx)^2 + (c0 * uy + c1 * vy)^2
            n = 0 ∨ bx^2 + by_^2 ≤ n)) := by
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
  have r_loads : GuardedRunsLE regions image s0 s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s0 0 (.base (.LD .x8 .x10 8)) (by decide) hpc rfl)
      (by change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true
          rw [ha0]; exact acc.load0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 1 (.base (.LD .x9 .x10 16)) (by decide) pc1 rfl)
      (by change regions.permits image (s1.getReg .x10 + 16#64).toNat 8 false = true
          rw [ha0_1]; exact acc.load1)
      (by change (if accessValid (s1.getReg .x10 + 16#64) 8 then some s2 else none) = _
          rw [ha0_1, show word DIMENSION_INPUT_BASE + 16#64 = word (DIMENSION_INPUT_BASE + 16) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 2 (.base (.LD .x18 .x10 24)) (by decide) pc2 rfl)
      (by change regions.permits image (s2.getReg .x10 + 24#64).toNat 8 false = true
          rw [ha0_2]; exact acc.load2)
      (by change (if accessValid (s2.getReg .x10 + 24#64) 8 then some s3 else none) = _
          rw [ha0_2, show word DIMENSION_INPUT_BASE + 24#64 = word (DIMENSION_INPUT_BASE + 24) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 3 (.base (.LD .x19 .x10 32)) (by decide) pc3 rfl)
      (by change regions.permits image (s3.getReg .x10 + 32#64).toNat 8 false = true
          rw [ha0_3]; exact acc.load3)
      (by change (if accessValid (s3.getReg .x10 + 32#64) 8 then some s4 else none) = _
          rw [ha0_3, show word DIMENSION_INPUT_BASE + 32#64 = word (DIMENSION_INPUT_BASE + 32) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
  have hinv0 : LoopInv ux vx uy vy outBase step 0 s4 := by
    refine ⟨pc4, by rw [iterA0_zero]; exact ha0, ha1, ha5, ?_, ?_, ?_, ?_, Or.inl ⟨hx20, fun _ h => by omega⟩⟩
    · change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hm0
    · change s0.getMem (s0.getReg .x10 + 16#64) = _; rw [ha0]; exact hm1
    · change s0.getMem (s0.getReg .x10 + 24#64) = _; rw [ha0]; exact hm2
    · change s0.getMem (s0.getReg .x10 + 32#64) = _; rw [ha0]; exact hm3
  obtain ⟨sp, hrp, hinvp⟩ := loop_prefix acc hout_al hout_lt hfit hinv0 hstep_nz hstep_z (N - 1) (by omega)
  obtain ⟨sf, hrf, _, hfin⟩ := loop_step (N := N) acc hout_al hout_lt hfit (by omega) hinvp
    (fun h => False.elim (by omega)) (fun _ => by rw [show N - 1 + 1 = N by omega]; exact hstep_z)
  obtain ⟨hfpc, hfa0, hfx5, hpost⟩ := hfin (by omega)
  have hrun : GuardedRunsLE regions image s0 sf (4 + 18 * N) (4 + 24 * N) := by
    have h1 := r_loads.thenDo hrp |>.thenDo hrf
    have hst : 4 + 18 * (N - 1) + 18 = 4 + 18 * N := by
      rw [Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN_pos]
    have hcy : 4 + 24 * (N - 1) + 24 = 4 + 24 * N := by
      rw [Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN_pos]
    exact h1.weaken (le_of_eq hst) (le_of_eq hcy)
  have hfx5_1 : sf.getReg .x5 = 1 := by rw [hfx5, hlast_c0]; rfl
  obtain ⟨hexit, hstate, hcyc⟩ := hrun.halt_success (fuel := W)
    (fetch_of_code image sf 22 (.base .ECALL) (by decide) hfpc rfl) hfx5_1 hfa0 (by omega)
  refine ⟨hexit, hcyc.trans hW, ?_⟩
  rw [hstate]; exact hpost

/-- `k = 1`, `p ∈ {1, 2}` certificate run. -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 9520425758210654213
    let S := 3296
    let result := execute image W (riscvDimensionInitial p image basis S 9057 100)
      (some (dimensionRegions p 1 image S 9057 100))
    result.exit = .success ∧
      HermiteShortVector 9057 100 basis (riscvDimensionOutput p 1 9057 100 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit_in⟩ := input
  have hbits : riscvDimensionEntryBits p = 17 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  rw [hbits] at hfit_in
  have hux_abs : |basis 0 0| ≤ 131071 := by
    have h := hfit_in 0 0; rw [← Int.natCast_natAbs]; omega
  have hux_nz : basis 0 0 ≠ 0 := by
    simpa [Matrix.det_fin_one] using hdet
  have hout_eq : riscvDimensionOutputBase p 1 = 0x200010 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hscr_eq : (dimensionRegions p 1 image S 9057 100).scratch.1 = STEP_K1 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hdata : DIMENSION_INPUT_BASE + 40 ≤ Riscv.dataBase image := by
    unfold DIMENSION_INPUT_BASE Riscv.dataBase MEMORY_BYTES image; norm_num
  obtain ⟨hexit, hcyc, hpost⟩ := execute_full (ux := basis 0 0) (vx := 0) (uy := 0) (vy := 0)
    (outBase := riscvDimensionOutputBase p 1) (step := STEP_K1) (N := N_K1) (W := W)
    (access_k1 hp) (by rw [hout_eq]) (by rw [hout_eq]; norm_num [MEMORY_BYTES])
    ⟨hux_abs, by norm_num, by norm_num, by norm_num⟩ (by norm_num [N_K1]) (by norm_num [W, N_K1])
    rfl rfl rfl (by simp only [riscvDimensionInitial, hscr_eq]; rfl) rfl
    (initial_entry_k1 hp image basis S 9057 100)
    (initial_zero_above_input_k1 hp image basis S 9057 100 16 (Or.inl rfl) hdata)
    (initial_zero_above_input_k1 hp image basis S 9057 100 24 (Or.inr (Or.inl rfl)) hdata)
    (initial_zero_above_input_k1 hp image basis S 9057 100 32 (Or.inr (Or.inr rfl)) hdata)
    (fun i hi => iterA0_k1_ne_zero hi) iterA0_k1_end
    (by rw [iterA0_k1_last]; norm_num [unpackC0, word, STEP_K1])
  -- At iteration N_K1 - 1, iterA0 STEP_K1 (N_K1 - 1) = STEP_K1 = 0x200018, giving c0 = 1, c1 = 0
  have hlast_val : unpackC0 (iterA0 STEP_K1 (N_K1 - 1)) = 1 ∧ unpackC1 (iterA0 STEP_K1 (N_K1 - 1)) = 0 := by
    rw [iterA0_k1_last]
    refine ⟨by norm_num [unpackC0, word, STEP_K1], ?_⟩
    unfold unpackC1 word STEP_K1
    decide
  have hlast_norm : (unpackC0 (iterA0 STEP_K1 (N_K1 - 1)) * basis 0 0 +
      unpackC1 (iterA0 STEP_K1 (N_K1 - 1)) * 0)^2 +
      (unpackC0 (iterA0 STEP_K1 (N_K1 - 1)) * 0 +
      unpackC1 (iterA0 STEP_K1 (N_K1 - 1)) * 0)^2 = (basis 0 0)^2 := by
    rw [hlast_val.1, hlast_val.2]; ring
  rcases hpost with ⟨_, hall0⟩ | ⟨bx, by_, c0b, c1b, hbx, hby, _, hbn0, _, hbxlo, hbxhi, _, _, hm0, _, hall⟩
  · exfalso
    have h0 := hall0 (N_K1 - 1) (by norm_num [N_K1])
    dsimp only at h0
    rw [hlast_norm] at h0
    have : basis 0 0 = 0 := sq_eq_zero_iff.mp h0
    exact hux_nz this
  · have hby0 : by_ = 0 := by rw [hby]; ring
    have hle_last := hall (N_K1 - 1) (by norm_num [N_K1])
    dsimp only at hle_last
    rw [hlast_norm] at hle_last
    have hbx_le : bx^2 ≤ (basis 0 0)^2 := by
      rcases hle_last with h0 | hle
      · exfalso; exact hux_nz (sq_eq_zero_iff.mp h0)
      · rw [hby0] at hle; linarith
    have how : outputLimbs p 9057 100 = 1 := by
      rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
    have hout_dec : riscvDimensionOutput p 1 9057 100
        (execute image W (riscvDimensionInitial p image basis S 9057 100)
          (some (dimensionRegions p 1 image S 9057 100))).state = fun _ => bx := by
      funext i
      fin_cases i
      simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero]
      rw [hm0]
      exact BitVec.toInt_ofInt_eq_self (by decide) hbxlo hbxhi
    refine ⟨hexit, ?_, hcyc⟩
    rw [hout_dec]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hbx0 : bx = 0 := congrFun h0 0
      rw [hbx0, hby0] at hbn0; omega
    · refine ⟨fun _ => c0b, fun i => ?_⟩
      fin_cases i; simp [hbx, mul_comm]
    · unfold HermiteLengthBound
      have hsq : squaredNorm (fun _ : Fin 1 => bx) = bx^2 := by simp [squaredNorm]
      rw [hsq, show ((1 : Nat) : ℝ) = 1 by norm_num, inv_one, Real.rpow_one,
        Matrix.det_fin_one]
      have hbx_abs : |bx| ≤ |basis 0 0| := by
        nlinarith [sq_abs bx, sq_abs (basis 0 0), abs_nonneg bx, abs_nonneg (basis 0 0)]
      have hsqrt : Real.sqrt ((bx^2 : Int) : ℝ) = (|bx| : ℝ) := by
        rw [Int.cast_pow, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
      rw [hsqrt]
      have habs_r : (|bx| : ℝ) ≤ (|basis 0 0| : ℝ) := by exact_mod_cast hbx_abs
      have hnn : (0 : ℝ) ≤ (|basis 0 0| : ℝ) := by positivity
      linarith

/-- `k = 2`, `p = 2` certificate run. -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 9520425758210654213
    let S := 3296
    let result := execute image W (riscvDimensionInitial 2 image basis S 9057 100)
      (some (dimensionRegions 2 2 image S 9057 100))
    result.exit = .success ∧
      HermiteShortVector 9057 100 basis (riscvDimensionOutput 2 2 9057 100 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit_in⟩ := input
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit_in
  have hle : ∀ i j, |basis i j| ≤ 131071 := fun i j => by
    have h := hfit_in i j; rw [← Int.natCast_natAbs]; omega
  obtain ⟨c0t, c1t, hc0_0, hc0_hi, hc1_lo, hc1_hi, hne_t, hshort_t⟩ :=
    exists_dirichlet_short basis ⟨hdet, by rw [hbits]; exact hfit_in⟩
  obtain ⟨t_idx, ht_lt, ht_c0, ht_c1⟩ :=
    exists_targetIdx_k2 c0t c1t ⟨hc0_0, hc0_hi⟩ ⟨hc1_lo, hc1_hi⟩ hne_t
  set wxt := c0t * basis 0 0 + c1t * basis 0 1
  set wyt := c0t * basis 1 0 + c1t * basis 1 1
  have htarget_pos : 0 < wxt^2 + wyt^2 := by
    by_contra hle0
    have hx0 : wxt = 0 := by nlinarith
    have hy0 : wyt = 0 := by nlinarith
    have hd : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 := by
      simp [Matrix.det_fin_two]
    have hc0d : c0t * basis.det = 0 := by rw [hd]; linear_combination basis 1 1 * hx0 - basis 0 1 * hy0
    have hc1d : c1t * basis.det = 0 := by rw [hd]; linear_combination basis 0 0 * hy0 - basis 1 0 * hx0
    rcases hne_t with h | h
    · exact hdet ((mul_eq_zero.mp hc0d).resolve_left h)
    · exact hdet ((mul_eq_zero.mp hc1d).resolve_left h)
  have hout_eq : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  have hscr_eq : (dimensionRegions 2 2 image S 9057 100).scratch.1 = STEP_K2 := by decide
  obtain ⟨hexit, hcyc, hpost⟩ := execute_full
    (ux := basis 0 0) (vx := basis 0 1) (uy := basis 1 0) (vy := basis 1 1)
    (outBase := riscvDimensionOutputBase 2 2) (step := STEP_K2) (N := N_K2) (W := W)
    access_k2 (by rw [hout_eq]) (by rw [hout_eq]; norm_num [MEMORY_BYTES])
    ⟨hle 0 0, hle 0 1, hle 1 0, hle 1 1⟩ (by norm_num [N_K2]) (by norm_num [W, N_K2])
    rfl rfl rfl (by simp only [riscvDimensionInitial, hscr_eq]; rfl) rfl
    (initial_entry_k2 rfl image basis S 9057 100 0 0)
    (initial_entry_k2 rfl image basis S 9057 100 0 1)
    (initial_entry_k2 rfl image basis S 9057 100 1 0)
    (initial_entry_k2 rfl image basis S 9057 100 1 1)
    (fun i hi => iterA0_k2_ne_zero hi) iterA0_k2_end
    (by rw [iterA0_k2_last]; norm_num [unpackC0, word, STEP_K2])
  rcases hpost with ⟨_, hall0⟩ | ⟨bx, by_, c0b, c1b, hbx, hby, hneb, hbn0, _, hbxlo, hbxhi, hbylo, hbyhi, hm0, hm1, hall⟩
  · exfalso
    have h0 := hall0 t_idx ht_lt
    dsimp only at h0
    rw [ht_c0, ht_c1] at h0
    exact htarget_pos.ne' h0
  · have hbest_le : bx^2 + by_^2 ≤ wxt^2 + wyt^2 := by
      have h1 := hall t_idx ht_lt
      dsimp only at h1
      rw [ht_c0, ht_c1] at h1
      rcases h1 with hz | hle
      · exfalso; exact htarget_pos.ne' hz
      · exact hle
    have how : outputLimbs 2 9057 100 = 1 := by decide
    have hout_dec : riscvDimensionOutput 2 2 9057 100
        (execute image W (riscvDimensionInitial 2 image basis S 9057 100)
          (some (dimensionRegions 2 2 image S 9057 100))).state =
        fun i => match i with | ⟨0, _⟩ => bx | ⟨1, _⟩ => by_ := by
      funext i
      fin_cases i
      · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero]
        rw [hm0]; exact BitVec.toInt_ofInt_eq_self (by decide) hbxlo hbxhi
      · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero]
        rw [hm1]; exact BitVec.toInt_ofInt_eq_self (by decide) hbylo hbyhi
    refine ⟨hexit, ?_, hcyc⟩
    rw [hout_dec]
    have hbd : 100^2 * ((c0b * basis 0 0 + c1b * basis 0 1)^2 +
        (c0b * basis 1 0 + c1b * basis 1 1)^2) ≤ 9057^2 * |basis.det| := by
      rw [← hbx, ← hby]
      have : 100^2 * (bx^2 + by_^2) ≤ 100^2 * (wxt^2 + wyt^2) := by nlinarith
      exact this.trans hshort_t
    have hsv := shortVector_of_bound basis c0b c1b hneb hdet hbd
    convert hsv using 1
    funext i; fin_cases i <;> simp [hbx, hby]

end HermiteSVP.Enum23

