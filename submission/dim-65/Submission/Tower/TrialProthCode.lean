import Submission.Tower.RodataTables
import Submission.Tower.Step3VecNormCode

/-!
# Relocatable Proth Prime Unpacking, `s_top_sq_fp32` & Matrix Scaling (`TrialProthCode`)

100% relocatable RV64IM trial-setup leaf routines (ZERO hardcoded PCs, ZERO `DIVU`/`REMU`,
ZERO `sorry`, ZERO `by simp`, ZERO stack, preserves ALL `IsBabaiSaved` registers), matching
the `#158` / `#160` `Step1Trial` & `Step0Run` scalar ABI:

1. **`unpackProthCode`** (`51` instrs, `≤ 51` cyc): unpacks `packProthWord e` (`1 ≤ e.c < 2^{16}`,
   `6 ≤ e.a ≤ 134`) into exact 4-limb unsigned `p = e.c * 2^e.a + 1` at `pPtr` (`OFF_P_LIMBS`),
   returning `a0 = s_p = Nat.log2 e.val - 3` and `a1 = p_fp32 = (e.val * 2^32) / 2^{s_p} ∈ [2^{35}, 2^{36})`.
2. **`computeSTopSqCode`** (`30` instrs, `≤ 37` cyc, branchless): computes exact `uint128`
   `s_top_sq_fp32 = ⌊det_sq_fp32 * f_fp32 / 2^{32}⌋ ∈ [2^{38}, 2^{124})` into `(a0, a1)` from
   `(p_fp32, s0_fp32, det_lo, det_hi)` with zero overflow.
3. **`scalePB0Code`** (`55` instrs, `≤ 66 * nEntries + 5` cyc): exact low-256-bit `4×3` signed
   matrix scaling `OFF_PB0[idx] = p · OFF_B_ORIG[idx]` (`getS sf dst 4 = getS s src 4 * p`
   whenever `|B_0[idx] * p| < 2^{255}`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Math.ProthPrimes

-- =====================================================================
-- Section 1: Pure BitVec / Arithmetic Helpers (Zero `2^256` `omega`)
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

/-- Bitwise `OR` of `(lo >>> 32)` and `(hi <<< 32)` equals exact `lo / 2^32 + hi * 2^32`
for any `lo, hi : BitVec 64` with `hi.toNat < 2^32`! -/
theorem or_srli32_slli32 (lo hi : BitVec 64) (hhi : hi.toNat < 2 ^ 32) :
    ((lo >>> 32) ||| (hi <<< 32)).toNat = lo.toNat / 2 ^ 32 + hi.toNat * 2 ^ 32 := by
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hA : (lo >>> 32).toNat = lo.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hB : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hlt : lo.toNat / 2 ^ 32 + hi.toNat * 2 ^ 32 < 2 ^ 64 := by omega
  have heq : ((lo >>> 32) ||| (hi <<< 32)) =
      BitVec.ofNat 64 (lo.toNat / 2 ^ 32 + hi.toNat * 2 ^ 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h32 : b < 32
    · simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hp : 2 ^ (32 + b) = 2 ^ 32 * 2 ^ b := Nat.pow_add 2 32 b
      have hd : 2 ^ b ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hd
      have hq2 : 2 ∣ q := by
        have h1 : 2 ^ (b + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hq] at h1
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp h1
      obtain ⟨r, rfl⟩ := hq2
      rw [hp, ← Nat.div_div_eq_div_mul, Bool.true_and,
          show lo.toNat / 2 ^ 32 + hi.toNat * 2 ^ 32 =
            lo.toNat / 2 ^ 32 + (2 * (hi.toNat * r)) * 2 ^ b by rw [hq]; ring,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ b), Nat.add_mul_mod_self_left]
    · have hhi0 : lo.getLsbD (32 + b) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hhi0, h32, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hp : 2 ^ b = 2 ^ 32 * 2 ^ (b - 32) := by
        rw [← Nat.pow_add, show 32 + (b - 32) = b by omega]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
          Nat.div_eq_of_lt (by omega : lo.toNat / 2 ^ 32 < 2 ^ 32), Nat.zero_add]
  rw [heq, bv64_toNat_eq hlt]

/-- Exact `((lo + hi * 2^64) / 2^32)` identity for `rv64_mul_mulhu_combine` followed by `or_srli32_slli32`. -/
theorem mul_shift32_eq (a b : BitVec 64) (hprod : a.toNat * b.toNat < 2 ^ 96) :
    (((a * b) >>> 32) ||| ((rv64_mulhu a b) <<< 32)).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  have hcomb := rv64_mul_mulhu_combine a b
  have hhi : (rv64_mulhu a b).toNat < 2 ^ 32 := by omega
  rw [or_srli32_slli32 _ _ hhi, ← hcomb,
      show (rv64_mulhu a b).toNat * 2 ^ 64 = ((rv64_mulhu a b).toNat * 2 ^ 32) * 2 ^ 32 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]

/-- `1 ||| (c <<< r) = 1 + (c <<< r)` whenever `1 ≤ r < 64` (since `c <<< r` is even!). -/
theorem or_one_of_even (x : BitVec 64) (heven : x.toNat % 2 = 0) :
    (1#64 ||| x).toNat = x.toNat + 1 := by
  have hx := x.isLt
  have hsum : x.toNat + 1 < 2 ^ 64 := by omega
  have heq : (1#64 ||| x) = BitVec.ofNat 64 (x.toNat + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and,
        BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, BitVec.getLsbD]
    cases b with
    | zero =>
      rw [show (1 : Nat).testBit 0 = true by decide, Bool.true_or,
          Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
      exact (decide_eq_true (by omega)).symm
    | succ k =>
      have h10 : (1 : Nat).testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h10, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x.toNat + 1) / 2 ^ (k + 1) = x.toNat / 2 ^ (k + 1) := by
        have h2 : 2 ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2
        rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show (x.toNat + 1) / 2 = x.toNat / 2 by omega]
      rw [hdiv]
  rw [heq, bv64_toNat_eq hsum]

/-- Exact `Nat.log2` of a Proth number `c * 2^a + 1` (`1 ≤ c`, `1 ≤ a`) equals `Nat.log2 c + a`. -/
theorem nat_log2_proth {c a : Nat} (hc : 1 ≤ c) (ha : 1 ≤ a) :
    Nat.log2 (c * 2 ^ a + 1) = Nat.log2 c + a := by
  have hc0 : c ≠ 0 := by omega
  have hlo_c : 2 ^ Nat.log2 c ≤ c := Nat.log2_self_le hc0
  have hhi_c : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
  have h2a : 2 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha; simpa only [pow_one] using this
  have hlo : 2 ^ (Nat.log2 c + a) ≤ c * 2 ^ a + 1 := by
    rw [Nat.pow_add]; exact le_trans (Nat.mul_le_mul_right _ hlo_c) (Nat.le_succ _)
  have hhi : c * 2 ^ a + 1 < 2 ^ (Nat.log2 c + a + 1) := by
    rw [show Nat.log2 c + a + 1 = (Nat.log2 c + 1) + a by omega, Nat.pow_add]
    have hmul : (c + 1) * 2 ^ a ≤ 2 ^ (Nat.log2 c + 1) * 2 ^ a :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hge : Nat.log2 c + a ≤ Nat.log2 (c * 2 ^ a + 1) :=
    (Nat.le_log2 (by positivity)).mpr hlo
  have hlt : Nat.log2 (c * 2 ^ a + 1) < Nat.log2 c + a + 1 := by
    by_contra h
    have h1 : 2 ^ (Nat.log2 c + a + 1) ≤ c * 2 ^ a + 1 :=
      (Nat.le_log2 (by positivity)).mp (by omega)
    omega
  omega

/-- Pure 4-step binary search exact `Nat.log2 c` for `1 ≤ c < 2^16`. -/
def log2U16 (c : Nat) : Nat :=
  let (t1, l1) := if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)
  let (t2, l2) := if t1 / 16 ≠ 0 then (t1 / 16, l1 + 4) else (t1, l1)
  let (t3, l3) := if t2 / 4 ≠ 0 then (t2 / 4, l2 + 2) else (t2, l2)
  l3 + t3 / 2

theorem log2U16_eq {c : Nat} (hc1 : 1 ≤ c) (hc : c < 2 ^ 16) : log2U16 c = Nat.log2 c := by
  have hstep : ∀ (x k : Nat), 1 ≤ x → x < 2 ^ (2 * k) →
      (if x / 2 ^ k ≠ 0 then (x / 2 ^ k, k) else (x, 0)).1 ≥ 1 ∧
      (if x / 2 ^ k ≠ 0 then (x / 2 ^ k, k) else (x, 0)).1 < 2 ^ k ∧
      Nat.log2 x =
        Nat.log2 (if x / 2 ^ k ≠ 0 then (x / 2 ^ k, k) else (x, 0)).1 +
        (if x / 2 ^ k ≠ 0 then (x / 2 ^ k, k) else (x, 0)).2 := by
    intro x k hx1 hxlt
    by_cases h : x / 2 ^ k ≠ 0
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have hpos : 0 < 2 ^ k := by positivity
      have h1 : 1 ≤ x / 2 ^ k := Nat.pos_of_ne_zero h
      have h2 : x / 2 ^ k < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add, show k + k = 2 * k by omega]; exact hxlt
      refine ⟨h1, h2, ?_⟩
      have hlo : 2 ^ (Nat.log2 (x / 2 ^ k) + k) ≤ x := by
        rw [Nat.pow_add]
        have hself : 2 ^ Nat.log2 (x / 2 ^ k) ≤ x / 2 ^ k := Nat.log2_self_le (by omega)
        have hm := Nat.mul_le_mul_right (2 ^ k) hself
        have hdm := Nat.div_mul_le_self x (2 ^ k)
        exact le_trans hm hdm
      have hhi : x < 2 ^ (Nat.log2 (x / 2 ^ k) + k + 1) := by
        rw [show Nat.log2 (x / 2 ^ k) + k + 1 = (Nat.log2 (x / 2 ^ k) + 1) + k by omega, Nat.pow_add]
        have hlt1 : x / 2 ^ k + 1 ≤ 2 ^ (Nat.log2 (x / 2 ^ k) + 1) := Nat.lt_log2_self
        have hm := Nat.mul_le_mul_right (2 ^ k) hlt1
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hdm : x < (x / 2 ^ k) * 2 ^ k + 2 ^ k := by
          have hd1 := Nat.div_add_mod x (2 ^ k)
          have hd2 := Nat.mod_lt x hpos
          rw [Nat.mul_comm] at hd1
          omega
        exact lt_of_lt_of_le hdm hm
      have hge := (Nat.le_log2 (by omega)).mpr hlo
      have hlt2 : Nat.log2 x < Nat.log2 (x / 2 ^ k) + k + 1 := by
        by_contra hc'; exact absurd ((Nat.le_log2 (by omega)).mp (by omega)) (not_le.mpr hhi)
      omega
    · simp only [h, ↓reduceIte]
      have hdiv0 : x / 2 ^ k = 0 := by
        by_contra hne; exact h hne
      have hlt : x < 2 ^ k := by
        by_contra hge
        have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        omega
      exact ⟨hx1, hlt, (Nat.add_zero _).symm⟩
  unfold log2U16
  obtain ⟨ht1_ge, ht1_lt, hlog1⟩ := hstep c 8 hc1 (by simpa only [show 2 * 8 = 16 by decide] using hc)
  change (if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)).1 ≥ 1 at ht1_ge
  change (if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)).1 < 256 at ht1_lt
  change Nat.log2 c = (if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)).1.log2 +
    (if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)).2 at hlog1
  generalize (if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)) = p1 at ht1_ge ht1_lt hlog1 ⊢
  rcases p1 with ⟨t1, l1⟩; dsimp only at ht1_ge ht1_lt hlog1 ⊢
  obtain ⟨ht2_ge, ht2_lt, hlog2⟩ := hstep t1 4 ht1_ge (by change t1 < 256; exact ht1_lt)
  change (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).1 ≥ 1 at ht2_ge
  change (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).1 < 16 at ht2_lt
  change Nat.log2 t1 = (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).1.log2 +
    (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).2 at hlog2
  have hl2_eq : (if t1 / 16 ≠ 0 then (t1 / 16, l1 + 4) else (t1, l1)) =
      ((if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).1,
       l1 + (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)).2) := by
    split_ifs <;> simp only [Nat.add_zero]
  rw [hl2_eq]
  generalize (if t1 / 16 ≠ 0 then (t1 / 16, 4) else (t1, 0)) = p2 at ht2_ge ht2_lt hlog2 ⊢
  rcases p2 with ⟨t2, d2⟩; dsimp only at ht2_ge ht2_lt hlog2 ⊢
  obtain ⟨ht3_ge, ht3_lt, hlog3⟩ := hstep t2 2 ht2_ge (by change t2 < 16; exact ht2_lt)
  change (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).1 ≥ 1 at ht3_ge
  change (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).1 < 4 at ht3_lt
  change Nat.log2 t2 = (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).1.log2 +
    (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).2 at hlog3
  have hl3_eq : (if t2 / 4 ≠ 0 then (t2 / 4, l1 + d2 + 2) else (t2, l1 + d2)) =
      ((if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).1,
       l1 + d2 + (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)).2) := by
    split_ifs <;> simp only [Nat.add_zero]
  rw [hl3_eq]
  generalize (if t2 / 4 ≠ 0 then (t2 / 4, 2) else (t2, 0)) = p3 at ht3_ge ht3_lt hlog3 ⊢
  rcases p3 with ⟨t3, d3⟩; dsimp only at ht3_ge ht3_lt hlog3 ⊢
  have ht3_log : Nat.log2 t3 = t3 / 2 := by
    have : t3 = 1 ∨ t3 = 2 ∨ t3 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  omega

/-- Pure `s_top_sq_fp32` model matching `computeSTopSqCode` bit-for-bit. -/
def computeSTopSqModel (pFp32 s0Fp32 detSqFp32 : Nat) : Nat :=
  let p2 := (pFp32 * pFp32) / 2 ^ 32
  let s0sq := (s0Fp32 * s0Fp32) / 2 ^ 32
  let f := ((128 * p2) * s0sq) / 2 ^ 32
  (detSqFp32 * f) / 2 ^ 32

/-- Exact range certification: `computeSTopSqModel ∈ [2^{38}, 2^{124})` whenever
`pFp32 ∈ [2^{35}, 2^{36})`, `s0Fp32 ∈ [2^{32}, 2^{33})`, `detSqFp32 ∈ [2^{32}, 2^{105})`! -/
theorem computeSTopSqModel_bounds {pFp32 s0Fp32 detSqFp32 : Nat}
    (hpLo : 2 ^ 35 ≤ pFp32) (hpHi : pFp32 < 2 ^ 36)
    (hsLo : 2 ^ 32 ≤ s0Fp32) (hsHi : s0Fp32 < 2 ^ 33)
    (hdLo : 2 ^ 32 ≤ detSqFp32) (hdHi : detSqFp32 < 2 ^ 105) :
    2 ^ 38 ≤ computeSTopSqModel pFp32 s0Fp32 detSqFp32 ∧
    computeSTopSqModel pFp32 s0Fp32 detSqFp32 < 2 ^ 124 := by
  unfold computeSTopSqModel
  have hp2_lo : 2 ^ 38 ≤ (pFp32 * pFp32) / 2 ^ 32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 32)]
    have hmul : 2 ^ 35 * 2 ^ 35 ≤ pFp32 * pFp32 := Nat.mul_le_mul hpLo hpLo
    exact le_trans (by decide : 2 ^ 38 * 2 ^ 32 ≤ 2 ^ 35 * 2 ^ 35) hmul
  have hp2_hi : (pFp32 * pFp32) / 2 ^ 32 < 2 ^ 40 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    have hmul : pFp32 * pFp32 < 2 ^ 36 * 2 ^ 36 := Nat.mul_lt_mul'' hpHi hpHi
    exact lt_of_lt_of_le hmul (by decide)
  have hs2_lo : 2 ^ 32 ≤ (s0Fp32 * s0Fp32) / 2 ^ 32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 32)]
    have hmul : 2 ^ 32 * 2 ^ 32 ≤ s0Fp32 * s0Fp32 := Nat.mul_le_mul hsLo hsLo
    exact le_trans (by decide : 2 ^ 32 * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32) hmul
  have hs2_hi : (s0Fp32 * s0Fp32) / 2 ^ 32 < 2 ^ 34 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    have hmul : s0Fp32 * s0Fp32 < 2 ^ 33 * 2 ^ 33 := Nat.mul_lt_mul'' hsHi hsHi
    exact lt_of_lt_of_le hmul (by decide)
  set p2 := (pFp32 * pFp32) / 2 ^ 32
  set s0sq := (s0Fp32 * s0Fp32) / 2 ^ 32
  have hf_lo : 2 ^ 45 ≤ (128 * p2 * s0sq) / 2 ^ 32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 32)]
    have hmul : (128 * 2 ^ 38) * 2 ^ 32 ≤ (128 * p2) * s0sq :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 128 hp2_lo) hs2_lo
    exact le_trans (by decide : 2 ^ 45 * 2 ^ 32 ≤ (128 * 2 ^ 38) * 2 ^ 32) hmul
  have hf_hi : (128 * p2 * s0sq) / 2 ^ 32 < 2 ^ 49 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    have hmul : (128 * p2) * s0sq < (128 * 2 ^ 40) * 2 ^ 34 :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hp2_hi (by decide)) hs2_hi
    exact lt_of_lt_of_le hmul (by decide)
  set f := (128 * p2 * s0sq) / 2 ^ 32
  refine ⟨?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 32)]
    have hmul : 2 ^ 32 * 2 ^ 45 ≤ detSqFp32 * f := Nat.mul_le_mul hdLo hf_lo
    exact le_trans (by decide : 2 ^ 38 * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 45) hmul
  · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    have hmul : detSqFp32 * f < 2 ^ 105 * 2 ^ 49 := Nat.mul_lt_mul'' hdHi hf_hi
    have hpow : 2 ^ 105 * 2 ^ 49 ≤ 2 ^ 124 * 2 ^ 32 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le hmul hpow

-- =====================================================================
-- Section 2: Relocatable `unpackProthCode` (51 Instrs, `≤ 51` Cyc)
-- =====================================================================

/-- Relocatable 51-instruction Proth prime unpacker.
Inputs: `x10 = packProthWord e`, `x11 = pPtr` (4 writable words), `x1 = pcAt ret`.
Writes 4-limb `p = e.c * 2^e.a + 1` into `pPtr[0..3]` and returns:
- `x10 = s_p = Nat.log2 e.val - 3`
- `x11 = p_fp32 = (e.val * 2^32) / 2^{s_p} ∈ [2^{35}, 2^{36})`. -/
def unpackProthCode : List Instruction :=
  [ .base (.SLLI .x5  .x10 (48 : BitVec 6))          -- 0:  c_hi = word <<< 48
  , .base (.SRLI .x5  .x5  (48 : BitVec 6))          -- 1:  x5 = c = word &&& 0xFFFF
  , .base (.SRLI .x6  .x10 (16 : BitVec 6))          -- 2:  word >>> 16
  , .base (.SLLI .x6  .x6  (48 : BitVec 6))          -- 3:  a_hi
  , .base (.SRLI .x6  .x6  (48 : BitVec 6))          -- 4:  x6 = a
  , .base (.ADDI .x7  .x0  (BitVec.ofNat 12 1))      -- 5:  x7 = 1
  , .base (.SD   .x11 .x7  (0 : BitVec 12))          -- 6:  pPtr[0] = 1
  , .base (.SD   .x11 .x0  (BitVec.ofNat 12 8))      -- 7:  pPtr[1] = 0
  , .base (.SD   .x11 .x0  (BitVec.ofNat 12 16))     -- 8:  pPtr[2] = 0
  , .base (.SD   .x11 .x0  (BitVec.ofNat 12 24))     -- 9:  pPtr[3] = 0
  , .base (.SRLI .x12 .x6  (6 : BitVec 6))           -- 10: q = a / 64 ∈ {0, 1, 2}
  , .base (.ANDI .x13 .x6  (BitVec.ofNat 12 63))     -- 11: r = a % 64
  , .base (.SLL  .x14 .x5  .x13)                     -- 12: lo = c <<< r
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))          -- 13: hi = 0
  , .base (.BEQ  .x13 .x0  (relBranchOff 14 18))     -- 14: if r == 0 goto store_p (18)
  , .base (.ADDI .x16 .x0  (BitVec.ofNat 12 64))     -- 15: 64
  , .base (.SUB  .x16 .x16 .x13)                     -- 16: 64 - r
  , .base (.SRL  .x15 .x5  .x16)                     -- 17: hi = c >>> (64 - r)
  -- store_p [18..23]:
  , .base (.SLLI .x12 .x12 (3 : BitVec 6))           -- 18: 8 * q
  , .base (.ADD  .x12 .x11 .x12)                     -- 19: dst = pPtr + 8 * q
  , .base (.LD   .x16 .x12 (0 : BitVec 12))          -- 20: cur = pPtr[q]
  , .base (.OR   .x16 .x16 .x14)                     -- 21: cur | lo
  , .base (.SD   .x12 .x16 (0 : BitVec 12))          -- 22: pPtr[q] = cur | lo
  , .base (.SD   .x12 .x15 (BitVec.ofNat 12 8))      -- 23: pPtr[q + 1] = hi
  -- log2_c [24..39]:
  , .base (.ADDI .x12 .x5  (0 : BitVec 12))          -- 24: t = c
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))          -- 25: L = 0
  , .base (.SRLI .x14 .x12 (8 : BitVec 6))           -- 26: t >>> 8
  , .base (.BEQ  .x14 .x0  (relBranchOff 27 30))     -- 27: if (t >>> 8) == 0 goto 30
  , .base (.ADDI .x12 .x14 (0 : BitVec 12))          -- 28: t = t >>> 8
  , .base (.ADDI .x13 .x13 (BitVec.ofNat 12 8))      -- 29: L += 8
  , .base (.SRLI .x14 .x12 (4 : BitVec 6))           -- 30: t >>> 4
  , .base (.BEQ  .x14 .x0  (relBranchOff 31 34))     -- 31: if (t >>> 4) == 0 goto 34
  , .base (.ADDI .x12 .x14 (0 : BitVec 12))          -- 32: t = t >>> 4
  , .base (.ADDI .x13 .x13 (BitVec.ofNat 12 4))      -- 33: L += 4
  , .base (.SRLI .x14 .x12 (2 : BitVec 6))           -- 34: t >>> 2
  , .base (.BEQ  .x14 .x0  (relBranchOff 35 38))     -- 35: if (t >>> 2) == 0 goto 38
  , .base (.ADDI .x12 .x14 (0 : BitVec 12))          -- 36: t = t >>> 2
  , .base (.ADDI .x13 .x13 (BitVec.ofNat 12 2))      -- 37: L += 2
  , .base (.SRLI .x14 .x12 (1 : BitVec 6))           -- 38: t >>> 1
  , .base (.ADD  .x13 .x13 .x14)                     -- 39: L = Nat.log2 c
  -- s_p & p_fp32 [40..50]:
  , .base (.ADD  .x10 .x13 .x6)                      -- 40: L + a = Nat.log2 p
  , .base (.ADDI .x14 .x0  (BitVec.ofNat 12 35))     -- 41: 35
  , .base (.SUB  .x15 .x14 .x13)                     -- 42: 35 - L
  , .base (.SLL  .x11 .x5  .x15)                     -- 43: c <<< (35 - L)
  , .base (.BLTU .x14 .x10 (relBranchOff 44 48))     -- 44: if 35 < L + a goto 48
  , .base (.SUB  .x15 .x14 .x10)                     -- 45: 35 - (L + a)
  , .base (.SLL  .x16 .x7  .x15)                     -- 46: 1 <<< (35 - L - a)
  , .base (.ADD  .x11 .x11 .x16)                     -- 47: p_fp32 += 1 <<< (35 - L - a)
  , .base (.ADDI .x16 .x0  (BitVec.ofNat 12 3))      -- 48: 3
  , .base (.SUB  .x10 .x10 .x16)                     -- 49: a0 = s_p = L + a - 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 50: ret
  ]

theorem unpackProthCode_length : unpackProthCode.length = 51 := rfl

theorem unpackProthCode_encodable : unpackProthCode.all isEncodable = true := by
  simp only [unpackProthCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- Helper 1: `unpackProthCode` `[0..17] → 18` (`≤ 18` steps): unpack `(c, a)`, init `pPtr`, compute `(lo, hi)`. -/
private theorem unpackProth_part1 {regions : MemoryRegions} {image : Image}
    {base pPtr : Nat} {e : ProthEntry} {s : State}
    (hslice : SliceAt image base unpackProthCode)
    (hpBuf : BufOk regions image pPtr 4 true)
    (hc1 : 1 ≤ e.c) (hc : e.c < 2 ^ 16) (ha6 : 6 ≤ e.a) (ha : e.a ≤ 134) (hw : e.w < 2 ^ 32)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = packProthWord e)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pPtr) :
    let q := e.a / 64
    let r := e.a % 64
    let lo := BitVec.ofNat 64 ((e.c * 2 ^ r) % 2 ^ 64)
    let hi := BitVec.ofNat 64 ((e.c * 2 ^ r) / 2 ^ 64)
    ∃ s1 : State, GuardedRunsLe regions image s s1 18 18 ∧
      s1.pc = pcAt (base + 18) ∧
      MemOnlyIn s s1 pPtr (pPtr + 32) ∧
      rdW s1 (pPtr + 0) = 1#64 ∧ rdW s1 (pPtr + 8) = 0#64 ∧
      rdW s1 (pPtr + 16) = 0#64 ∧ rdW s1 (pPtr + 24) = 0#64 ∧
      s1.getReg .x5 = BitVec.ofNat 64 e.c ∧ s1.getReg .x6 = BitVec.ofNat 64 e.a ∧
      s1.getReg .x7 = 1#64 ∧ s1.getReg .x11 = BitVec.ofNat 64 pPtr ∧
      s1.getReg .x12 = BitVec.ofNat 64 q ∧ s1.getReg .x14 = lo ∧ s1.getReg .x15 = hi ∧
      (∀ r, IsBabaiSaved r → s1.getReg r = s.getReg r) := by
  have hpLt := hpBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  have hm6s : u6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hsum : e.c + e.a * 2 ^ 16 + e.w * 2 ^ 32 < 2 ^ 64 := by omega
  have hx5_c : u2.getReg .x5 = BitVec.ofNat 64 e.c := by
    rw [hx5_2, hx5_1, hx10]; apply BitVec.eq_of_toNat_eq
    unfold packProthWord
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv64_toNat_eq hsum, bv64_toNat_eq (by omega),
        show (48 : BitVec 6).toNat = 48 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have hx6_a : u5.getReg .x6 = BitVec.ofNat 64 e.a := by
    rw [hx6_5, hx6_4, hx6_3, hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]
    apply BitVec.eq_of_toNat_eq; unfold packProthWord
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        bv64_toNat_eq hsum, bv64_toNat_eq (by omega),
        show (48 : BitVec 6).toNat = 48 from rfl, show (16 : BitVec 6).toNat = 16 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have hx11_6 : u6.getReg .x11 = BitVec.ofNat 64 pPtr :=
    (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans
      ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))))
  obtain ⟨u7, r7, hpc7, hrd7, hoth7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6)
      hpc6 hpBuf (i := 0) (by decide) (by rw [hx11_6, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u8, r8, hpc8, hrd8, hoth8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7)
      hpc7 hpBuf (i := 1) (by decide) (by rw [hr7 .x11, hx11_6, bv64_add_sext12_nat (by decide)])
  obtain ⟨u9, r9, hpc9, hrd9, hoth9, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8)
      hpc8 hpBuf (i := 2) (by decide) (by rw [hr8 .x11, hr7 .x11, hx11_6, bv64_add_sext12_nat (by decide)])
  obtain ⟨u10, r10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9)
      hpc9 hpBuf (i := 3) (by decide) (by rw [hr9 .x11, hr8 .x11, hr7 .x11, hx11_6, bv64_add_sext12_nat (by decide)])
  obtain ⟨u11, r11, hpc11, hm11, hx12_11, hr11⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx13_12, hr12⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨u13, r13, hpc13, hm13, hx14_13, hr13⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨u14, r14, hpc14, hm14, hx15_14, hr14⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  have r114 := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  have hmo10 : MemOnlyIn s u10 pPtr (pPtr + 32) := by
    have hmo7 : MemOnlyIn s u7 pPtr (pPtr + 32) :=
      (MemOnlyIn.of_mem_eq hm6s _ _).trans (fun addr ha hd => hoth7 addr ha (by omega))
    have hmo8 : MemOnlyIn u7 u8 pPtr (pPtr + 32) := fun addr ha hd => hoth8 addr ha (by omega)
    have hmo9 : MemOnlyIn u8 u9 pPtr (pPtr + 32) := fun addr ha hd => hoth9 addr ha (by omega)
    have hmo10' : MemOnlyIn u9 u10 pPtr (pPtr + 32) := fun addr ha hd => hoth10 addr ha (by omega)
    exact hmo7.trans (hmo8.trans (hmo9.trans hmo10'))
  have hm14_10 : u14.mem = u10.mem := hm14.trans (hm13.trans (hm12.trans hm11))
  have hmo14 : MemOnlyIn s u14 pPtr (pPtr + 32) := hmo10.trans (MemOnlyIn.of_mem_eq hm14_10 _ _)
  have hw0 : rdW u14 (pPtr + 0) = 1#64 := by
    have : rdW u14 (pPtr + 0) = rdW u10 (pPtr + 0) := by unfold rdW MachineState.getMem; rw [hm14_10]
    rw [this, hoth10 _ (by omega) (by omega), hoth9 _ (by omega) (by omega),
        hoth8 _ (by omega) (by omega), show pPtr + 0 = pPtr + 8 * 0 by omega, hrd7, hx7_6,
        sext12_ofNat (by decide)]
  have hw1 : rdW u14 (pPtr + 8) = 0#64 := by
    have : rdW u14 (pPtr + 8) = rdW u10 (pPtr + 8) := by unfold rdW MachineState.getMem; rw [hm14_10]
    rw [this, hoth10 _ (by omega) (by omega), hoth9 _ (by omega) (by omega),
        show pPtr + 8 = pPtr + 8 * 1 by omega, hrd8, getReg_x0]
  have hw2 : rdW u14 (pPtr + 16) = 0#64 := by
    have : rdW u14 (pPtr + 16) = rdW u10 (pPtr + 16) := by unfold rdW MachineState.getMem; rw [hm14_10]
    rw [this, hoth10 _ (by omega) (by omega), show pPtr + 16 = pPtr + 8 * 2 by omega, hrd9, getReg_x0]
  have hw3 : rdW u14 (pPtr + 24) = 0#64 := by
    have : rdW u14 (pPtr + 24) = rdW u10 (pPtr + 24) := by unfold rdW MachineState.getMem; rw [hm14_10]
    rw [this, show pPtr + 24 = pPtr + 8 * 3 by omega, hrd10, getReg_x0]
  have hx5_10 : u10.getReg .x5 = BitVec.ofNat 64 e.c :=
    (hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5 (by decide)).trans
      ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_c)))))))
  have hx6_10 : u10.getReg .x6 = BitVec.ofNat 64 e.a :=
    (hr10 .x6).trans ((hr9 .x6).trans ((hr8 .x6).trans ((hr7 .x6).trans ((hr6 .x6 (by decide)).trans hx6_a))))
  have hx7_10 : u10.getReg .x7 = 1#64 :=
    (hr10 .x7).trans ((hr9 .x7).trans ((hr8 .x7).trans ((hr7 .x7).trans (hx7_6.trans (sext12_ofNat (by decide))))))
  have hx11_10 : u10.getReg .x11 = BitVec.ofNat 64 pPtr :=
    (hr10 .x11).trans ((hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans hx11_6)))
  have hx12_11eq : u11.getReg .x12 = BitVec.ofNat 64 (e.a / 64) := by
    rw [hx12_11, hx6_10]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        Nat.shiftRight_eq_div_pow]; rfl
  have hx13_12eq : u12.getReg .x13 = BitVec.ofNat 64 (e.a % 64) := by
    rw [hx13_12, hr11 .x6 (by decide), hx6_10, sext12_ofNat (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        bv64_toNat_eq (by omega), show (63 : Nat) = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
  have hx14_13eq : u13.getReg .x14 = BitVec.ofNat 64 ((e.c * 2 ^ (e.a % 64)) % 2 ^ 64) := by
    rw [hx14_13, hr12 .x5 (by decide), hr11 .x5 (by decide), hx5_10, hx13_12eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt (by omega : e.a % 64 < 64), Nat.shiftLeft_eq,
        bv64_toNat_eq (Nat.mod_lt _ (by decide))]
  have hsav14 : ∀ r, IsBabaiSaved r → u14.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hr14 r hne.2.2.2.2.2.2.2.2.1).trans ((hr13 r hne.2.2.2.2.2.2.2.1).trans
      ((hr12 r hne.2.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.1).trans
        ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans
          ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans
            ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))))))))
  have hx5_14 : u14.getReg .x5 = BitVec.ofNat 64 e.c :=
    (hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10)))
  have hx6_14 : u14.getReg .x6 = BitVec.ofNat 64 e.a :=
    (hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans hx6_10)))
  have hx7_14 : u14.getReg .x7 = 1#64 :=
    (hr14 .x7 (by decide)).trans ((hr13 .x7 (by decide)).trans ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans hx7_10)))
  have hx11_14 : u14.getReg .x11 = BitVec.ofNat 64 pPtr :=
    (hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)))
  have hx12_14 : u14.getReg .x12 = BitVec.ofNat 64 (e.a / 64) :=
    (hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11eq))
  have hx13_14 : u14.getReg .x13 = BitVec.ofNat 64 (e.a % 64) :=
    (hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans hx13_12eq)
  have hx14_14 : u14.getReg .x14 = BitVec.ofNat 64 ((e.c * 2 ^ (e.a % 64)) % 2 ^ 64) :=
    (hr14 .x14 (by decide)).trans hx14_13eq
  by_cases hr0 : e.a % 64 = 0
  · obtain ⟨u15, r15, hpc15, hm15, hr15⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14
        (by rw [hx13_14, hr0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨u15, (GuardedRunsLe.of_exact (r114.thenDo r15)).mono (by decide) (by decide),
      hpc15, hmo14.trans (MemOnlyIn.of_mem_eq hm15 _ _),
      by unfold rdW MachineState.getMem; rw [hm15]; exact hw0,
      by unfold rdW MachineState.getMem; rw [hm15]; exact hw1,
      by unfold rdW MachineState.getMem; rw [hm15]; exact hw2,
      by unfold rdW MachineState.getMem; rw [hm15]; exact hw3,
      (hr15 .x5).trans hx5_14, (hr15 .x6).trans hx6_14, (hr15 .x7).trans hx7_14,
      (hr15 .x11).trans hx11_14, (hr15 .x12).trans hx12_14, (hr15 .x14).trans hx14_14,
      by rw [hr15 .x15, hx15_14, sext12_zero, hr0, pow_zero, Nat.mul_one, Nat.div_eq_of_lt (by omega)],
      fun r hr => (hr15 r).trans (hsav14 r hr)⟩
  · obtain ⟨u15, r15, hpc15, hm15, hr15⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14
        (by rw [hx13_14, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hr0 this)
    obtain ⟨u16, r16, hpc16, hm16, hx16_16, hr16⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
    obtain ⟨u17, r17, hpc17, hm17, hx16_17, hr17⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc16) hpc16 (by decide)
    obtain ⟨u18, r18, hpc18, hm18, hx15_18, hr18⟩ :=
      step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc17) hpc17 (by decide)
    have hm18_14 : u18.mem = u14.mem := hm18.trans (hm17.trans (hm16.trans hm15))
    have hx15_eq : u18.getReg .x15 = BitVec.ofNat 64 ((e.c * 2 ^ (e.a % 64)) / 2 ^ 64) := by
      have hsh : u17.getReg .x16 = BitVec.ofNat 64 (64 - e.a % 64) := by
        rw [hx16_17, hx16_16, sext12_ofNat (by decide), hr16 .x13 (by decide), hr15 .x13, hx13_14]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
        omega
      rw [hx15_18, hr17 .x5 (by decide), hr16 .x5 (by decide), hr15 .x5, hx5_14, hsh]
      apply BitVec.eq_of_toNat_eq
      have hlt64 : 64 - e.a % 64 < 64 := by omega
      have hdiv_eq : e.c / 2 ^ (64 - e.a % 64) = (e.c * 2 ^ (e.a % 64)) / 2 ^ 64 := by
        have h64 : 2 ^ 64 = 2 ^ (64 - e.a % 64) * 2 ^ (e.a % 64) := by
          rw [← Nat.pow_add, show 64 - e.a % 64 + e.a % 64 = 64 by omega]
        rw [h64, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ (e.a % 64))]
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          Nat.mod_eq_of_lt hlt64, Nat.shiftRight_eq_div_pow, hdiv_eq,
          bv64_toNat_eq (by rw [← hdiv_eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    refine ⟨u18, GuardedRunsLe.of_exact ((((r114.thenDo r15).thenDo r16).thenDo r17).thenDo r18),
      hpc18, hmo14.trans (MemOnlyIn.of_mem_eq hm18_14 _ _),
      by unfold rdW MachineState.getMem; rw [hm18_14]; exact hw0,
      by unfold rdW MachineState.getMem; rw [hm18_14]; exact hw1,
      by unfold rdW MachineState.getMem; rw [hm18_14]; exact hw2,
      by unfold rdW MachineState.getMem; rw [hm18_14]; exact hw3,
      (hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5).trans hx5_14))),
      (hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6).trans hx6_14))),
      (hr18 .x7 (by decide)).trans ((hr17 .x7 (by decide)).trans ((hr16 .x7 (by decide)).trans ((hr15 .x7).trans hx7_14))),
      (hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans ((hr15 .x11).trans hx11_14))),
      (hr18 .x12 (by decide)).trans ((hr17 .x12 (by decide)).trans ((hr16 .x12 (by decide)).trans ((hr15 .x12).trans hx12_14))),
      (hr18 .x14 (by decide)).trans ((hr17 .x14 (by decide)).trans ((hr16 .x14 (by decide)).trans ((hr15 .x14).trans hx14_14))),
      hx15_eq,
      fun r hr => by
        have hne := isBabaiSaved_ne_s3Temps hr
        exact (hr18 r hne.2.2.2.2.2.2.2.2.1).trans ((hr17 r hne.2.2.2.2.2.2.2.2.2.1).trans
          ((hr16 r hne.2.2.2.2.2.2.2.2.2.1).trans ((hr15 r).trans (hsav14 r hr))))⟩

/-- Helper 2: `unpackProthCode` `[18..23] → 24` (`6` steps): store `(lo, hi)` at `pPtr[q..q+1]`
yielding exact `getU s2 pPtr 4 = e.val`! -/
private theorem unpackProth_storeP {regions : MemoryRegions} {image : Image}
    {base pPtr : Nat} {e : ProthEntry} {s1 : State}
    (hslice : SliceAt image base unpackProthCode)
    (hpBuf : BufOk regions image pPtr 4 true)
    (_hc1 : 1 ≤ e.c) (hc : e.c < 2 ^ 16) (ha6 : 6 ≤ e.a) (ha : e.a ≤ 134)
    (hpc : s1.pc = pcAt (base + 18))
    (hw0 : rdW s1 (pPtr + 0) = 1#64) (hw1 : rdW s1 (pPtr + 8) = 0#64)
    (hw2 : rdW s1 (pPtr + 16) = 0#64) (hw3 : rdW s1 (pPtr + 24) = 0#64)
    (hx11 : s1.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx12 : s1.getReg .x12 = BitVec.ofNat 64 (e.a / 64))
    (hx14 : s1.getReg .x14 = BitVec.ofNat 64 ((e.c * 2 ^ (e.a % 64)) % 2 ^ 64))
    (hx15 : s1.getReg .x15 = BitVec.ofNat 64 ((e.c * 2 ^ (e.a % 64)) / 2 ^ 64)) :
    ∃ s2 : State, GuardedRuns regions image s1 s2 6 6 ∧
      s2.pc = pcAt (base + 24) ∧
      MemOnlyIn s1 s2 pPtr (pPtr + 32) ∧
      getU s2 pPtr 4 = e.val ∧
      rdW s2 (pPtr + 24) = 0#64 ∧
      (∀ r, r ≠ .x12 ∧ r ≠ .x16 → s2.getReg r = s1.getReg r) := by
  have hpLt := hpBuf.lt_pow64
  set q := e.a / 64
  set r := e.a % 64
  have hq_le : q ≤ 2 := by dsimp only [q]; omega
  obtain ⟨u1, r1, hpc1, hm1, hx12_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc) hpc (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx12_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc1) hpc1 (by decide)
  have hx12_dst : u2.getReg .x12 = BitVec.ofNat 64 (pPtr + 8 * q) := by
    rw [hx12_2, hr1 .x11 (by decide), hx11, hx12_1, hx12, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨u3, r3, hpc3, hm3, hx16_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc2)
      hpc2 hpBuf.toRead (i := q) (by omega) (by rw [hx12_dst, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx16_4, hr4⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc3) hpc3 (by decide)
  have hx12_4 : u4.getReg .x12 = BitVec.ofNat 64 (pPtr + 8 * q) :=
    (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_dst)
  obtain ⟨u5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc4)
      hpc4 hpBuf (i := q) (by omega) (by rw [hx12_4, sext12_zero, BitVec.add_zero])
  obtain ⟨u6, r6, hpc6, hrd6, hoth6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc5)
      hpc5 hpBuf (i := q + 1) (by omega)
      (by rw [hr5 .x12, hx12_4, bv64_add_sext12_nat (by decide)]; congr 1)
  have hm4_1 : u4.mem = s1.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hm2_1 : u2.mem = s1.mem := hm2.trans hm1
  have hmo5 : MemOnlyIn u4 u5 pPtr (pPtr + 32) := fun a ha hd => hoth5 a ha (by omega)
  have hmo6 : MemOnlyIn u5 u6 pPtr (pPtr + 32) := fun a ha hd => hoth6 a ha (by omega)
  have hmo : MemOnlyIn s1 u6 pPtr (pPtr + 32) :=
    (MemOnlyIn.of_mem_eq hm4_1 _ _).trans (hmo5.trans hmo6)
  set lo := BitVec.ofNat 64 ((e.c * 2 ^ r) % 2 ^ 64)
  set hi := BitVec.ofNat 64 ((e.c * 2 ^ r) / 2 ^ 64)
  have hlo_hi : lo.toNat + hi.toNat * 2 ^ 64 = e.c * 2 ^ r := by
    have hhi_lt : (e.c * 2 ^ r) / 2 ^ 64 < 2 ^ 64 := by
      have h2r : 2 ^ r ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
      have hm : e.c * 2 ^ r < 2 ^ 16 * 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by positivity))
          (Nat.mul_le_mul_left _ (le_trans h2r (by decide)))
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le hm (by decide)
    rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq hhi_lt, Nat.add_comm]
    exact Nat.div_add_mod' (e.c * 2 ^ r) (2 ^ 64)
  have hx16_4eq : u4.getReg .x16 = rdW s1 (pPtr + 8 * q) ||| lo := by
    rw [hx16_4, hx16_3, hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14 (by decide), hx14]
    congr 1; unfold rdW MachineState.getMem; rw [hm2_1]
  have hx15_5eq : u5.getReg .x15 = hi :=
    (hr5 .x15).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans
      ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15))))
  have hu6_q : rdW u6 (pPtr + 8 * q) = rdW s1 (pPtr + 8 * q) ||| lo := by
    rw [hoth6 _ (by omega) (by omega), hrd5, hx16_4eq]
  have hu6_q1 : rdW u6 (pPtr + 8 * (q + 1)) = hi := by rw [hrd6, hx15_5eq]
  have hu6_oth : ∀ j, j < 4 → j ≠ q → j ≠ q + 1 → rdW u6 (pPtr + 8 * j) = rdW s1 (pPtr + 8 * j) := by
    intro j hj hnq hnq1
    rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm4_1]
  have hgetU4 : getU u6 pPtr 4 =
      (rdW u6 (pPtr + 0)).toNat + (rdW u6 (pPtr + 8)).toNat * 2 ^ 64 +
      (rdW u6 (pPtr + 16)).toNat * 2 ^ 128 + (rdW u6 (pPtr + 24)).toNat * 2 ^ 192 := by
    rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add]
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one, show 8 * 1 = 8 by decide,
      show 8 * 2 = 16 by decide, show 8 * 3 = 24 by decide, show 64 * 1 = 64 by decide,
      show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide]
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  have hres : getU u6 pPtr 4 = e.val ∧ rdW u6 (pPtr + 24) = 0#64 := by
    rcases hq_cases with hq0 | hq1 | hq2
    · have hr_ge6 : 6 ≤ r := by dsimp only [q, r] at hq0 ⊢; omega
      have hlo_even : lo.toNat % 2 = 0 := by
        rw [bv64_toNat_eq (Nat.mod_lt _ (by decide))]
        have h2 : 2 ∣ 2 ^ r := by
          rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]; exact dvd_mul_left 2 _
        obtain ⟨k, hk⟩ := h2
        rw [hk, show e.c * (2 * k) = (e.c * k) * 2 by ring]
        have h2_64 : 2 ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
        have hmod : ((e.c * k) * 2) % 2 ^ 64 % 2 = ((e.c * k) * 2) % 2 := Nat.mod_mod_of_dvd _ h2_64
        rw [hmod]; omega
      have h0 : rdW u6 (pPtr + 0) = 1#64 ||| lo := by
        simpa only [hq0, Nat.mul_zero] using hu6_q.trans (by rw [hq0, Nat.mul_zero, hw0])
      have h1 : rdW u6 (pPtr + 8) = hi := by simpa only [hq0] using hu6_q1
      have h2 : rdW u6 (pPtr + 16) = 0#64 := (hu6_oth 2 (by decide) (by omega) (by omega)).trans hw2
      have h3 : rdW u6 (pPtr + 24) = 0#64 := (hu6_oth 3 (by decide) (by omega) (by omega)).trans hw3
      refine ⟨?_, h3⟩
      rw [hgetU4, h0, h1, h2, h3, or_one_of_even lo hlo_even, show (0#64).toNat = 0 from rfl]
      unfold ProthEntry.val
      have hea : e.a = r := by dsimp only [q, r] at hq0 ⊢; omega
      rw [hea, ← hlo_hi]; ring
    · have h0 : rdW u6 (pPtr + 0) = 1#64 := (hu6_oth 0 (by decide) (by omega) (by omega)).trans hw0
      have h1 : rdW u6 (pPtr + 8) = lo := by
        rw [show pPtr + 8 = pPtr + 8 * q by omega, hu6_q, show pPtr + 8 * q = pPtr + 8 by omega, hw1]
        exact BitVec.zero_or
      have h2 : rdW u6 (pPtr + 16) = hi := by simpa only [hq1] using hu6_q1
      have h3 : rdW u6 (pPtr + 24) = 0#64 := (hu6_oth 3 (by decide) (by omega) (by omega)).trans hw3
      refine ⟨?_, h3⟩
      rw [hgetU4, h0, h1, h2, h3, show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl]
      unfold ProthEntry.val
      have hea : e.a = 64 + r := by dsimp only [q, r] at hq1 ⊢; omega
      rw [hea, Nat.pow_add, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add],
          show 1 + lo.toNat * 2 ^ 64 + hi.toNat * (2 ^ 64 * 2 ^ 64) + 0 * 2 ^ 192 =
            (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ 64 + 1 by ring, hlo_hi]
      ring
    · have hhi0 : hi = 0#64 := by
        have hr_le : r ≤ 6 := by dsimp only [q, r] at hq2 ⊢; omega
        have h2r : 2 ^ r ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hr_le
        have hlt : e.c * 2 ^ r < 2 ^ 64 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by positivity))
            (le_trans (Nat.mul_le_mul_left _ h2r) (by decide))
        dsimp only [hi]; rw [Nat.div_eq_of_lt hlt]
      have h0 : rdW u6 (pPtr + 0) = 1#64 := (hu6_oth 0 (by decide) (by omega) (by omega)).trans hw0
      have h1 : rdW u6 (pPtr + 8) = 0#64 := (hu6_oth 1 (by decide) (by omega) (by omega)).trans hw1
      have h2 : rdW u6 (pPtr + 16) = lo := by
        rw [show pPtr + 16 = pPtr + 8 * q by omega, hu6_q, show pPtr + 8 * q = pPtr + 16 by omega, hw2]
        exact BitVec.zero_or
      have h3 : rdW u6 (pPtr + 24) = 0#64 := by simpa only [hq2, hhi0] using hu6_q1
      refine ⟨?_, h3⟩
      rw [hgetU4, h0, h1, h2, h3, show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl]
      unfold ProthEntry.val
      have hea : e.a = 128 + r := by dsimp only [q, r] at hq2 ⊢; omega
      have hlo_eq : lo.toNat = e.c * 2 ^ r := by
        have : hi.toNat = 0 := by rw [hhi0]; rfl
        omega
      rw [hea, Nat.pow_add, hlo_eq]; ring
  exact ⟨u6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6, hpc6, hmo,
    hres.1, hres.2, fun r hr =>
      (hr6 r).trans ((hr5 r).trans ((hr4 r hr.2).trans ((hr3 r hr.2).trans ((hr2 r hr.1).trans (hr1 r hr.1)))))⟩

/-- Helper 3: `unpackProthCode` `[24..39] → 40` (`≤ 16` steps): computes `x13 = Nat.log2 c`. -/
private theorem unpackProth_log2 {regions : MemoryRegions} {image : Image}
    {base c : Nat} {s2 : State}
    (hslice : SliceAt image base unpackProthCode)
    (hc1 : 1 ≤ c) (hc : c < 2 ^ 16)
    (hpc : s2.pc = pcAt (base + 24))
    (hx5 : s2.getReg .x5 = BitVec.ofNat 64 c) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 16 16 ∧
      s3.pc = pcAt (base + 40) ∧ s3.mem = s2.mem ∧
      s3.getReg .x13 = BitVec.ofNat 64 (Nat.log2 c) ∧
      (∀ r, r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 → s3.getReg r = s2.getReg r) := by
  -- Helper for one 4-instr conditional shift step `[k..k+3] → k+4`:
  have hstage : ∀ (k sh t l : Nat) (st : State),
      (k = 26 ∧ sh = 8 ∨ k = 30 ∧ sh = 4 ∨ k = 34 ∧ sh = 2) →
      t < 2 ^ 16 → l < 16 →
      st.pc = pcAt (base + k) →
      st.getReg .x12 = BitVec.ofNat 64 t →
      st.getReg .x13 = BitVec.ofNat 64 l →
      let p := if t / 2 ^ sh ≠ 0 then (t / 2 ^ sh, l + sh) else (t, l)
      ∃ st' : State, GuardedRunsLe regions image st st' 4 4 ∧
        st'.pc = pcAt (base + (k + 4)) ∧ st'.mem = st.mem ∧
        st'.getReg .x12 = BitVec.ofNat 64 p.1 ∧
        st'.getReg .x13 = BitVec.ofNat 64 p.2 ∧
        (∀ r, r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 → st'.getReg r = st.getReg r) := by
    intro k sh t l st hks ht hl hpcst hx12st hx13st
    have hdiv_eq : (BitVec.ofNat 64 t >>> sh) = BitVec.ofNat 64 (t / 2 ^ sh) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega),
          bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)),
          Nat.shiftRight_eq_div_pow]
    rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨u1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcst) hpcst (by decide)
      have hx14_v : u1.getReg .x14 = BitVec.ofNat 64 (t / 2 ^ 8) := by rw [hx14_1, hx12st]; exact hdiv_eq
      by_cases h0 : t / 2 ^ 8 ≠ 0
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc1) hpc1
            (by rw [hx14_v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact h0 this)
        obtain ⟨u3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨u4, r4, hpc4, hm4, hx13_4, hr4⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc3) hpc3 (by decide)
        exact ⟨u4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4), hpc4,
          hm4.trans (hm3.trans (hm2.trans hm1)),
          (hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x14).trans hx14_v)),
          by rw [hx13_4, hr3 .x13 (by decide), hr2 .x13, hr1 .x13 (by decide), hx13st, bv64_add_sext12_nat (by decide)],
          fun r hr => (hr4 r hr.2.1).trans ((hr3 r hr.1).trans ((hr2 r).trans (hr1 r hr.2.2)))⟩
      · simp only [h0, ne_eq, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc1) hpc1
            (by rw [hx14_v, show t / 2 ^ 8 = 0 by omega, getReg_x0])
            (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨u2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide), hpc2,
          hm2.trans hm1, (hr2 .x12).trans ((hr1 .x12 (by decide)).trans hx12st),
          (hr2 .x13).trans ((hr1 .x13 (by decide)).trans hx13st),
          fun r hr => (hr2 r).trans (hr1 r hr.2.2)⟩
    · obtain ⟨u1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpcst) hpcst (by decide)
      have hx14_v : u1.getReg .x14 = BitVec.ofNat 64 (t / 2 ^ 4) := by rw [hx14_1, hx12st]; exact hdiv_eq
      by_cases h0 : t / 2 ^ 4 ≠ 0
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc1) hpc1
            (by rw [hx14_v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact h0 this)
        obtain ⟨u3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨u4, r4, hpc4, hm4, hx13_4, hr4⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc3) hpc3 (by decide)
        exact ⟨u4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4), hpc4,
          hm4.trans (hm3.trans (hm2.trans hm1)),
          (hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x14).trans hx14_v)),
          by rw [hx13_4, hr3 .x13 (by decide), hr2 .x13, hr1 .x13 (by decide), hx13st, bv64_add_sext12_nat (by decide)],
          fun r hr => (hr4 r hr.2.1).trans ((hr3 r hr.1).trans ((hr2 r).trans (hr1 r hr.2.2)))⟩
      · simp only [h0, ne_eq, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc1) hpc1
            (by rw [hx14_v, show t / 2 ^ 4 = 0 by omega, getReg_x0])
            (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨u2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide), hpc2,
          hm2.trans hm1, (hr2 .x12).trans ((hr1 .x12 (by decide)).trans hx12st),
          (hr2 .x13).trans ((hr1 .x13 (by decide)).trans hx13st),
          fun r hr => (hr2 r).trans (hr1 r hr.2.2)⟩
    · obtain ⟨u1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpcst) hpcst (by decide)
      have hx14_v : u1.getReg .x14 = BitVec.ofNat 64 (t / 2 ^ 2) := by rw [hx14_1, hx12st]; exact hdiv_eq
      by_cases h0 : t / 2 ^ 2 ≠ 0
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc1) hpc1
            (by rw [hx14_v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact h0 this)
        obtain ⟨u3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨u4, r4, hpc4, hm4, hx13_4, hr4⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpc3) hpc3 (by decide)
        exact ⟨u4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4), hpc4,
          hm4.trans (hm3.trans (hm2.trans hm1)),
          (hr4 .x12 (by decide)).trans (hx12_3.trans ((hr2 .x14).trans hx14_v)),
          by rw [hx13_4, hr3 .x13 (by decide), hr2 .x13, hr1 .x13 (by decide), hx13st, bv64_add_sext12_nat (by decide)],
          fun r hr => (hr4 r hr.2.1).trans ((hr3 r hr.1).trans ((hr2 r).trans (hr1 r hr.2.2)))⟩
      · simp only [h0, ne_eq, ↓reduceIte]
        obtain ⟨u2, r2, hpc2, hm2, hr2⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc1) hpc1
            (by rw [hx14_v, show t / 2 ^ 2 = 0 by omega, getReg_x0])
            (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨u2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide), hpc2,
          hm2.trans hm1, (hr2 .x12).trans ((hr1 .x12 (by decide)).trans hx12st),
          (hr2 .x13).trans ((hr1 .x13 (by decide)).trans hx13st),
          fun r hr => (hr2 r).trans (hr1 r hr.2.2)⟩
  obtain ⟨v1, rv1, hpc1, hm1, hx12_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc) hpc (by decide)
  obtain ⟨v2, rv2, hpc2, hm2, hx13_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨v3, rv3, hpc3, hm3, hx12_3, hx13_3, hr3⟩ :=
    hstage 26 8 c 0 v2 (Or.inl ⟨rfl, rfl⟩) hc (by decide) hpc2
      ((hr2 .x12 (by decide)).trans (hx12_1.trans hx5)) (hx13_2.trans sext12_zero)
  set p1 := if c / 256 ≠ 0 then (c / 256, 8) else (c, 0)
  have hp1_lt : p1.1 < 2 ^ 16 ∧ p1.2 ≤ 8 := by dsimp only [p1]; split_ifs <;> omega
  obtain ⟨v4, rv4, hpc4, hm4, hx12_4, hx13_4, hr4⟩ :=
    hstage 30 4 p1.1 p1.2 v3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hp1_lt.1 (by omega) hpc3 hx12_3 hx13_3
  set p2 := if p1.1 / 16 ≠ 0 then (p1.1 / 16, p1.2 + 4) else (p1.1, p1.2)
  have hp2_lt : p2.1 < 2 ^ 16 ∧ p2.2 ≤ 12 := by dsimp only [p2]; split_ifs <;> omega
  obtain ⟨v5, rv5, hpc5, hm5, hx12_5, hx13_5, hr5⟩ :=
    hstage 34 2 p2.1 p2.2 v4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hp2_lt.1 (by omega) hpc4 hx12_4 hx13_4
  set p3 := if p2.1 / 4 ≠ 0 then (p2.1 / 4, p2.2 + 2) else (p2.1, p2.2)
  have hp3_lt : p3.1 < 2 ^ 16 := by dsimp only [p3]; split_ifs <;> omega
  obtain ⟨v6, rv6, hpc6, hm6, hx14_6, hr6⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨v7, rv7, hpc7, hm7, hx13_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpc6) hpc6 (by decide)
  have hx13_eq : v7.getReg .x13 = BitVec.ofNat 64 (Nat.log2 c) := by
    have h1 : (1 : BitVec 6).toNat = 1 := rfl
    have hp3_1 : (if p2.1 / 2 ^ 2 ≠ 0 then (p2.1 / 2 ^ 2, p2.2 + 2) else (p2.1, p2.2)).1 = p3.1 := rfl
    have hp3_2 : (if p2.1 / 2 ^ 2 ≠ 0 then (p2.1 / 2 ^ 2, p2.2 + 2) else (p2.1, p2.2)).2 = p3.2 := rfl
    rw [hx13_7, hr6 .x13 (by decide), hx13_5, hx14_6, hx12_5, h1, hp3_1, hp3_2]
    have hshr : BitVec.ofNat 64 p3.1 >>> 1 = BitVec.ofNat 64 (p3.1 / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          Nat.shiftRight_eq_div_pow, pow_one]
    have hlog_eq : p3.2 + p3.1 / 2 = log2U16 c := rfl
    rw [hshr, bv64_add, hlog_eq, log2U16_eq hc1 hc]
  exact ⟨v7, (((((GuardedRunsLe.of_exact (rv1.thenDo rv2)).thenDo rv3).thenDo rv4).thenDo rv5).thenDo
      (GuardedRunsLe.of_exact (rv6.thenDo rv7))).mono (by decide) (by decide),
    hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hx13_eq,
    fun r hr => (hr7 r hr.2.1).trans ((hr6 r hr.2.2).trans ((hr5 r hr).trans ((hr4 r hr).trans
      ((hr3 r hr).trans ((hr2 r hr.2.1).trans (hr1 r hr.1))))))⟩

/-- Helper 4: `unpackProthCode` `[40..50] → ret` (`≤ 11` steps): returns `a0 = s_p` & `a1 = p_fp32`. -/
private theorem unpackProth_finish {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {e : ProthEntry} {s3 : State}
    (hslice : SliceAt image base unpackProthCode)
    (hc1 : 1 ≤ e.c) (hc : e.c < 2 ^ 16) (ha6 : 6 ≤ e.a) (ha : e.a ≤ 134)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s3.pc = pcAt (base + 40)) (hra : s3.getReg .x1 = pcAt ret)
    (hx5 : s3.getReg .x5 = BitVec.ofNat 64 e.c)
    (hx6 : s3.getReg .x6 = BitVec.ofNat 64 e.a)
    (hx7 : s3.getReg .x7 = 1#64)
    (hx13 : s3.getReg .x13 = BitVec.ofNat 64 (Nat.log2 e.c)) :
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    ∃ sf : State, GuardedRunsLe regions image s3 sf 11 11 ∧
      sf.pc = pcAt ret ∧ sf.mem = s3.mem ∧
      sf.getReg .x10 = BitVec.ofNat 64 sp ∧
      sf.getReg .x11 = BitVec.ofNat 64 pFp32 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s3.getReg r) := by
  set L := Nat.log2 e.c
  have hL_le : L ≤ 15 := by
    by_contra h
    have h1 : 2 ^ 16 ≤ e.c := (Nat.le_log2 (by omega)).mp (by omega)
    omega
  have hlogp : Nat.log2 e.val = L + e.a := nat_log2_proth hc1 (by omega)
  have hsp : Nat.log2 e.val - 3 = L + e.a - 3 := by rw [hlogp]
  have hpfp_eq : (e.val * 2 ^ 32) / 2 ^ (L + e.a - 3) =
      e.c * 2 ^ (35 - L) + (if L + e.a ≤ 35 then 2 ^ (35 - (L + e.a)) else 0) := by
    unfold ProthEntry.val
    have h35 : 35 - L + (L + e.a - 3) = e.a + 32 := by omega
    have hterm1 : (e.c * 2 ^ e.a) * 2 ^ 32 = (e.c * 2 ^ (35 - L)) * 2 ^ (L + e.a - 3) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, h35]
    rw [Nat.add_mul, Nat.one_mul, hterm1, Nat.add_comm,
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (L + e.a - 3)), Nat.add_comm]
    congr 1
    by_cases hle : L + e.a ≤ 35
    · simp only [hle, ↓reduceIte]
      have h32 : 32 = (35 - (L + e.a)) + (L + e.a - 3) := by omega
      conv_lhs => rw [h32, Nat.pow_add]
      exact Nat.mul_div_cancel _ (by positivity)
    · simp only [hle, ↓reduceIte]
      exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hc_sh_lt : e.c * 2 ^ (35 - L) < 2 ^ 36 := by
    have hlt : e.c < 2 ^ (L + 1) := Nat.lt_log2_self
    have hm : e.c * 2 ^ (35 - L) < 2 ^ (L + 1) * 2 ^ (35 - L) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    rwa [← Nat.pow_add, show L + 1 + (35 - L) = 36 by omega] at hm
  obtain ⟨u1, r1, hpc1, hm1, hx10_1, hr1⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc) hpc (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx15_3, hr3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx11_4, hr4⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc3) hpc3 (by decide)
  have r14 := ((r1.thenDo r2).thenDo r3).thenDo r4
  have hm4s : u4.mem = s3.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx10_4 : u4.getReg .x10 = BitVec.ofNat 64 (L + e.a) := by
    rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, hx13, hx6, bv64_add]
  have hx14_4 : u4.getReg .x14 = BitVec.ofNat 64 35 := by
    rw [hr4 .x14 (by decide), hr3 .x14 (by decide), hx14_2, sext12_ofNat (by decide)]
  have hx11_4eq : u4.getReg .x11 = BitVec.ofNat 64 (e.c * 2 ^ (35 - L)) := by
    have hx15_eq : u3.getReg .x15 = BitVec.ofNat 64 (35 - L) := by
      rw [hx15_3, hx14_2, sext12_ofNat (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    rw [hx11_4, hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5, hx15_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt (by omega : 35 - L < 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  have hmid : ∃ u8 : State, GuardedRunsLe regions image u4 u8 4 4 ∧
      u8.pc = pcAt (base + 48) ∧ u8.mem = s3.mem ∧
      u8.getReg .x10 = BitVec.ofNat 64 (L + e.a) ∧
      u8.getReg .x11 = BitVec.ofNat 64 ((e.val * 2 ^ 32) / 2 ^ (L + e.a - 3)) ∧
      (∀ r, IsBabaiSaved r → u8.getReg r = s3.getReg r) := by
    have hsav4 : ∀ r, IsBabaiSaved r → u4.getReg r = s3.getReg r := fun r hr => by
      have hne := isBabaiSaved_ne_s3Temps hr
      exact (hr4 r hne.2.2.2.2.1).trans ((hr3 r hne.2.2.2.2.2.2.2.2.1).trans
        ((hr2 r hne.2.2.2.2.2.2.2.1).trans (hr1 r hne.2.2.2.1)))
    by_cases hgt : 35 < L + e.a
    · obtain ⟨u5, r5, hpc5, hm5, hr5⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc4) hpc4
          (by rw [hx14_4, hx10_4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hgt)
          (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨u5, (GuardedRunsLe.of_exact r5).mono (by decide) (by decide), hpc5, hm5.trans hm4s,
        (hr5 .x10).trans hx10_4, ?_, fun r hr => (hr5 r).trans (hsav4 r hr)⟩
      rw [hr5 .x11, hx11_4eq, hpfp_eq]; simp only [show ¬(L + e.a ≤ 35) by omega, ↓reduceIte, Nat.add_zero]
    · obtain ⟨u5, r5, hpc5, hm5, hr5⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc4) hpc4
          (by rw [hx14_4, hx10_4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨u6, r6, hpc6, hm6, hx15_6, hr6⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc5) hpc5 (by decide)
      obtain ⟨u7, r7, hpc7, hm7, hx16_7, hr7⟩ :=
        step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpc6) hpc6 (by decide)
      obtain ⟨u8, r8, hpc8, hm8, hx11_8, hr8⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpc7) hpc7 (by decide)
      have hx15_6eq : u6.getReg .x15 = BitVec.ofNat 64 (35 - (L + e.a)) := by
        rw [hx15_6, hr5 .x14, hx14_4, hr5 .x10, hx10_4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      have hx16_7eq : u7.getReg .x16 = BitVec.ofNat 64 (2 ^ (35 - (L + e.a))) := by
        have hx7_6 : u6.getReg .x7 = 1#64 :=
          (hr6 .x7 (by decide)).trans ((hr5 .x7).trans ((hr4 .x7 (by decide)).trans
            ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hx7)))))
        rw [hx16_7, hx7_6, hx15_6eq]
        apply BitVec.eq_of_toNat_eq
        have hp_lt : 2 ^ (35 - (L + e.a)) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, bv64_toNat_eq (by omega),
            Nat.mod_eq_of_lt (by omega : 35 - (L + e.a) < 64), Nat.shiftLeft_eq, Nat.one_mul,
            Nat.mod_eq_of_lt hp_lt, bv64_toNat_eq hp_lt]
      refine ⟨u8, GuardedRunsLe.of_exact (((r5.thenDo r6).thenDo r7).thenDo r8), hpc8,
        hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4s))),
        (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10).trans hx10_4))),
        ?_, fun r hr => by
          have hne := isBabaiSaved_ne_s3Temps hr
          exact (hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.2.2.1).trans
            ((hr6 r hne.2.2.2.2.2.2.2.2.1).trans ((hr5 r).trans (hsav4 r hr))))⟩
      rw [hx11_8, hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11, hx11_4eq, hx16_7eq, bv64_add, hpfp_eq]
      simp only [show L + e.a ≤ 35 by omega, ↓reduceIte]
  obtain ⟨u8, rmid, hpc8, hm8, hx10_8, hx11_8, hsav8⟩ := hmid
  obtain ⟨u9, r9, hpc9, hm9, hx16_9, hr9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx10_10, hr10⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpc9) hpc9 (by decide)
  have hra10 : u10.getReg .x1 = pcAt ret :=
    (hr10 .x1 (by decide)).trans ((hr9 .x1 (by decide)).trans ((hsav8 .x1 (by decide)).trans hra))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpc10) hpc10 hra10 hret
  refine ⟨sf, (((GuardedRunsLe.of_exact r14).thenDo rmid).thenDo (GuardedRunsLe.of_exact ((r9.thenDo r10).thenDo rf))).mono
      (by decide) (by decide),
    hpcf, hmf.trans (hm10.trans (hm9.trans hm8)), ?_,
    (hrf .x11).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans (hx11_8.trans (by rw [hsp])))),
    fun r hr => by
      have hne := isBabaiSaved_ne_s3Temps hr
      exact (hrf r).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.2.2.2.2.1).trans (hsav8 r hr)))⟩
  rw [hrf .x10, hx10_10, hr9 .x10 (by decide), hx10_8, hx16_9, sext12_ofNat (by decide), hsp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega

/-- **Exact Specification of `unpackProthCode`:**
Unpacks `packProthWord e` for any certified Proth entry `e` (`1 ≤ e.c < 2^{16}`, `6 ≤ e.a ≤ 134`, `e.w < 2^{32}`),
writing exact 4-limb `e.val` into `pPtr` (`pPtr[3] = 0`) and returning `a0 = s_p = Nat.log2 e.val - 3`
and `a1 = p_fp32 = (e.val * 2^32) / 2^{s_p} ∈ [2^{35}, 2^{36})` in `≤ 51` cycles! -/
theorem unpackProth_spec {regions : MemoryRegions} {image : Image}
    {base pPtr ret : Nat} {e : ProthEntry} {s : State}
    (hslice : SliceAt image base unpackProthCode)
    (hpBuf : BufOk regions image pPtr 4 true)
    (hc1 : 1 ≤ e.c) (hc : e.c < 2 ^ 16) (ha6 : 6 ≤ e.a) (ha : e.a ≤ 134) (hw : e.w < 2 ^ 32)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = packProthWord e)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pPtr) :
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    ∃ sf : State, GuardedRunsLe regions image s sf 51 51 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf pPtr (pPtr + 32) ∧
      getU sf pPtr 4 = e.val ∧
      rdW sf (pPtr + 24) = 0#64 ∧
      sf.getReg .x10 = BitVec.ofNat 64 sp ∧
      sf.getReg .x11 = BitVec.ofNat 64 pFp32 ∧
      2 ^ 35 ≤ pFp32 ∧ pFp32 < 2 ^ 36 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hmo1, hw0, hw1, hw2, hw3, hx5_1, hx6_1, hx7_1, hx11_1, hx12_1, hx14_1, hx15_1, hsav1⟩ :=
    unpackProth_part1 (regions := regions) hslice hpBuf hc1 hc ha6 ha hw hpc hx10 hx11
  obtain ⟨s2, r2, hpc2, hmo2, hgetU2, hw3_2, hoth2⟩ :=
    unpackProth_storeP (regions := regions) hslice hpBuf hc1 hc ha6 ha hpc1 hw0 hw1 hw2 hw3 hx11_1 hx12_1 hx14_1 hx15_1
  obtain ⟨s3, r3, hpc3, hm3, hx13_3, hoth3⟩ :=
    unpackProth_log2 (regions := regions) hslice hc1 hc hpc2 ((hoth2 .x5 (by decide)).trans hx5_1)
  have hsav3 : ∀ r, IsBabaiSaved r → s3.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hoth3 r ⟨hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1⟩).trans
      ((hoth2 r ⟨hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1⟩).trans (hsav1 r hr))
  obtain ⟨sf, r4, hpcf, hm4, hx10_f, hx11_f, hsav4⟩ :=
    unpackProth_finish (regions := regions) hslice hc1 hc ha6 ha hret hpc3
      ((hsav3 .x1 (by decide)).trans hra)
      ((hoth3 .x5 (by decide)).trans ((hoth2 .x5 (by decide)).trans hx5_1))
      ((hoth3 .x6 (by decide)).trans ((hoth2 .x6 (by decide)).trans hx6_1))
      ((hoth3 .x7 (by decide)).trans ((hoth2 .x7 (by decide)).trans hx7_1))
      hx13_3
  have hm_f2 : sf.mem = s2.mem := hm4.trans hm3
  have hlogp : Nat.log2 e.val = Nat.log2 e.c + e.a := nat_log2_proth hc1 (by omega)
  have hp_pos : e.val ≠ 0 := by unfold ProthEntry.val; positivity
  have hp_lo : 2 ^ Nat.log2 e.val ≤ e.val := Nat.log2_self_le hp_pos
  have hp_hi : e.val < 2 ^ (Nat.log2 e.val + 1) := Nat.lt_log2_self
  have hfp_lo : 2 ^ 35 ≤ (e.val * 2 ^ 32) / 2 ^ (Nat.log2 e.val - 3) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 2 ^ 35 * 2 ^ (Nat.log2 e.val - 3) = 2 ^ Nat.log2 e.val * 2 ^ 32 := by
      rw [← Nat.pow_add, ← Nat.pow_add, show 35 + (Nat.log2 e.val - 3) = Nat.log2 e.val + 32 by omega]
    rw [h1]; exact Nat.mul_le_mul_right _ hp_lo
  have hfp_hi : (e.val * 2 ^ 32) / 2 ^ (Nat.log2 e.val - 3) < 2 ^ 36 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 : 2 ^ 36 * 2 ^ (Nat.log2 e.val - 3) = 2 ^ (Nat.log2 e.val + 1) * 2 ^ 32 := by
      rw [← Nat.pow_add, ← Nat.pow_add, show 36 + (Nat.log2 e.val - 3) = Nat.log2 e.val + 1 + 32 by omega]
    rw [h1]; exact Nat.mul_lt_mul_of_pos_right hp_hi (by decide)
  refine ⟨sf, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo r4).mono (by decide) (by decide),
    hpcf, (hmo1.trans hmo2).trans (MemOnlyIn.of_mem_eq hm_f2 _ _),
    (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_f2]).trans hgetU2,
    by unfold rdW MachineState.getMem; rw [hm_f2]; exact hw3_2,
    hx10_f, hx11_f, hfp_lo, hfp_hi, fun r hr => (hsav4 r hr).trans (hsav3 r hr)⟩

-- =====================================================================
-- Section 3: Relocatable `computeSTopSqCode` (30 Instrs, `≤ 37` Cyc)
-- =====================================================================

/-- Relocatable 30-instruction branchless `s_top_sq_fp32` calculator (`#158` & `#160`).
Inputs: `x10 = p_fp32 ∈ [2^{35}, 2^{36})`, `x11 = s0_fp32 ∈ [2^{32}, 2^{33})`,
`x12 = det_lo`, `x13 = det_hi` (`det < 2^{105}`), `x1 = pcAt ret`.
Zero memory writes, returns `(x10 = lo, x11 = hi)` of exact `computeSTopSqModel`! -/
def computeSTopSqCode : List Instruction :=
  [ .base (.MUL   .x5  .x10 .x10)                    -- 0:  lo(p^2)
  , .base (.MULHU .x6  .x10 .x10)                    -- 1:  hi(p^2)
  , .base (.SRLI  .x5  .x5  (32 : BitVec 6))         -- 2:  lo >>> 32
  , .base (.SLLI  .x6  .x6  (32 : BitVec 6))         -- 3:  hi <<< 32
  , .base (.OR    .x5  .x5  .x6)                     -- 4:  p2 = floor(p^2 / 2^32)
  , .base (.SLLI  .x5  .x5  (7 : BitVec 6))          -- 5:  128 * p2
  , .base (.MUL   .x6  .x11 .x11)                    -- 6:  lo(s0^2)
  , .base (.MULHU .x7  .x11 .x11)                    -- 7:  hi(s0^2)
  , .base (.SRLI  .x6  .x6  (32 : BitVec 6))         -- 8:  lo >>> 32
  , .base (.SLLI  .x7  .x7  (32 : BitVec 6))         -- 9:  hi <<< 32
  , .base (.OR    .x6  .x6  .x7)                     -- 10: s0sq = floor(s0^2 / 2^32)
  , .base (.MUL   .x7  .x5  .x6)                     -- 11: lo(128*p2*s0sq)
  , .base (.MULHU .x14 .x5  .x6)                     -- 12: hi(128*p2*s0sq)
  , .base (.SRLI  .x7  .x7  (32 : BitVec 6))         -- 13: lo >>> 32
  , .base (.SLLI  .x14 .x14 (32 : BitVec 6))         -- 14: hi <<< 32
  , .base (.OR    .x5  .x7  .x14)                    -- 15: f = floor((128*p2*s0sq) / 2^32)
  , .base (.MUL   .x6  .x12 .x5)                     -- 16: lo0 = det_lo * f
  , .base (.MULHU .x7  .x12 .x5)                     -- 17: hi0 = mulhu(det_lo, f)
  , .base (.MUL   .x14 .x13 .x5)                     -- 18: lo1 = det_hi * f
  , .base (.MULHU .x15 .x13 .x5)                     -- 19: hi1 = mulhu(det_hi, f)
  , .base (.ADD   .x14 .x7  .x14)                    -- 20: mid = hi0 + lo1
  , .base (.SLTU  .x16 .x14 .x7)                     -- 21: carry = (mid < hi0)
  , .base (.ADD   .x15 .x15 .x16)                    -- 22: top = hi1 + carry
  , .base (.SRLI  .x6  .x6  (32 : BitVec 6))         -- 23: lo0 >>> 32
  , .base (.SLLI  .x7  .x14 (32 : BitVec 6))         -- 24: mid <<< 32
  , .base (.OR    .x10 .x6  .x7)                     -- 25: a0 = res_lo
  , .base (.SRLI  .x14 .x14 (32 : BitVec 6))         -- 26: mid >>> 32
  , .base (.SLLI  .x15 .x15 (32 : BitVec 6))         -- 27: top <<< 32
  , .base (.OR    .x11 .x14 .x15)                    -- 28: a1 = res_hi
  , .base (.JALR  .x0  .x1  (0 : BitVec 12))         -- 29: ret
  ]

theorem computeSTopSqCode_length : computeSTopSqCode.length = 30 := rfl

theorem computeSTopSqCode_encodable : computeSTopSqCode.all isEncodable = true := by
  simp only [computeSTopSqCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?]
  rfl

/-- Helper A: `computeSTopSqCode` `[0..15] → 16` (`16` steps, `22` cycles): computes `x5 = f_fp32 < 2^49`. -/
private theorem computeSTopSq_partA {regions : MemoryRegions} {image : Image}
    {base pFp32 s0Fp32 : Nat} {s : State}
    (hslice : SliceAt image base computeSTopSqCode)
    (hpHi : pFp32 < 2 ^ 36) (hsHi : s0Fp32 < 2 ^ 33)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pFp32)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 s0Fp32) :
    let f := ((128 * ((pFp32 * pFp32) / 2 ^ 32)) * ((s0Fp32 * s0Fp32) / 2 ^ 32)) / 2 ^ 32
    ∃ s1 : State, GuardedRuns regions image s s1 16 22 ∧
      s1.pc = pcAt (base + 16) ∧ s1.mem = s.mem ∧
      s1.getReg .x5 = BitVec.ofNat 64 f ∧ f < 2 ^ 49 ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 → s1.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx7_8, hr8⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx6_9, hr9⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx7_10, hr10⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨u11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx7_12, hr12⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨u13, r13, hpc13, hm13, hx14_13, hr13⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨u14, r14, hpc14, hm14, hx7_14, hr14⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨u15, r15, hpc15, hm15, hx14_15, hr15⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨u16, r16, hpc16, hm16, hx5_16, hr16⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  have r18 := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have r916 := ((((((r9.thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16
  have hm16s : u16.mem = s.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans
      (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
  set p2 := (pFp32 * pFp32) / 2 ^ 32
  set s0sq := (s0Fp32 * s0Fp32) / 2 ^ 32
  set f := ((128 * p2) * s0sq) / 2 ^ 32
  have hp2_lt : p2 < 2 ^ 40 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; have := Nat.mul_lt_mul'' hpHi hpHi; omega
  have hs2_lt : s0sq < 2 ^ 34 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; have := Nat.mul_lt_mul'' hsHi hsHi; omega
  have hf_lt : f < 2 ^ 49 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have hmul : (128 * p2) * s0sq < (128 * 2 ^ 40) * 2 ^ 34 :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hp2_lt (by decide)) hs2_lt
    exact lt_of_lt_of_le hmul (by decide)
  have h32 : (32 : BitVec 6).toNat = 32 := rfl
  have hx5_5eq : u5.getReg .x5 = BitVec.ofNat 64 p2 := by
    rw [hx5_5, hr4 .x5 (by decide), hx5_3, hr2 .x5 (by decide), hx5_1, hx10,
        hx6_4, hr3 .x6 (by decide), hx6_2, hr1 .x10 (by decide), hx10, h32]
    apply BitVec.eq_of_toNat_eq
    have hp_nat : (BitVec.ofNat 64 pFp32).toNat = pFp32 := bv64_toNat_eq (by omega)
    rw [mul_shift32_eq _ _ (by rw [hp_nat]; have := Nat.mul_lt_mul'' hpHi hpHi; omega),
        hp_nat, bv64_toNat_eq (by omega)]
  have hx5_6eq : u6.getReg .x5 = BitVec.ofNat 64 (128 * p2) := by
    rw [hx5_6, hx5_5eq, show (7 : BitVec 6).toNat = 7 from rfl]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; ring
  have hx11_6 : u6.getReg .x11 = BitVec.ofNat 64 s0Fp32 :=
    (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans
      ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))))
  have hx6_11eq : u11.getReg .x6 = BitVec.ofNat 64 s0sq := by
    rw [hx6_11, hr10 .x6 (by decide), hx6_9, hr8 .x6 (by decide), hx6_7, hx11_6,
        hx7_10, hr9 .x7 (by decide), hx7_8, hr7 .x11 (by decide), hx11_6, h32]
    apply BitVec.eq_of_toNat_eq
    have hs_nat : (BitVec.ofNat 64 s0Fp32).toNat = s0Fp32 := bv64_toNat_eq (by omega)
    rw [mul_shift32_eq _ _ (by rw [hs_nat]; have := Nat.mul_lt_mul'' hsHi hsHi; omega),
        hs_nat, bv64_toNat_eq (by omega)]
  have hx5_11 : u11.getReg .x5 = BitVec.ofNat 64 (128 * p2) :=
    (hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans
      ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6eq))))
  have hx5_16eq : u16.getReg .x5 = BitVec.ofNat 64 f := by
    rw [hx5_16, hr15 .x7 (by decide), hx7_14, hr13 .x7 (by decide), hx7_12, hx5_11, hx6_11eq,
        hx14_15, hr14 .x14 (by decide), hx14_13, hr12 .x5 (by decide), hx5_11,
        hr12 .x6 (by decide), hx6_11eq, h32]
    apply BitVec.eq_of_toNat_eq
    have ha_nat : (BitVec.ofNat 64 (128 * p2)).toNat = 128 * p2 := bv64_toNat_eq (by omega)
    have hb_nat : (BitVec.ofNat 64 s0sq).toNat = s0sq := bv64_toNat_eq (by omega)
    have hprod : (128 * p2) * s0sq < 2 ^ 96 := by
      have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hp2_lt (by decide : 0 < 128)) hs2_lt
      exact lt_of_lt_of_le hm (by decide)
    rw [mul_shift32_eq _ _ (by rw [ha_nat, hb_nat]; exact hprod), ha_nat, hb_nat,
        bv64_toNat_eq (by omega)]
  exact ⟨u16, r18.thenDo r916, hpc16, hm16s, hx5_16eq, hf_lt, fun r hr =>
    (hr16 r hr.1).trans ((hr15 r hr.2.2.2).trans ((hr14 r hr.2.2.1).trans ((hr13 r hr.2.2.2).trans
      ((hr12 r hr.2.2.1).trans ((hr11 r hr.2.1).trans ((hr10 r hr.2.2.1).trans ((hr9 r hr.2.1).trans
        ((hr8 r hr.2.2.1).trans ((hr7 r hr.2.1).trans ((hr6 r hr.1).trans ((hr5 r hr.1).trans
          ((hr4 r hr.2.1).trans ((hr3 r hr.1).trans ((hr2 r hr.2.1).trans (hr1 r hr.1)))))))))))))))⟩

/-- **Exact Specification of `computeSTopSqCode` (`#158` & `#160`):**
Computes exact 128-bit `computeSTopSqModel pFp32 s0Fp32 detSqFp32` into `(a0 = lo, a1 = hi)`
in `30` steps / `40` cycles with zero memory writes and preserves `IsBabaiSaved`! -/
theorem computeSTopSq_spec {regions : MemoryRegions} {image : Image}
    {base pFp32 s0Fp32 detSqFp32 ret : Nat} {s : State}
    (hslice : SliceAt image base computeSTopSqCode)
    (hpHi : pFp32 < 2 ^ 36) (hsHi : s0Fp32 < 2 ^ 33) (hdHi : detSqFp32 < 2 ^ 105)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pFp32)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 s0Fp32)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (detSqFp32 % 2 ^ 64))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (detSqFp32 / 2 ^ 64)) :
    let res := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    ∃ sf : State, GuardedRuns regions image s sf 30 40 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = BitVec.ofNat 64 (res % 2 ^ 64) ∧
      sf.getReg .x11 = BitVec.ofNat 64 (res / 2 ^ 64) ∧
      (sf.getReg .x10).toNat + (sf.getReg .x11).toNat * 2 ^ 64 = res ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, rA, hpc16, hm16, hx5_16, hf_lt, hothA⟩ :=
    computeSTopSq_partA (regions := regions) hslice hpHi hsHi hpc hx10 hx11
  set f := ((128 * ((pFp32 * pFp32) / 2 ^ 32)) * ((s0Fp32 * s0Fp32) / 2 ^ 32)) / 2 ^ 32
  set dLo := BitVec.ofNat 64 (detSqFp32 % 2 ^ 64)
  set dHi := BitVec.ofNat 64 (detSqFp32 / 2 ^ 64)
  set fBv := BitVec.ofNat 64 f
  have hdHi_lt : detSqFp32 / 2 ^ 64 < 2 ^ 41 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le hdHi (by decide)
  have hx12_16 : s1.getReg .x12 = dLo := (hothA .x12 (by decide)).trans hx12
  have hx13_16 : s1.getReg .x13 = dHi := (hothA .x13 (by decide)).trans hx13
  obtain ⟨v1, rv1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨v2, rv2, hpc2, hm2, hx7_2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨v3, rv3, hpc3, hm3, hx14_3, hr3⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨v4, rv4, hpc4, hm4, hx15_4, hr4⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨v5, rv5, hpc5, hm5, hx14_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨v6, rv6, hpc6, hm6, hx16_6, hr6⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨v7, rv7, hpc7, hm7, hx15_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨v8, rv8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨v9, rv9, hpc9, hm9, hx7_9, hr9⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨v10, rv10, hpc10, hm10, hx10_10, hr10⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨v11, rv11, hpc11, hm11, hx14_11, hr11⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨v12, rv12, hpc12, hm12, hx15_12, hr12⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨v13, rv13, hpc13, hm13, hx11_13, hr13⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc12) hpc12 (by decide)
  have hsav13 : ∀ r, IsBabaiSaved r → v13.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hr13 r hne.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans
      ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.1).trans
        ((hr7 r hne.2.2.2.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.2.2.2.2.1).trans
          ((hr5 r hne.2.2.2.2.2.2.2.1).trans ((hr4 r hne.2.2.2.2.2.2.2.2.1).trans
            ((hr3 r hne.2.2.2.2.2.2.2.1).trans ((hr2 r hne.2.2.1).trans ((hr1 r hne.2.1).trans
              (hothA r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.2.1⟩)))))))))))))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc13) hpc13
      ((hsav13 .x1 (by decide)).trans hra) hret
  have rB1 := (((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7
  have rB2 := (((((rv8.thenDo rv9).thenDo rv10).thenDo rv11).thenDo rv12).thenDo rv13).thenDo rf
  have hmf_s : sf.mem = s.mem :=
    hmf.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans
      (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm16)))))))))))))
  -- Exact 192-bit product reconstruction:
  set lo0 := dLo * fBv
  set hi0 := rv64_mulhu dLo fBv
  set lo1 := dHi * fBv
  set hi1 := rv64_mulhu dHi fBv
  set mid := hi0 + lo1
  set carry := if BitVec.ult mid hi0 then 1#64 else 0#64
  set top := hi1 + carry
  have hv1_6 : v1.getReg .x6 = lo0 := by rw [hx6_1, hx12_16, hx5_16]
  have hv2_7 : v2.getReg .x7 = hi0 := by rw [hx7_2, hr1 .x12 (by decide), hx12_16, hr1 .x5 (by decide), hx5_16]
  have hv3_14 : v3.getReg .x14 = lo1 := by
    rw [hx14_3, hr2 .x13 (by decide), hr1 .x13 (by decide), hx13_16,
        hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_16]
  have hv4_15 : v4.getReg .x15 = hi1 := by
    rw [hx15_4, hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13_16,
        hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_16]
  have hv5_14 : v5.getReg .x14 = mid := by
    rw [hx14_5, hr4 .x7 (by decide), hr3 .x7 (by decide), hv2_7, hr4 .x14 (by decide), hv3_14]
  have hv6_16 : v6.getReg .x16 = carry := by
    rw [hx16_6, hv5_14, hr5 .x7 (by decide), hr4 .x7 (by decide), hr3 .x7 (by decide), hv2_7]
  have hv7_15 : v7.getReg .x15 = top := by
    rw [hx15_7, hr6 .x15 (by decide), hr5 .x15 (by decide), hv4_15, hv6_16]
  have h32 : (32 : BitVec 6).toNat = 32 := rfl
  have hsf_10 : sf.getReg .x10 = (lo0 >>> 32) ||| (mid <<< 32) := by
    rw [hrf .x10, hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide), hx10_10,
        hr9 .x6 (by decide), hx6_8, hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide),
        hr4 .x6 (by decide), hr3 .x6 (by decide), hr2 .x6 (by decide), hv1_6,
        hx7_9, hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hv5_14, h32]
  have hsf_11 : sf.getReg .x11 = (mid >>> 32) ||| (top <<< 32) := by
    rw [hrf .x11, hx11_13, hr12 .x14 (by decide), hx14_11, hr10 .x14 (by decide), hr9 .x14 (by decide),
        hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hv5_14,
        hx15_12, hr11 .x15 (by decide), hr10 .x15 (by decide), hr9 .x15 (by decide),
        hr8 .x15 (by decide), hv7_15, h32]
  have hcomb0 := rv64_mul_mulhu_combine dLo fBv
  have hcomb1 := rv64_mul_mulhu_combine dHi fBv
  have hadd := add_carry_eq_left hi0 lo1
  have hhi1_lt : hi1.toNat < 2 ^ 26 := by
    have hd1 : dHi.toNat < 2 ^ 41 := by rw [bv64_toNat_eq (by omega)]; exact hdHi_lt
    have hf1 : fBv.toNat < 2 ^ 49 := by rw [bv64_toNat_eq (by omega)]; exact hf_lt
    have hm : dHi.toNat * fBv.toNat < 2 ^ 41 * 2 ^ 49 := Nat.mul_lt_mul'' hd1 hf1
    have hcomb1' : lo1.toNat + hi1.toNat * 2 ^ 64 = dHi.toNat * fBv.toNat := hcomb1
    omega
  have hc_le : carry.toNat ≤ 1 := by dsimp only [carry]; split_ifs <;> decide
  have htop_eq : top.toNat = hi1.toNat + carry.toNat := by
    dsimp only [top]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have htop_lt : top.toNat < 2 ^ 32 := by omega
  have hdet_eq : dLo.toNat + dHi.toNat * 2 ^ 64 = detSqFp32 := by
    rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq (by omega), Nat.add_comm]
    exact Nat.div_add_mod' detSqFp32 (2 ^ 64)
  have hf_eq : fBv.toNat = f := bv64_toNat_eq (by omega)
  have h192 : lo0.toNat + mid.toNat * 2 ^ 64 + top.toNat * 2 ^ 128 = detSqFp32 * f := by
    rw [← hdet_eq, ← hf_eq, htop_eq,
        show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add]]
    have h1 : (dLo.toNat + dHi.toNat * 2 ^ 64) * fBv.toNat =
        (lo0.toNat + hi0.toNat * 2 ^ 64) + (lo1.toNat + hi1.toNat * 2 ^ 64) * 2 ^ 64 := by
      rw [Nat.add_mul, ← hcomb0, Nat.mul_right_comm, ← hcomb1]
    rw [h1]
    have h2 : hi0.toNat + lo1.toNat = mid.toNat + carry.toNat * 2 ^ 64 := hadd.symm
    have h3 : (lo0.toNat + hi0.toNat * 2 ^ 64) + (lo1.toNat + hi1.toNat * 2 ^ 64) * 2 ^ 64 =
        lo0.toNat + (hi0.toNat + lo1.toNat) * 2 ^ 64 + hi1.toNat * (2 ^ 64 * 2 ^ 64) := by ring
    rw [h3, h2]; ring
  have hmid_or : ((lo0 >>> 32) ||| (mid <<< 32)).toNat =
      lo0.toNat / 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hmod_mid : (mid <<< 32) = (BitVec.ofNat 64 (mid.toNat % 2 ^ 32)) <<< 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega),
          Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]
      have hm : mid.toNat * 2 ^ 32 = (mid.toNat % 2 ^ 32) * 2 ^ 32 + (mid.toNat / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) := by
        calc mid.toNat * 2 ^ 32
            = (2 ^ 32 * (mid.toNat / 2 ^ 32) + mid.toNat % 2 ^ 32) * 2 ^ 32 := by rw [Nat.div_add_mod]
          _ = (mid.toNat % 2 ^ 32) * 2 ^ 32 + (mid.toNat / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) := by ring
      rw [hm, Nat.add_mul_mod_self_right]
    rw [hmod_mid, or_srli32_slli32 _ _ (by rw [bv64_toNat_eq (by omega)]; exact Nat.mod_lt _ (by decide)),
        bv64_toNat_eq (by omega)]
  have htop_or : ((mid >>> 32) ||| (top <<< 32)).toNat = mid.toNat / 2 ^ 32 + top.toNat * 2 ^ 32 :=
    or_srli32_slli32 mid top htop_lt
  have hsum_eq : (sf.getReg .x10).toNat + (sf.getReg .x11).toNat * 2 ^ 64 =
      computeSTopSqModel pFp32 s0Fp32 detSqFp32 := by
    unfold computeSTopSqModel
    change (sf.getReg .x10).toNat + (sf.getReg .x11).toNat * 2 ^ 64 = (detSqFp32 * f) / 2 ^ 32
    rw [hsf_10, hsf_11, hmid_or, htop_or, ← h192]
    have hdiv : (lo0.toNat + mid.toNat * 2 ^ 64 + top.toNat * 2 ^ 128) / 2 ^ 32 =
        lo0.toNat / 2 ^ 32 + mid.toNat * 2 ^ 32 + top.toNat * 2 ^ 96 := by
      rw [show lo0.toNat + mid.toNat * 2 ^ 64 + top.toNat * 2 ^ 128 =
            lo0.toNat + (mid.toNat * 2 ^ 32 + top.toNat * 2 ^ 96) * 2 ^ 32 by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; ring,
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]
      ring
    rw [hdiv]
    have hm_dm : mid.toNat = (mid.toNat / 2 ^ 32) * 2 ^ 32 + mid.toNat % 2 ^ 32 := by
      have := Nat.div_add_mod mid.toNat (2 ^ 32); omega
    rw [show 2 ^ 96 = 2 ^ 32 * 2 ^ 64 by rw [← Nat.pow_add],
        show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add]]
    conv_rhs => rw [hm_dm]
    ring
  have h10_eq : sf.getReg .x10 = BitVec.ofNat 64 (computeSTopSqModel pFp32 s0Fp32 detSqFp32 % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), ← hsum_eq, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (sf.getReg .x10).isLt]
  have h11_eq : sf.getReg .x11 = BitVec.ofNat 64 (computeSTopSqModel pFp32 s0Fp32 detSqFp32 / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hdiv_res : computeSTopSqModel pFp32 s0Fp32 detSqFp32 / 2 ^ 64 = (sf.getReg .x11).toNat := by
      rw [← hsum_eq, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
          Nat.div_eq_of_lt (sf.getReg .x10).isLt, Nat.zero_add]
    rw [hdiv_res, bv64_toNat_eq (sf.getReg .x11).isLt]
  exact ⟨sf, (rA.thenDo rB1).thenDo rB2, hpcf, hmf_s, h10_eq, h11_eq, hsum_eq,
    fun r hr => (hrf r).trans (hsav13 r hr)⟩


end Submission.Tower
