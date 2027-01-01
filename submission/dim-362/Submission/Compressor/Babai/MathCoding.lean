module

public import Compressor.Babai.MathCore
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Project 3: Babai Compression — Bit-Stream Coding & Euclidean-Ball Non-Overflow (`MathCoding`)

This file proves:
1. **Zigzag Bijection (`ℤ ≃ ℕ`):** Exact inverse `unzigzag (zigzag z) = z`, matching RV64IM
   `(z << 1) ^ (z >>> 63)`, with `zigzag z ≤ 2 * |z|`.
2. **Exact Prefix-Free Bit-Stream Coding (General Golomb & Golomb-Rice):**
   - Unary (`1^q 0`, so `0` encodes to all-zero bits), MSB-first fixed-width binary,
     and truncated binary (`encodeTruncBin` / `decodeTruncBin`) for ANY modulus `M ≥ 1`.
   - Proves exact Golomb-Rice (`M = 2^m`) is definitionally identical to General Golomb at `2^m`.
   - Proves BOTH round-trip `decode (encode u ++ rest) = some (u, rest)` AND strict canonical
     converse `decode bs = some (u, rest) → bs = encode u ++ rest`.
3. **Canonical Zero-Padded Fixed-Width `PackedVec` (`BitVec B`) & 64-bit Word Array:**
   - `encodePacked` → `Option (BitVec B)` (zero-padded to `B` bits).
   - `decodePackedFast` (stops after `d` coordinates) and `decodePackedCanonical` (checks zero tail).
   - Exact partial bijection `encodePacked w = some p ↔ decodePackedCanonical p = some w`,
     canonical bit-equality `p₁ = p₂ ↔ w₁ = w₂`, and `BitVec (64 * words) ≃ (Fin words → BitVec 64)`.
4. **Deterministic Euclidean-Ball Cauchy-Schwarz Non-Overflow Theorems:**
   - Sharp real upper bounds on Golomb-Rice (`u / 2^m + m + 1`) and General Golomb
     (`u / M + log₂ M + (2 - 1 / ln 2 - log₂(ln 2))`).
   - Master Euclidean-ball total-bit bound for arbitrary moduli `G : Fin d → ℕ`.
   - Exact general `bits_per_vec` formula requested by `heuristic-remover`:
     `B ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (κ s))) + C * d`.
-/

@[expose] public section

namespace Compressor.Babai

open Finset

/-! ## Section 1: Zigzag Bijection `ℤ ≃ ℕ` -/

/-- Standard zigzag encoding `ℤ → ℕ`: `0 ↦ 0, -1 ↦ 1, 1 ↦ 2, -2 ↦ 3, 2 ↦ 4, ...`,
matching RV64IM `(z << 1) ^ (z >>> 63)`. -/
def zigzag (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Inverse zigzag decoding `ℕ → ℤ`. -/
def unzigzag (u : ℕ) : ℤ :=
  if u % 2 = 0 then ((u / 2 : ℕ) : ℤ) else -(((u / 2 + 1 : ℕ) : ℤ))

theorem unzigzag_zigzag (z : ℤ) : unzigzag (zigzag z) = z := by
  unfold zigzag unzigzag
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · omega

theorem zigzag_unzigzag (u : ℕ) : zigzag (unzigzag u) = u := by
  unfold zigzag unzigzag
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · omega

theorem zigzag_injective : Function.Injective zigzag := by
  intro z₁ z₂ h
  have := congrArg unzigzag h
  simpa only [unzigzag_zigzag] using this

/-- Bundled exact zigzag bijection `ℤ ≃ ℕ`. -/
def zigzagEquiv : ℤ ≃ ℕ where
  toFun := zigzag
  invFun := unzigzag
  left_inv := unzigzag_zigzag
  right_inv := zigzag_unzigzag

theorem zigzag_zero : zigzag 0 = 0 := rfl

theorem zigzag_le_two_mul_natAbs (z : ℤ) : zigzag z ≤ 2 * z.natAbs := by
  unfold zigzag
  split_ifs <;> omega

theorem zigzag_cast_le_two_mul_abs (z : ℤ) : (zigzag z : ℝ) ≤ 2 * |(z : ℝ)| := by
  have h1 : (zigzag z : ℝ) ≤ (2 * z.natAbs : ℕ) := by exact_mod_cast zigzag_le_two_mul_natAbs z
  have h2 : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast at h1
  linarith

/-! ## Section 2: Unary & Fixed-Width Binary Bit-Streams -/

/-- Unary code `1^q 0` (so `0` encodes to `[false]`). -/
def encodeUnary (q : ℕ) : List Bool :=
  List.replicate q true ++ [false]

/-- Prefix-free unary decoder. -/
def decodeUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: bs => some (0, bs)
  | true :: bs =>
    match decodeUnary bs with
    | none => none
    | some (q, rest) => some (q + 1, rest)

theorem encodeUnary_length (q : ℕ) : (encodeUnary q).length = q + 1 := by
  simp [encodeUnary]

theorem decodeUnary_encodeUnary (q : ℕ) (rest : List Bool) :
    decodeUnary (encodeUnary q ++ rest) = some (q, rest) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [encodeUnary, List.replicate_succ, List.cons_append] at ih ⊢
    simp only [decodeUnary, ih]

theorem encodeUnary_of_decodeUnary :
    ∀ (bs : List Bool) (q : ℕ) (rest : List Bool),
      decodeUnary bs = some (q, rest) → bs = encodeUnary q ++ rest
  | [], _, _, h => by simp [decodeUnary] at h
  | false :: bs, q, rest, h => by
    simp only [decodeUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: bs, q, rest, h => by
    simp only [decodeUnary] at h
    cases hd : decodeUnary bs with
    | none => simp [hd] at h
    | some qr =>
      rcases qr with ⟨q', rest'⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := encodeUnary_of_decodeUnary bs q' rest' hd
      simp only [encodeUnary, List.replicate_succ, List.cons_append]
      exact congrArg (true :: ·) ih

/-- MSB-first `k`-bit unsigned binary encoding. -/
def encodeFixed : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, v => decide (v / 2 ^ k % 2 = 1) :: encodeFixed k (v % 2 ^ k)

/-- MSB-first `k`-bit unsigned binary decoder. -/
def decodeFixed : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    match decodeFixed k bs with
    | none => none
    | some (v, rest) => some ((if b then 2 ^ k else 0) + v, rest)

theorem encodeFixed_length (k v : ℕ) : (encodeFixed k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [encodeFixed, ih]

theorem encodeFixed_zero (k : ℕ) : encodeFixed k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encodeFixed, ih, List.replicate_succ]

theorem decodeFixed_encodeFixed (k v : ℕ) (hv : v < 2 ^ k) (rest : List Bool) :
    decodeFixed k (encodeFixed k v ++ rest) = some (v, rest) := by
  induction k generalizing v with
  | zero =>
    have hv0 : v = 0 := by omega
    subst hv0
    rfl
  | succ k ih =>
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : v % 2 ^ k < 2 ^ k := Nat.mod_lt v hpow
    have hdiv_lt : v / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ, mul_comm] using hv
    simp only [encodeFixed, List.cons_append, decodeFixed, ih (v % 2 ^ k) hmod]
    congr 1
    have hval : (if decide (v / 2 ^ k % 2 = 1) then 2 ^ k else 0) + v % 2 ^ k = v := by
      have hdm := Nat.div_add_mod v (2 ^ k)
      have hcases : v / 2 ^ k = 0 ∨ v / 2 ^ k = 1 := by
        generalize v / 2 ^ k = q at hdiv_lt ⊢
        omega
      rcases hcases with h0 | h1
      · simp only [h0, mul_zero, zero_add] at hdm; simp [h0, hdm]
      · simp only [h1, mul_one] at hdm; simp [h1, hdm]
    exact Prod.ext hval rfl

theorem encodeFixed_of_decodeFixed :
    ∀ (k : ℕ) (bs : List Bool) (v : ℕ) (rest : List Bool),
      decodeFixed k bs = some (v, rest) → v < 2 ^ k ∧ bs = encodeFixed k v ++ rest
  | 0, bs, v, rest, h => by
    simp only [decodeFixed, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by norm_num, rfl⟩
  | _ + 1, [], _, _, h => by simp [decodeFixed] at h
  | k + 1, b :: bs, v, rest, h => by
    simp only [decodeFixed] at h
    cases hd : decodeFixed k bs with
    | none => simp [hd] at h
    | some vr =>
      rcases vr with ⟨v', rest'⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hv', hbs⟩ := encodeFixed_of_decodeFixed k bs v' rest' hd
      have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
      have hv_lt : (if b then 2 ^ k else 0) + v' < 2 ^ (k + 1) := by
        cases b <;> simp [pow_succ] <;> omega
      refine ⟨hv_lt, ?_⟩
      simp only [encodeFixed, List.cons_append]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hdiv : v' / 2 ^ k = 0 := Nat.div_eq_of_lt hv'
        have hmod : v' % 2 ^ k = v' := Nat.mod_eq_of_lt hv'
        simp [hdiv, hmod, hbs]
      · simp only [↓reduceIte]
        have hdiv : (2 ^ k + v') / 2 ^ k = 1 := by
          rw [Nat.add_div_left _ hpow, Nat.div_eq_of_lt hv']
        have hmod : (2 ^ k + v') % 2 ^ k = v' := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hv']
        simp [hdiv, hmod, hbs]

/-- LSB-split identity for MSB-first fixed-width encoding:
`encodeFixed (k + 1) v = encodeFixed k (v / 2) ++ [decide (v % 2 = 1)]`. -/
theorem encodeFixed_succ_eq_append (k v : ℕ) :
    encodeFixed (k + 1) v = encodeFixed k (v / 2) ++ [decide (v % 2 = 1)] := by
  induction k generalizing v with
  | zero =>
    simp [encodeFixed]
  | succ k ih =>
    have hdiv : v / 2 ^ (k + 1) = (v / 2) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
    have hmod_div : (v % 2 ^ (k + 1)) / 2 = (v / 2) % 2 ^ k := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      rw [h1]
      have hdm : 2 * (2 ^ k * (v / (2 * 2 ^ k))) + v % (2 * 2 ^ k) = v := by
        rw [← mul_assoc]
        exact Nat.div_add_mod v (2 * 2 ^ k)
      have hlt : v % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt v (by positivity)
      have hdiv2 : v / 2 = 2 ^ k * (v / (2 * 2 ^ k)) + (v % (2 * 2 ^ k)) / 2 := by
        conv_lhs => rw [← hdm]
        exact Nat.mul_add_div (by norm_num) _ _
      symm
      rw [hdiv2, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod2 : (v % 2 ^ (k + 1)) % 2 = v % 2 := by
      have h2 : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [pow_succ, mul_comm]⟩
      exact Nat.mod_mod_of_dvd v h2
    conv_lhs => unfold encodeFixed
    rw [hdiv, ih (v % 2 ^ (k + 1)), hmod_div, hmod2]
    rfl

/-! ## Section 3: General Golomb (Truncated Binary) & Golomb-Rice Coding -/

/-- Truncated binary encoding of remainder `r < M` (`M ≥ 1`):
- For `M = 1`: empty bitstring `[]`.
- For `M ≥ 2`, `k = ⌈log₂ M⌉`, `t = 2^k - M`:
  - `r < t`: `(k - 1)`-bit MSB-first encoding of `r`.
  - `t ≤ r < M`: `k`-bit MSB-first encoding of `r + t`.
When `M = 2^m`, `t = 0` and this reduces identically to `encodeFixed m r`. -/
def encodeTruncBin (M r : ℕ) : List Bool :=
  if M ≤ 1 then []
  else
    let k := Nat.clog 2 M
    let t := 2 ^ k - M
    if r < t then encodeFixed (k - 1) r
    else encodeFixed k (r + t)

/-- Prefix-free truncated binary decoder for modulus `M ≥ 1`. -/
def decodeTruncBin (M : ℕ) (bs : List Bool) : Option (ℕ × List Bool) :=
  if M ≤ 1 then some (0, bs)
  else
    let k := Nat.clog 2 M
    let t := 2 ^ k - M
    match decodeFixed (k - 1) bs with
    | none => none
    | some (v, rest) =>
      if v < t then some (v, rest)
      else
        match rest with
        | [] => none
        | b :: rest' =>
          let r := 2 * v + (if b then 1 else 0) - t
          if r < M then some (r, rest') else none

theorem encodeTruncBin_pow_two (m r : ℕ) :
    encodeTruncBin (2 ^ m) r = encodeFixed m r := by
  cases m with
  | zero => simp [encodeTruncBin, encodeFixed]
  | succ m =>
    have hgt : ¬ (2 ^ (m + 1) ≤ 1) := by
      have : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp only [encodeTruncBin, hgt, ↓reduceIte, Nat.clog_pow 2 (m + 1) (by norm_num),
      Nat.sub_self, Nat.not_lt_zero, add_zero]

theorem decodeTruncBin_pow_two (m : ℕ) (bs : List Bool) :
    decodeTruncBin (2 ^ m) bs = decodeFixed m bs := by
  cases m with
  | zero => simp [decodeTruncBin, decodeFixed]
  | succ m =>
    have hgt : ¬ (2 ^ (m + 1) ≤ 1) := by
      have : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp only [decodeTruncBin, hgt, ↓reduceIte, Nat.clog_pow 2 (m + 1) (by norm_num),
      Nat.sub_self, Nat.not_lt_zero, Nat.add_sub_cancel, Nat.sub_zero]
    cases hd : decodeFixed m bs with
    | none =>
      -- If `decodeFixed m bs = none`, then `bs.length < m < m + 1`, so `decodeFixed (m+1) bs = none`
      symm
      cases h2 : decodeFixed (m + 1) bs with
      | none => rfl
      | some vr =>
        rcases vr with ⟨v, rest⟩
        obtain ⟨hv, hbs⟩ := encodeFixed_of_decodeFixed (m + 1) bs v rest h2
        rw [encodeFixed_succ_eq_append, List.append_assoc] at hbs
        have hdiv : v / 2 < 2 ^ m := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]
          simpa [pow_succ] using hv
        have hd' := decodeFixed_encodeFixed m (v / 2) hdiv ([decide (v % 2 = 1)] ++ rest)
        rw [← hbs, hd] at hd'
        cases hd'
    | some vr =>
      rcases vr with ⟨v, rest⟩
      obtain ⟨hv, hbs⟩ := encodeFixed_of_decodeFixed m bs v rest hd
      cases rest with
      | nil =>
        symm
        cases h2 : decodeFixed (m + 1) bs with
        | none => rfl
        | some vr2 =>
          rcases vr2 with ⟨v2, rest2⟩
          obtain ⟨_, hbs2⟩ := encodeFixed_of_decodeFixed (m + 1) bs v2 rest2 h2
          have hlen1 : bs.length = m := by rw [hbs, List.append_nil, encodeFixed_length]
          have hlen2 : m + 1 ≤ bs.length := by
            rw [hbs2, List.length_append, encodeFixed_length]; omega
          omega
      | cons b rest' =>
        have hr_lt : 2 * v + (if b then 1 else 0) < 2 ^ (m + 1) := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]; omega
          · simp only [↓reduceIte, pow_succ]; omega
        simp only [hr_lt, ↓reduceIte]
        have henc : encodeFixed (m + 1) (2 * v + if b then 1 else 0) =
            encodeFixed m v ++ [b] := by
          rw [encodeFixed_succ_eq_append]
          cases b
          · simp [show (2 * v) / 2 = v by omega]
          · simp [show (2 * v + 1) / 2 = v by omega, show (2 * v + 1) % 2 = 1 by omega]
        have hbs' : bs = encodeFixed (m + 1) (2 * v + if b then 1 else 0) ++ rest' := by
          rw [hbs, henc, List.append_assoc]
          rfl
        rw [hbs', decodeFixed_encodeFixed (m + 1) _ hr_lt rest']

theorem decodeTruncBin_encodeTruncBin {M r : ℕ} (hM : 0 < M) (hr : r < M) (rest : List Bool) :
    decodeTruncBin M (encodeTruncBin M r ++ rest) = some (r, rest) := by
  unfold encodeTruncBin decodeTruncBin
  split_ifs with hM1
  · have hr0 : r = 0 := by omega
    subst hr0
    rfl
  · dsimp only
    set k := Nat.clog 2 M
    set t := 2 ^ k - M
    have hM2 : 1 < M := by omega
    have hk_pos : 0 < k := Nat.clog_pos (by norm_num) hM2
    have hle_pow : M ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) M
    have hpred_lt : 2 ^ (k - 1) < M := Nat.pow_pred_clog_lt_self 2 hM2
    have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases hk : k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    have ht_lt : t < 2 ^ (k - 1) := by omega
    by_cases hrt : r < t
    · simp only [hrt, ↓reduceIte]
      have hr_lt_pow : r < 2 ^ (k - 1) := lt_trans hrt ht_lt
      rw [decodeFixed_encodeFixed (k - 1) r hr_lt_pow rest]
      simp [hrt]
    · simp only [hrt, ↓reduceIte]
      have hrt_ge : t ≤ r := Nat.le_of_not_lt hrt
      have hsum_lt : r + t < 2 ^ k := by omega
      have hdiv_lt : (r + t) / 2 < 2 ^ (k - 1) := by omega
      have hdiv_ge : t ≤ (r + t) / 2 := by omega
      have hsplit : encodeFixed k (r + t) =
          encodeFixed (k - 1) ((r + t) / 2) ++ [decide ((r + t) % 2 = 1)] := by
        cases hk : k with
        | zero => omega
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          exact encodeFixed_succ_eq_append k' (r + t)
      rw [hsplit, List.append_assoc, List.singleton_append,
        decodeFixed_encodeFixed (k - 1) ((r + t) / 2) hdiv_lt (decide ((r + t) % 2 = 1) :: rest)]
      dsimp only
      have hnotlt : ¬ ((r + t) / 2 < t) := Nat.not_lt_of_ge hdiv_ge
      simp only [hnotlt, ↓reduceIte]
      have hrec : 2 * ((r + t) / 2) + (if decide ((r + t) % 2 = 1) then 1 else 0) - t = r := by
        by_cases hodd : (r + t) % 2 = 1
        · simp [hodd]; omega
        · simp [hodd]; omega
      rw [hrec]
      simp [hr]

theorem encodeTruncBin_of_decodeTruncBin {M : ℕ} (hM : 0 < M)
    (bs : List Bool) (r : ℕ) (rest : List Bool)
    (h : decodeTruncBin M bs = some (r, rest)) :
    r < M ∧ bs = encodeTruncBin M r ++ rest := by
  unfold decodeTruncBin at h
  unfold encodeTruncBin
  split_ifs at h ⊢ with hM1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hM, rfl⟩
  · dsimp only at h ⊢
    set k := Nat.clog 2 M
    set t := 2 ^ k - M
    have hM2 : 1 < M := by omega
    have hk_pos : 0 < k := Nat.clog_pos (by norm_num) hM2
    have hle_pow : M ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) M
    have hpred_lt : 2 ^ (k - 1) < M := Nat.pow_pred_clog_lt_self 2 hM2
    have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases hk : k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    have ht_lt : t < 2 ^ (k - 1) := by omega
    cases hd : decodeFixed (k - 1) bs with
    | none => simp [hd] at h
    | some vr =>
      rcases vr with ⟨v, rest0⟩
      rw [hd] at h
      dsimp only at h
      obtain ⟨hv_lt, hbs⟩ := encodeFixed_of_decodeFixed (k - 1) bs v rest0 hd
      by_cases hvt : v < t
      · simp only [hvt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨lt_trans (lt_trans hvt ht_lt) hpred_lt, by simp [hvt, hbs]⟩
      · simp only [hvt, ↓reduceIte] at h
        cases rest0 with
        | nil => simp at h
        | cons b rest' =>
          dsimp only at h
          by_cases hr_lt : 2 * v + (if b then 1 else 0) - t < M
          · simp only [hr_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hge_t : ¬ (2 * v + (if b then 1 else 0) - t < t) := by omega
            have hadd : (2 * v + (if b then 1 else 0) - t) + t =
                2 * v + (if b then 1 else 0) := by omega
            refine ⟨hr_lt, ?_⟩
            simp only [hge_t, ↓reduceIte, hadd]
            have hsplit : encodeFixed k (2 * v + if b then 1 else 0) =
                encodeFixed (k - 1) v ++ [b] := by
              cases hk : k with
              | zero => omega
              | succ k' =>
                simp only [Nat.add_sub_cancel, encodeFixed_succ_eq_append]
                cases b
                · simp [show (2 * v) / 2 = v by omega]
                · simp [show (2 * v + 1) / 2 = v by omega, show (2 * v + 1) % 2 = 1 by omega]
            rw [hbs, hsplit, List.append_assoc]
            rfl
          · simp [hr_lt] at h

/-- General Golomb code of `u : ℕ` with modulus `M ≥ 1`: unary quotient `u / M` +
truncated binary remainder `u % M`. -/
def encodeGolomb (M u : ℕ) : List Bool :=
  encodeUnary (u / M) ++ encodeTruncBin M (u % M)

/-- General Golomb decoder for modulus `M ≥ 1`. -/
def decodeGolomb (M : ℕ) (bs : List Bool) : Option (ℕ × List Bool) :=
  match decodeUnary bs with
  | none => none
  | some (q, bs1) =>
    match decodeTruncBin M bs1 with
    | none => none
    | some (r, rest) => some (q * M + r, rest)

/-- Golomb-Rice code of `u : ℕ` with shift `m : ℕ` (`M = 2^m`). -/
def encodeGolombRice (m u : ℕ) : List Bool :=
  encodeUnary (u / 2 ^ m) ++ encodeFixed m (u % 2 ^ m)

/-- Golomb-Rice decoder with shift `m : ℕ` (`M = 2^m`). -/
def decodeGolombRice (m : ℕ) (bs : List Bool) : Option (ℕ × List Bool) :=
  match decodeUnary bs with
  | none => none
  | some (q, bs1) =>
    match decodeFixed m bs1 with
    | none => none
    | some (r, rest) => some (q * 2 ^ m + r, rest)

theorem encodeGolomb_pow_two (m u : ℕ) :
    encodeGolomb (2 ^ m) u = encodeGolombRice m u := by
  simp only [encodeGolomb, encodeGolombRice, encodeTruncBin_pow_two]

theorem decodeGolomb_pow_two (m : ℕ) (bs : List Bool) :
    decodeGolomb (2 ^ m) bs = decodeGolombRice m bs := by
  simp only [decodeGolomb, decodeGolombRice, decodeTruncBin_pow_two]

theorem decodeGolomb_encodeGolomb {M : ℕ} (hM : 0 < M) (u : ℕ) (rest : List Bool) :
    decodeGolomb M (encodeGolomb M u ++ rest) = some (u, rest) := by
  unfold encodeGolomb decodeGolomb
  rw [List.append_assoc, decodeUnary_encodeUnary]
  dsimp only
  rw [decodeTruncBin_encodeTruncBin hM (Nat.mod_lt u hM)]
  dsimp only
  congr 1
  exact Prod.ext (by rw [mul_comm, Nat.div_add_mod]) rfl

theorem encodeGolomb_of_decodeGolomb {M : ℕ} (hM : 0 < M)
    (bs : List Bool) (u : ℕ) (rest : List Bool)
    (h : decodeGolomb M bs = some (u, rest)) :
    bs = encodeGolomb M u ++ rest := by
  unfold decodeGolomb at h
  cases hu : decodeUnary bs with
  | none => simp [hu] at h
  | some qr =>
    rcases qr with ⟨q, bs1⟩
    simp only [hu] at h
    cases hr : decodeTruncBin M bs1 with
    | none => simp [hr] at h
    | some rr =>
      rcases rr with ⟨r, rest'⟩
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hbs := encodeUnary_of_decodeUnary bs q bs1 hu
      obtain ⟨hr_lt, hbs1⟩ := encodeTruncBin_of_decodeTruncBin hM bs1 r rest' hr
      have hdiv : (q * M + r) / M = q := by
        rw [mul_comm q M, Nat.mul_add_div hM, Nat.div_eq_of_lt hr_lt, add_zero]
      have hmod : (q * M + r) % M = r := by
        rw [mul_comm q M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      unfold encodeGolomb
      rw [hdiv, hmod, hbs, hbs1, List.append_assoc]

/-! ## Section 4: Vector Bit-Stream Coding & Canonical Zero-Padded `PackedVec` -/

/-- Encode a vector `q : Fin d → ℤ` to a prefix-free bit-stream using per-coordinate
General Golomb moduli `G : Fin d → ℕ` (includes Golomb-Rice at `G k = 2 ^ m k`). -/
def encodeVecGolomb : ∀ {d : ℕ}, (Fin d → ℕ) → (Fin d → ℤ) → List Bool
  | 0, _, _ => []
  | _ + 1, G, q =>
    encodeGolomb (G 0) (zigzag (q 0)) ++
      encodeVecGolomb (fun i => G i.succ) (fun i => q i.succ)

/-- Decode `d` coordinates from a General Golomb bit-stream. -/
def decodeVecGolomb : ∀ {d : ℕ}, (Fin d → ℕ) → List Bool → Option ((Fin d → ℤ) × List Bool)
  | 0, _, bs => some (Fin.elim0, bs)
  | _ + 1, G, bs =>
    match decodeGolomb (G 0) bs with
    | none => none
    | some (u, bs1) =>
      match decodeVecGolomb (fun i => G i.succ) bs1 with
      | none => none
      | some (qtail, rest) => some (Fin.cons (unzigzag u) qtail, rest)

theorem encodeVecGolomb_length : ∀ {d : ℕ} (G : Fin d → ℕ) (q : Fin d → ℤ),
    (encodeVecGolomb G q).length = ∑ k : Fin d, (encodeGolomb (G k) (zigzag (q k))).length
  | 0, _, _ => by simp [encodeVecGolomb]
  | _ + 1, G, q => by
    simp only [encodeVecGolomb, List.length_append, Fin.sum_univ_succ]
    rw [encodeVecGolomb_length]

theorem decodeVecGolomb_encodeVecGolomb :
    ∀ {d : ℕ} (G : Fin d → ℕ), (∀ k, 0 < G k) →
      ∀ (q : Fin d → ℤ) (rest : List Bool),
        decodeVecGolomb G (encodeVecGolomb G q ++ rest) = some (q, rest)
  | 0, _, _, q, rest => by
    simp only [encodeVecGolomb, List.nil_append, decodeVecGolomb, Option.some.injEq, Prod.mk.injEq,
      and_true]
    funext k
    exact Fin.elim0 k
  | _ + 1, G, hG, q, rest => by
    simp only [encodeVecGolomb, List.append_assoc, decodeVecGolomb]
    rw [decodeGolomb_encodeGolomb (hG 0)]
    dsimp only
    rw [decodeVecGolomb_encodeVecGolomb (fun i => G i.succ) (fun i => hG i.succ)]
    simp only [unzigzag_zigzag, Option.some.injEq, Prod.mk.injEq, and_true]
    funext k
    refine Fin.cases ?_ ?_ k <;> simp

theorem encodeVecGolomb_of_decodeVecGolomb :
    ∀ {d : ℕ} (G : Fin d → ℕ), (∀ k, 0 < G k) →
      ∀ (bs : List Bool) (q : Fin d → ℤ) (rest : List Bool),
        decodeVecGolomb G bs = some (q, rest) → bs = encodeVecGolomb G q ++ rest
  | 0, _, _, bs, q, rest, h => by
    simp only [decodeVecGolomb, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    rfl
  | _ + 1, G, hG, bs, q, rest, h => by
    simp only [decodeVecGolomb] at h
    cases h0 : decodeGolomb (G 0) bs with
    | none => simp [h0] at h
    | some ur =>
      rcases ur with ⟨u, bs1⟩
      simp only [h0] at h
      cases ht : decodeVecGolomb (fun i => G i.succ) bs1 with
      | none => simp [ht] at h
      | some qr =>
        rcases qr with ⟨qtail, rest'⟩
        simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hbs := encodeGolomb_of_decodeGolomb (hG 0) bs u bs1 h0
        have hbs1 := encodeVecGolomb_of_decodeVecGolomb (fun i => G i.succ) (fun i => hG i.succ)
          bs1 qtail rest' ht
        simp only [encodeVecGolomb, Fin.cons_zero, Fin.cons_succ, zigzag_unzigzag]
        rw [hbs, hbs1, List.append_assoc]

/-! ### Zero-Padded Fixed-Width `BitVec B` Packing -/

/-- Pack a bit-list LSB-first into a natural number. -/
def bitsToNatLE : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLE bs

theorem bitsToNatLE_testBit (bs : List Bool) (i : ℕ) :
    (bitsToNatLE bs).testBit i = if h : i < bs.length then bs[i] else false := by
  induction bs generalizing i with
  | nil => simp [bitsToNatLE]
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [bitsToNatLE, Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
        List.getElem_cons_zero]
      cases b <;> simp
    | succ i =>
      simp only [bitsToNatLE, Nat.testBit_succ, List.length_cons, Nat.succ_lt_succ_iff,
        List.getElem_cons_succ]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNatLE bs) / 2 = bitsToNatLE bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih i]

/-- Pack a bit-list (of length `≤ B`) into a canonical zero-padded `BitVec B`. -/
def packBits (B : ℕ) (bs : List Bool) : BitVec B :=
  BitVec.ofNat B (bitsToNatLE bs)

/-- Unpack a `BitVec B` into its length-`B` LSB-first bit-list. -/
def unpackBits {B : ℕ} (p : BitVec B) : List Bool :=
  List.ofFn (fun i : Fin B => p.getLsbD i.val)

theorem unpackBits_length {B : ℕ} (p : BitVec B) : (unpackBits p).length = B := by
  simp [unpackBits]

theorem unpackBits_packBits {B : ℕ} (bs : List Bool) (hlen : bs.length ≤ B) :
    unpackBits (packBits B bs) = bs ++ List.replicate (B - bs.length) false := by
  apply List.ext_getElem
  · simp [unpackBits, hlen]
  · intro i hi1 hi2
    simp only [unpackBits, packBits, List.getElem_ofFn, BitVec.getLsbD_ofNat]
    have hiB : i < B := by simpa [unpackBits] using hi1
    simp only [hiB, decide_true, Bool.true_and, bitsToNatLE_testBit]
    by_cases hlt : i < bs.length
    · simp [hlt, List.getElem_append_left]
    · simp [hlt, List.getElem_append_right (Nat.le_of_not_lt hlt)]

theorem unpackBits_injective {B : ℕ} : Function.Injective (@unpackBits B) := by
  intro p₁ p₂ h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hget := congrArg (fun l => l[i]?) h
  simp only [unpackBits, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- Full Babai + Golomb fixed-width canonical zero-padded encoder `w ↦ Option (BitVec B)`. -/
def encodePacked {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (G : Fin d → ℕ)
    (w : Fin d → ℤ) : Option (BitVec B) :=
  let bs := encodeVecGolomb G (babaiEncodeQ M P w)
  if bs.length ≤ B then some (packBits B bs) else none

/-- Fast decoder: decodes `d` coordinates and inverts Babai rounding (ignores trailing padding). -/
def decodePackedFast {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (G : Fin d → ℕ)
    (p : BitVec B) : Option (Fin d → ℤ) :=
  match decodeVecGolomb G (unpackBits p) with
  | none => none
  | some (q, _) => some (babaiDecodeW M P q)

/-- Canonical decoder: decodes `d` coordinates, verifies all trailing padding bits are zero,
and inverts Babai rounding. -/
def decodePackedCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (G : Fin d → ℕ)
    (p : BitVec B) : Option (Fin d → ℤ) :=
  match decodeVecGolomb G (unpackBits p) with
  | none => none
  | some (q, rest) =>
    if rest.all (fun b => !b) then some (babaiDecodeW M P q) else none

theorem encodePacked_isSome_iff {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (G : Fin d → ℕ)
    (w : Fin d → ℤ) :
    (encodePacked M P B G w).isSome ↔ (encodeVecGolomb G (babaiEncodeQ M P w)).length ≤ B := by
  unfold encodePacked
  dsimp only
  split_ifs with h <;> simp [h]

theorem decodePackedFast_encodePacked {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) (w : Fin d → ℤ) (p : BitVec B)
    (h : encodePacked M P B G w = some p) :
    decodePackedFast M P B G p = some w := by
  unfold encodePacked at h
  dsimp only at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    unfold decodePackedFast
    rw [unpackBits_packBits _ hlen, decodeVecGolomb_encodeVecGolomb G hG]
    dsimp only
    rw [babaiDecodeW_babaiEncodeQ]

theorem decodePackedCanonical_encodePacked {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) (w : Fin d → ℤ) (p : BitVec B)
    (h : encodePacked M P B G w = some p) :
    decodePackedCanonical M P B G p = some w := by
  unfold encodePacked at h
  dsimp only at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    unfold decodePackedCanonical
    rw [unpackBits_packBits _ hlen, decodeVecGolomb_encodeVecGolomb G hG]
    dsimp only
    rw [babaiDecodeW_babaiEncodeQ]
    have hall : (List.replicate (B - (encodeVecGolomb G (babaiEncodeQ M P w)).length) false).all
        (fun b => !b) = true := by
      simp [List.all_replicate]
    simp [hall]

private theorem eq_replicate_false_of_all_not :
    ∀ (l : List Bool), l.all (fun b => !b) = true → l = List.replicate l.length false
  | [], _ => rfl
  | b :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨rfl, hl⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) (eq_replicate_false_of_all_not l hl)

/-- Exact bit-representation uniqueness: if `decodePackedCanonical p = some w`, then `p` is
LITERALLY the unique canonical encoding `encodePacked w = some p`. -/
theorem encodePacked_of_decodePackedCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) (p : BitVec B) (w : Fin d → ℤ)
    (h : decodePackedCanonical M P B G p = some w) :
    encodePacked M P B G w = some p := by
  unfold decodePackedCanonical at h
  cases hd : decodeVecGolomb G (unpackBits p) with
  | none => simp [hd] at h
  | some qr =>
    rcases qr with ⟨q, rest⟩
    simp only [hd] at h
    split_ifs at h with hall
    · simp only [Option.some.injEq] at h
      subst h
      have hunpack := encodeVecGolomb_of_decodeVecGolomb G hG (unpackBits p) q rest hd
      have hq_eq : babaiEncodeQ M P (babaiDecodeW M P q) = q := babaiEncodeQ_babaiDecodeW M P q
      have hlen_total : (encodeVecGolomb G q).length + rest.length = B := by
        have := congrArg List.length hunpack
        rw [unpackBits_length, List.length_append] at this
        omega
      have hlen : (encodeVecGolomb G q).length ≤ B := by omega
      have hrest_eq : rest = List.replicate (B - (encodeVecGolomb G q).length) false := by
        have := eq_replicate_false_of_all_not rest hall
        have hrl : rest.length = B - (encodeVecGolomb G q).length := by omega
        rwa [hrl] at this
      have hp_eq : packBits B (encodeVecGolomb G q) = p := by
        apply unpackBits_injective
        rw [unpackBits_packBits _ hlen, hunpack, hrest_eq]
      unfold encodePacked
      dsimp only
      rw [hq_eq]
      simp [hlen, hp_eq]

/-- Exact partial bijection between integer vectors `w` and canonical `BitVec B` representations. -/
theorem encodePacked_iff_decodePackedCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) (w : Fin d → ℤ) (p : BitVec B) :
    encodePacked M P B G w = some p ↔ decodePackedCanonical M P B G p = some w :=
  ⟨decodePackedCanonical_encodePacked M P B G hG w p,
    encodePacked_of_decodePackedCanonical M P B G hG p w⟩

/-- Injectivity of `encodePacked`: identical packed bitvectors must come from the same `w`. -/
theorem encodePacked_injective {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) {w₁ w₂ : Fin d → ℤ} {p : BitVec B}
    (h1 : encodePacked M P B G w₁ = some p) (h2 : encodePacked M P B G w₂ = some p) :
    w₁ = w₂ := by
  have hd1 := decodePackedFast_encodePacked M P B G hG w₁ p h1
  have hd2 := decodePackedFast_encodePacked M P B G hG w₂ p h2
  rw [hd1] at hd2
  exact Option.some.inj hd2

/-- Canonical bit-equality for hash-table / 4-SUM deduplication: two successfully encoded
vectors have equal `BitVec B` representations if and only if they are the same vector `w`. -/
theorem encodePacked_canonical_eq {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (G : Fin d → ℕ) (hG : ∀ k, 0 < G k) {w₁ w₂ : Fin d → ℤ} {p₁ p₂ : BitVec B}
    (h1 : encodePacked M P B G w₁ = some p₁) (h2 : encodePacked M P B G w₂ = some p₂) :
    p₁ = p₂ ↔ w₁ = w₂ := by
  constructor
  · rintro rfl
    exact encodePacked_injective M P B G hG h1 h2
  · rintro rfl
    rw [h1] at h2
    exact Option.some.inj h2

/-! ### Exact Equivalence with 64-Bit Word Arrays (`Fin words → BitVec 64`) -/

/-- Split a `(64 * words)`-bit `BitVec` into `words` 64-bit little-endian words. -/
def bitVecToWords {words : ℕ} (p : BitVec (64 * words)) (i : Fin words) : BitVec 64 :=
  BitVec.ofNat 64 (p.toNat / 2 ^ (64 * i.val))

/-- Reassemble `words` 64-bit little-endian words into a `(64 * words)`-bit `BitVec`. -/
def wordsToBitVec {words : ℕ} (ws : Fin words → BitVec 64) : BitVec (64 * words) :=
  BitVec.ofNat (64 * words) (∑ i : Fin words, (ws i).toNat * 2 ^ (64 * i.val))

private theorem testBit_sum_words {words : ℕ} (ws : Fin words → BitVec 64) (b : ℕ)
    (hb : b < 64 * words) :
    (∑ i : Fin words, (ws i).toNat * 2 ^ (64 * i.val)).testBit b =
      (ws ⟨b / 64, by omega⟩).getLsbD (b % 64) := by
  let q : Fin words := ⟨b / 64, by omega⟩
  have hsplit : ∑ i : Fin words, (ws i).toNat * 2 ^ (64 * i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin words => i < q), (ws i).toNat * 2 ^ (64 * i.val)) +
      (ws q).toNat * 2 ^ (64 * q.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin words => q < i), (ws i).toNat * 2 ^ (64 * i.val)) := by
    have huniv : (Finset.univ : Finset (Fin words)) =
        insert q (Finset.univ.filter (fun i : Fin words => i < q) ∪
          Finset.univ.filter (fun i : Fin words => q < i)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i q with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin words => i < q))
        (Finset.univ.filter (fun i : Fin words => q < i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact absurd (lt_trans h1 h2) (lt_irrefl i)
    have hnotmem : q ∉ (Finset.univ.filter (fun i : Fin words => i < q) ∪
        Finset.univ.filter (fun i : Fin words => q < i)) := by
      simp
    conv_lhs => rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
    ring
  -- Bound the low sum `< 2^(64 * q.val)`
  have hlo_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin words => i < q),
      (ws i).toNat * 2 ^ (64 * i.val)) < 2 ^ (64 * q.val) := by
    have hbound : ∀ m : ℕ, m ≤ words →
        (∑ i ∈ Finset.univ.filter (fun i : Fin words => i.val < m),
          (ws i).toNat * 2 ^ (64 * i.val)) < 2 ^ (64 * m) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hempty : Finset.univ.filter (fun i : Fin words => i.val < 0) = ∅ := by
          ext i; simp
        rw [hempty, Finset.sum_empty]
        norm_num
      | succ m ih =>
        intro hm
        let km : Fin words := ⟨m, by omega⟩
        have hpart : Finset.univ.filter (fun i : Fin words => i.val < m + 1) =
            insert km (Finset.univ.filter (fun i : Fin words => i.val < m)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hi
            by_cases heq : i.val = m
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hi) <;> [exact Nat.lt_succ_self m; omega]
        have hnm : km ∉ Finset.univ.filter (fun i : Fin words => i.val < m) := by simp [km]
        rw [hpart, Finset.sum_insert hnm]
        have hih := ih (by omega)
        have hwi : (ws km).toNat < 2 ^ 64 := (ws km).isLt
        have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
          rw [← pow_add]; congr 1; omega
        have hmul : ((ws km).toNat + 1) * 2 ^ (64 * m) ≤ 2 ^ 64 * 2 ^ (64 * m) :=
          Nat.mul_le_mul_right _ hwi
        simp only [km] at hmul ⊢
        linarith
    exact hbound q.val (le_of_lt q.isLt)
  -- The high sum is divisible by `2 ^ (64 * (q.val + 1))`
  have hhi_dvd : 2 ^ (64 * (q.val + 1)) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin words => q < i), (ws i).toNat * 2 ^ (64 * i.val) := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have hle : 64 * (q.val + 1) ≤ 64 * i.val := by
      have : q.val < i.val := hi.2
      omega
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle) _
  obtain ⟨H, hH⟩ := hhi_dvd
  set L := ∑ i ∈ Finset.univ.filter (fun i : Fin words => i < q), (ws i).toNat * 2 ^ (64 * i.val)
  rw [hsplit, hH]
  have hb_eq : b % 64 + 64 * q.val = b := by dsimp [q]; omega
  have hpow_hi : 2 ^ (64 * (q.val + 1)) = 2 ^ (64 * q.val) * 2 ^ 64 := by
    rw [← pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have hdiv_all : (L + (ws q).toNat * 2 ^ (64 * q.val) + 2 ^ (64 * (q.val + 1)) * H) /
      2 ^ (64 * q.val) = (ws q).toNat + 2 ^ 64 * H := by
    rw [hpow_hi]
    have hpos : 0 < 2 ^ (64 * q.val) := Nat.two_pow_pos _
    have h1 : L + (ws q).toNat * 2 ^ (64 * q.val) + 2 ^ (64 * q.val) * 2 ^ 64 * H =
        L + ((ws q).toNat + 2 ^ 64 * H) * 2 ^ (64 * q.val) := by ring
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
  have htest_shift : ∀ (x : ℕ), x.testBit b = (x / 2 ^ (64 * q.val)).testBit (b % 64) := by
    intro x
    rw [Nat.testBit_div_two_pow, hb_eq]
  rw [htest_shift, hdiv_all]
  have hlt64 : b % 64 < 64 := Nat.mod_lt b (by norm_num)
  have hdiv_rem : ((ws q).toNat + 2 ^ 64 * H) / 2 ^ (b % 64) =
      (ws q).toNat / 2 ^ (b % 64) + 2 ^ (64 - b % 64) * H := by
    have hpow64 : 2 ^ 64 = 2 ^ (b % 64) * 2 ^ (64 - b % 64) := by
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    rw [hpow64, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have h2dvd : 2 ∣ 2 ^ (64 - b % 64) * H := by
    have hge1 : 1 ≤ 64 - b % 64 := by omega
    exact dvd_mul_of_dvd_left (by simpa only [pow_one] using Nat.pow_dvd_pow 2 hge1) H
  obtain ⟨K, hK⟩ := h2dvd
  have htest_eq : ((ws q).toNat + 2 ^ 64 * H).testBit (b % 64) = (ws q).toNat.testBit (b % 64) := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv_rem, hK, Nat.add_mul_mod_self_left]
  rw [htest_eq]
  rfl

theorem bitVecToWords_wordsToBitVec {words : ℕ} (ws : Fin words → BitVec 64) :
    bitVecToWords (wordsToBitVec ws) = ws := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [bitVecToWords, wordsToBitVec, BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
    BitVec.toNat_ofNat]
  have hlt : j + 64 * i.val < 64 * words := by
    have := i.isLt
    omega
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  simp only [hlt, decide_true, Bool.true_and]
  rw [testBit_sum_words ws (j + 64 * i.val) hlt]
  have hdiv : (j + 64 * i.val) / 64 = i.val := by omega
  have hmod : (j + 64 * i.val) % 64 = j := by omega
  have hi_eq : (⟨(j + 64 * i.val) / 64, by omega⟩ : Fin words) = i := Fin.ext hdiv
  rw [hi_eq, hmod]

theorem wordsToBitVec_bitVecToWords {words : ℕ} (p : BitVec (64 * words)) :
    wordsToBitVec (bitVecToWords p) = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [wordsToBitVec, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  rw [testBit_sum_words (bitVecToWords p) b hb]
  have hlt64 : b % 64 < 64 := Nat.mod_lt b (by norm_num)
  simp only [bitVecToWords, BitVec.getLsbD_ofNat, hlt64, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow]
  have hbeq : b % 64 + 64 * (b / 64) = b := by omega
  rw [hbeq]
  rfl

/-- Exact bijection between a `(64 * words)`-bit `BitVec` and `words` 64-bit words. -/
def bitVecWordsEquiv (words : ℕ) : BitVec (64 * words) ≃ (Fin words → BitVec 64) where
  toFun := bitVecToWords
  invFun := wordsToBitVec
  left_inv := wordsToBitVec_bitVecToWords
  right_inv := bitVecToWords_wordsToBitVec

/-! ## Section 5: Sharp Bit-Length Bounds & Deterministic Euclidean-Ball Non-Overflow -/

/-- Exact worst-case excess constant for General Golomb coding over `u / M + log₂ M`:
`c_G = 2 - 1 / ln 2 - log₂(ln 2) ≈ 1.086071332...`. -/
noncomputable def golombOverhead : ℝ :=
  2 - 1 / Real.log 2 - Real.logb 2 (Real.log 2)

theorem one_le_golombOverhead : 1 ≤ golombOverhead := by
  unfold golombOverhead
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos hlog2_pos
  have hdiv : Real.logb 2 (Real.log 2) ≤ 1 - 1 / Real.log 2 := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hmul : (1 - 1 / Real.log 2) * Real.log 2 = Real.log 2 - 1 := by
      field_simp [ne_of_gt hlog2_pos]
    linarith
  linarith

/-- Sharp bit-length bound for Golomb-Rice coding:
`(encodeGolombRice m u).length ≤ u / 2^m + m + 1`. -/
theorem golombRice_length_le (m u : ℕ) :
    ((encodeGolombRice m u).length : ℝ) ≤ (u : ℝ) / (2 : ℝ) ^ m + (m : ℝ) + 1 := by
  have hlen : (encodeGolombRice m u).length = u / 2 ^ m + 1 + m := by
    simp [encodeGolombRice, encodeUnary_length, encodeFixed_length]
  rw [hlen]
  push_cast
  have hdiv : ((u / 2 ^ m : ℕ) : ℝ) ≤ (u : ℝ) / (2 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [le_div_iff₀ hpos]
    have hnat : (u / 2 ^ m) * 2 ^ m ≤ u := Nat.div_mul_le_self u (2 ^ m)
    exact_mod_cast hnat
  linarith

/-- Sharp bit-length bound for General Golomb coding for EVERY modulus `M ≥ 1` and `u : ℕ`:
`(encodeGolomb M u).length ≤ u / M + log₂ M + golombOverhead`, where
`golombOverhead = 2 - 1 / ln 2 - log₂(ln 2) ≈ 1.0861`. -/
theorem golomb_length_le {M : ℕ} (hM : 0 < M) (u : ℕ) :
    ((encodeGolomb M u).length : ℝ) ≤ (u : ℝ) / (M : ℝ) + Real.logb 2 (M : ℝ) + golombOverhead := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hM1 : M ≤ 1
  · have hMeq : M = 1 := by omega
    subst hMeq
    have hlen : (encodeGolomb 1 u).length = u + 1 := by
      simp [encodeGolomb, encodeUnary_length, encodeTruncBin]
    rw [hlen]
    push_cast
    simp only [div_one, Real.logb_one, add_zero]
    linarith [one_le_golombOverhead]
  · set k := Nat.clog 2 M
    set t := 2 ^ k - M
    have hM2 : 1 < M := by omega
    have hk_pos : 0 < k := Nat.clog_pos (by norm_num) hM2
    have hle_pow : M ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) M
    have hpred_lt : 2 ^ (k - 1) < M := Nat.pow_pred_clog_lt_self 2 hM2
    by_cases hrt : u % M < t
    · have hlen : (encodeGolomb M u).length = u / M + k := by
        unfold encodeGolomb encodeTruncBin
        simp only [hM1, ↓reduceIte]
        have hrt' : u % M < 2 ^ Nat.clog 2 M - M := hrt
        simp only [hrt', ↓reduceIte, List.length_append, encodeUnary_length, encodeFixed_length]
        omega
      rw [hlen]
      push_cast
      have hdiv : ((u / M : ℕ) : ℝ) ≤ (u : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_rpos]
        exact_mod_cast Nat.div_mul_le_self u M
      have hk_le : (k : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
        have hpred_r : (2 : ℝ) ^ (k - 1) < (M : ℝ) := by exact_mod_cast hpred_lt
        have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpred_r
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos]; simp
        linarith
      linarith [one_le_golombOverhead]
    · have hlen : (encodeGolomb M u).length = u / M + 1 + k := by
        unfold encodeGolomb encodeTruncBin
        simp only [hM1, ↓reduceIte]
        have hrt' : ¬ (u % M < 2 ^ Nat.clog 2 M - M) := hrt
        simp only [hrt', ↓reduceIte, List.length_append, encodeUnary_length, encodeFixed_length]
        rfl
      rw [hlen]
      push_cast
      have hrt_ge : t ≤ u % M := Nat.le_of_not_lt hrt
      have hdiv_tight : ((u / M : ℕ) : ℝ) ≤ ((u : ℝ) - (t : ℝ)) / (M : ℝ) := by
        rw [le_div_iff₀ hM_rpos]
        have hnat : (u / M) * M + t ≤ u := by
          have := Nat.div_add_mod u M
          linarith
        have hcast : ((u / M : ℕ) : ℝ) * (M : ℝ) + (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnat
        linarith
      have ht_cast : (t : ℝ) = (2 : ℝ) ^ k - (M : ℝ) := by
        dsimp only [t]
        rw [Nat.cast_sub hle_pow]
        push_cast
        rfl
      -- Let `θ = M / 2^k > 0`; apply `log (ln 2 / θ) ≤ ln 2 / θ - 1`
      set θ : ℝ := (M : ℝ) / (2 : ℝ) ^ k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hθ_pos : 0 < θ := div_pos hM_rpos h2k_pos
      have hlog_ineq := Real.log_le_sub_one_of_pos (div_pos hlog2_pos hθ_pos)
      have hlogb_ineq : Real.logb 2 (Real.log 2) - Real.logb 2 θ ≤ 1 / θ - 1 / Real.log 2 := by
        rw [Real.log_div (ne_of_gt hlog2_pos) (ne_of_gt hθ_pos)] at hlog_ineq
        unfold Real.logb
        rw [← sub_div, div_le_iff₀ hlog2_pos]
        have hrhs : (1 / θ - 1 / Real.log 2) * Real.log 2 = Real.log 2 / θ - 1 := by
          field_simp [ne_of_gt hlog2_pos, ne_of_gt hθ_pos]
        linarith
      have hlogb_θ : Real.logb 2 θ = Real.logb 2 (M : ℝ) - (k : ℝ) := by
        dsimp only [θ]
        rw [Real.logb_div (ne_of_gt hM_rpos) (ne_of_gt h2k_pos),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have hinv_θ : (t : ℝ) / (M : ℝ) = 1 / θ - 1 := by
        rw [ht_cast]
        dsimp only [θ]
        field_simp [ne_of_gt hM_rpos, ne_of_gt h2k_pos]
      have hsplit_div : ((u : ℝ) - (t : ℝ)) / (M : ℝ) = (u : ℝ) / (M : ℝ) - (t : ℝ) / (M : ℝ) :=
        sub_div _ _ _
      unfold golombOverhead
      linarith

/-- Master Euclidean-ball bit-length bound for General Golomb with arbitrary moduli `G : Fin d → ℕ`:
for every `w` with `gsNorm r mu w ≤ R` and row errors `≤ eps_mu`,
`length ≤ 2 * R * √(∑_k 1 / (r_k * G_k)^2) + ∑_k ((1 + 2 * eps_mu) / G_k + log₂(G_k) + golombOverhead)`. -/
theorem encodeVecGolomb_length_le_ball {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (G : Fin d → ℕ) (w : Fin d → ℤ)
    (hr : ∀ k, 0 < r k) (hG : ∀ k, 0 < G k) {R eps_mu : ℝ}
    (hR : gsNorm r mu w ≤ R)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    ((encodeVecGolomb G (babaiEncodeQ M P w)).length : ℝ) ≤
      2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2) +
      ∑ k : Fin d, ((1 + 2 * eps_mu) / (G k : ℝ) + Real.logb 2 (G k : ℝ) + golombOverhead) := by
  rw [encodeVecGolomb_length, Nat.cast_sum]
  have hstep1 : (∑ k : Fin d, ((encodeGolomb (G k) (zigzag (babaiEncodeQ M P w k))).length : ℝ)) ≤
      ∑ k : Fin d, (2 * |gsCoord r mu w k| / (r k * (G k : ℝ)) +
        ((1 + 2 * eps_mu) / (G k : ℝ) + Real.logb 2 (G k : ℝ) + golombOverhead)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hGk_pos : (0 : ℝ) < (G k : ℝ) := by exact_mod_cast hG k
    have hg := golomb_length_le (hG k) (zigzag (babaiEncodeQ M P w k))
    have hz := zigzag_cast_le_two_mul_abs (babaiEncodeQ M P w k)
    have hq := abs_babaiEncodeQ_le M hP r mu w k (hr k) (h_err k)
    have hu : (zigzag (babaiEncodeQ M P w k) : ℝ) / (G k : ℝ) ≤
        2 * |gsCoord r mu w k| / (r k * (G k : ℝ)) + (1 + 2 * eps_mu) / (G k : ℝ) := by
      have hnum : (zigzag (babaiEncodeQ M P w k) : ℝ) ≤
          2 * (|gsCoord r mu w k| / r k) + (1 + 2 * eps_mu) := by linarith
      calc (zigzag (babaiEncodeQ M P w k) : ℝ) / (G k : ℝ)
          ≤ (2 * (|gsCoord r mu w k| / r k) + (1 + 2 * eps_mu)) / (G k : ℝ) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hGk_pos)
        _ = 2 * |gsCoord r mu w k| / (r k * (G k : ℝ)) + (1 + 2 * eps_mu) / (G k : ℝ) := by
              rw [add_div]; congr 1; field_simp [ne_of_gt (hr k), ne_of_gt hGk_pos]
    linarith
  rw [Finset.sum_add_distrib] at hstep1
  have hcs : (∑ k : Fin d, 2 * |gsCoord r mu w k| / (r k * (G k : ℝ))) ≤
      2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2) := by
    have hrew : (∑ k : Fin d, 2 * |gsCoord r mu w k| / (r k * (G k : ℝ))) =
        2 * ∑ k : Fin d, |gsCoord r mu w k| * (1 / (r k * (G k : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrew]
    have hinner := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => |gsCoord r mu w k|) (fun k => 1 / (r k * (G k : ℝ)))
    have hsq_eq : (∑ k : Fin d, |gsCoord r mu w k| ^ 2) = ∑ k : Fin d, (gsCoord r mu w k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => sq_abs _
    rw [hsq_eq] at hinner
    have hnorm : Real.sqrt (∑ k : Fin d, (gsCoord r mu w k) ^ 2) ≤ R := hR
    calc 2 * ∑ k : Fin d, |gsCoord r mu w k| * (1 / (r k * (G k : ℝ)))
        ≤ 2 * (Real.sqrt (∑ k : Fin d, (gsCoord r mu w k) ^ 2) *
            Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ 2 * (R * Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)) (by norm_num)
      _ = 2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2) := by ring
  linarith

/-- Master Euclidean-ball bit-length bound for Golomb-Rice with arbitrary shifts `m : Fin d → ℕ`:
for every `w` with `gsNorm r mu w ≤ R` and row errors `≤ eps_mu`,
`length ≤ 2 * R * √(∑_k 1 / (r_k * 2^(m_k))^2) + ∑_k ((1 + 2 * eps_mu) / 2^(m_k) + m_k + 1)`. -/
theorem encodeVecGolombRice_length_le_ball {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (m : Fin d → ℕ) (w : Fin d → ℤ)
    (hr : ∀ k, 0 < r k) {R eps_mu : ℝ}
    (hR : gsNorm r mu w ≤ R)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    ((encodeVecGolomb (fun k => 2 ^ m k) (babaiEncodeQ M P w)).length : ℝ) ≤
      2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2) +
      ∑ k : Fin d, ((1 + 2 * eps_mu) / (2 : ℝ) ^ m k + (m k : ℝ) + 1) := by
  rw [encodeVecGolomb_length, Nat.cast_sum]
  have hstep1 : (∑ k : Fin d,
        ((encodeGolomb (2 ^ m k) (zigzag (babaiEncodeQ M P w k))).length : ℝ)) ≤
      ∑ k : Fin d, (2 * |gsCoord r mu w k| / (r k * (2 : ℝ) ^ m k) +
        ((1 + 2 * eps_mu) / (2 : ℝ) ^ m k + (m k : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [encodeGolomb_pow_two]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m k := by positivity
    have hg := golombRice_length_le (m k) (zigzag (babaiEncodeQ M P w k))
    have hz := zigzag_cast_le_two_mul_abs (babaiEncodeQ M P w k)
    have hq := abs_babaiEncodeQ_le M hP r mu w k (hr k) (h_err k)
    have hu : (zigzag (babaiEncodeQ M P w k) : ℝ) / (2 : ℝ) ^ m k ≤
        2 * |gsCoord r mu w k| / (r k * (2 : ℝ) ^ m k) + (1 + 2 * eps_mu) / (2 : ℝ) ^ m k := by
      have hnum : (zigzag (babaiEncodeQ M P w k) : ℝ) ≤
          2 * (|gsCoord r mu w k| / r k) + (1 + 2 * eps_mu) := by linarith
      calc (zigzag (babaiEncodeQ M P w k) : ℝ) / (2 : ℝ) ^ m k
          ≤ (2 * (|gsCoord r mu w k| / r k) + (1 + 2 * eps_mu)) / (2 : ℝ) ^ m k :=
              div_le_div_of_nonneg_right hnum (le_of_lt h2m_pos)
        _ = 2 * |gsCoord r mu w k| / (r k * (2 : ℝ) ^ m k) + (1 + 2 * eps_mu) / (2 : ℝ) ^ m k := by
              rw [add_div]; congr 1; field_simp [ne_of_gt (hr k), ne_of_gt h2m_pos]
    linarith
  rw [Finset.sum_add_distrib] at hstep1
  have hcs : (∑ k : Fin d, 2 * |gsCoord r mu w k| / (r k * (2 : ℝ) ^ m k)) ≤
      2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2) := by
    have hrew : (∑ k : Fin d, 2 * |gsCoord r mu w k| / (r k * (2 : ℝ) ^ m k)) =
        2 * ∑ k : Fin d, |gsCoord r mu w k| * (1 / (r k * (2 : ℝ) ^ m k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrew]
    have hinner := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => |gsCoord r mu w k|) (fun k => 1 / (r k * (2 : ℝ) ^ m k))
    have hsq_eq : (∑ k : Fin d, |gsCoord r mu w k| ^ 2) = ∑ k : Fin d, (gsCoord r mu w k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => sq_abs _
    rw [hsq_eq] at hinner
    have hnorm : Real.sqrt (∑ k : Fin d, (gsCoord r mu w k) ^ 2) ≤ R := hR
    calc 2 * ∑ k : Fin d, |gsCoord r mu w k| * (1 / (r k * (2 : ℝ) ^ m k))
        ≤ 2 * (Real.sqrt (∑ k : Fin d, (gsCoord r mu w k) ^ 2) *
            Real.sqrt (∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ 2 * (R * Real.sqrt (∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)) (by norm_num)
      _ = 2 * R * Real.sqrt (∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2) := by ring
  linarith

/-- Key logarithmic identity separating entropy term `log₂(s^d / ∏ r_k)` and large-`r_k` excess
`∑_k max(0, log₂(r_k / (κ s)))`:
`∑_k max(0, log₂(κ s / r_k)) = log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (κ s))) + d * log₂ κ`. -/
theorem sum_max_logb_eq {d : ℕ} (r : Fin d → ℝ) {s κ : ℝ}
    (hr : ∀ k, 0 < r k) (hs : 0 < s) (hκ : 0 < κ) :
    ∑ k : Fin d, max 0 (Real.logb 2 (κ * s / r k)) =
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      ∑ k : Fin d, max 0 (Real.logb 2 (r k / (κ * s))) +
      (d : ℝ) * Real.logb 2 κ := by
  have hprod_pos : 0 < ∏ k : Fin d, r k := Finset.prod_pos fun k _ => hr k
  have hsd_pos : 0 < s ^ d := pow_pos hs d
  have hlog_prod : Real.logb 2 (s ^ d / ∏ k : Fin d, r k) =
      ∑ k : Fin d, Real.logb 2 (s / r k) := by
    rw [Real.logb_div (ne_of_gt hsd_pos) (ne_of_gt hprod_pos), Real.logb_pow]
    have hprod_log : Real.logb 2 (∏ k : Fin d, r k) = ∑ k : Fin d, Real.logb 2 (r k) := by
      unfold Real.logb
      rw [Real.log_prod (fun k _ => ne_of_gt (hr k)), Finset.sum_div]
    rw [hprod_log]
    have hterm : ∑ k : Fin d, Real.logb 2 (s / r k) =
        (∑ _ : Fin d, Real.logb 2 s) - ∑ k : Fin d, Real.logb 2 (r k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.logb_div (ne_of_gt hs) (ne_of_gt (hr k))]
    rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlog_prod, ← Finset.sum_add_distrib]
  have hd_term : (d : ℝ) * Real.logb 2 κ = ∑ _ : Fin d, Real.logb 2 κ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hd_term, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinv : Real.logb 2 (r k / (κ * s)) = -Real.logb 2 (κ * s / r k) := by
    rw [← inv_div, Real.logb_inv]
  have hmul : Real.logb 2 (κ * s / r k) = Real.logb 2 (s / r k) + Real.logb 2 κ := by
    have heq : κ * s / r k = (s / r k) * κ := by ring
    rw [heq, Real.logb_mul (ne_of_gt (div_pos hs (hr k))) (ne_of_gt hκ)]
  rw [hinv, hmul]
  rcases le_total 0 (Real.logb 2 (s / r k) + Real.logb 2 κ) with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hge, max_eq_right (by linarith)]; ring

end Compressor.Babai
