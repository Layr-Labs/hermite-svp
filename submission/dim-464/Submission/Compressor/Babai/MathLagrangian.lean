module

public import Compressor.Babai.MathCore
public import Compressor.Babai.MathCoding

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Project 3: Babai Compression — 2-Mode Pure-Shift Rice & Quadratic Lagrangian (`MathLagrangian`)

Formalizes the winning unconditional codec from `compressor-work/babai/babai-design.md`:
1. **Exact Zigzag Coordinate Lower Bounds (`tMinCent`, `tMinFloor`):**
   - Centered (`off k = 2^(P-1)`): `|α_k| / r_k ≥ max 0 (⌊(u_k + 1)/2⌋ - 1/2 - eps_mu)`
   - Floor (`off k = 0`): `|α_k| / r_k ≥ max 0 (⌊u_k / 2⌋ - eps_mu)` (eliminates the `-1/2` bias
     for every even modulus `2^m`, `m ≥ 1`!).
2. **Exact Bit-Level 2-Mode Pure-Shift Rice Codec (`Unary` `0^Q 1` + `Shifted-3` + LSB-first `m`-bit
   remainder):** matches `babai_params.py` bit-for-bit, with ZERO `DIVU`/`REMU`. Proves BOTH
   round-trip `decode (encode ++ rest) = some (q, rest)` AND strict canonical converse
   `decode bs = some (q, rest) → bs = encode q ++ rest`, plus canonical zero-padded `BitVec B`
   partial bijection and hash-table bit-equality `p₁ = p₂ ↔ w₁ = w₂`.
3. **All 5 Closed-Form 1-Line Lean Quadratic Lagrangian Bounds:**
   `phiM0Centered`, `phiUnaryFloor`, `phiS3Floor`, `phiUnaryCentered`, `phiS3Centered`, and the
   master non-overflow theorem `totalBits ≤ lam * R^2 + ∑_k coordPhi ...`.
4. **Sharp Global Unconditional `heuristic-remover` Constant (`γ = 13/18`, `κ = c/2`):**
   Proves `B ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / ((c/2) * s))) + (log₂ c + C_0) * d`
   with exact closed-form `C_0(eps) = 67/18 + (1/2) log₂(9/26) - log₂(1 - eps/2)`
   (`≈ 2.9683` at `eps ≤ 1/64`, `≈ 3.0027` at `eps ≤ 1/16`), plus clean rational corollaries
   `C_0 ≤ 107/36 ≈ 2.9722` (`eps ≤ 1/64`) and `C_0 ≤ 379/126 < 3.01` (`eps ≤ 1/16`).
-/

@[expose] public section

namespace Compressor.Babai

open Finset

/-! ## Section 1: Exact Zigzag Coordinate Lower Bounds (`tMinCent`, `tMinFloor`) -/

/-- Exact lower bound on `|α_k| / r_k` from `u = zigzag(q_k)` under Centered rounding
(`off k = 2^(P-1)`): `max 0 (⌊(u + 1)/2⌋ - 1/2 - eps)`. -/
noncomputable def tMinCent (u : ℕ) (eps : ℝ) : ℝ :=
  max 0 ((((u + 1) / 2 : ℕ) : ℝ) - 1 / 2 - eps)

/-- Exact lower bound on `|α_k| / r_k` from `u = zigzag(q_k)` under Floor rounding
(`off k = 0`): `max 0 (⌊u / 2⌋ - eps)`. -/
noncomputable def tMinFloor (u : ℕ) (eps : ℝ) : ℝ :=
  max 0 (((u / 2 : ℕ) : ℝ) - eps)

theorem tMinCent_nonneg (u : ℕ) (eps : ℝ) : 0 ≤ tMinCent u eps := le_max_left _ _

theorem tMinFloor_nonneg (u : ℕ) (eps : ℝ) : 0 ≤ tMinFloor u eps := le_max_left _ _

theorem zigzag_add_one_div_two (q : ℤ) : (zigzag q + 1) / 2 = q.natAbs := by
  unfold zigzag
  split_ifs <;> omega

theorem tMinCent_le_abs_div {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (off : Fin d → ℤ) (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hoff : off k = (2 : ℤ) ^ (P - 1)) (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    tMinCent (zigzag (babaiEncodeQOff M P off w k)) eps_mu ≤ |gsCoord r mu w k| / r k := by
  have hq_eq : babaiEncodeQOff M P off w k = babaiEncodeQ M P w k := by
    simp only [babaiEncodeQOff, babaiEncodeQ, babaiRoundSumOff, babaiRoundSum, hoff]
  rw [hq_eq]
  have habs := abs_babaiEncodeQ_le M hP r mu w k hr h_err
  unfold tMinCent
  refine max_le (div_nonneg (abs_nonneg _) (le_of_lt hr)) ?_
  rw [zigzag_add_one_div_two]
  have hnat : ((babaiEncodeQ M P w k).natAbs : ℝ) = |((babaiEncodeQ M P w k : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  linarith

theorem tMinFloor_le_abs_div {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ)
    (off : Fin d → ℤ) (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hoff : off k = 0) (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    tMinFloor (zigzag (babaiEncodeQOff M P off w k)) eps_mu ≤ |gsCoord r mu w k| / r k := by
  obtain ⟨hlo, hhi⟩ := babaiEncodeQOff_floor_bounds M P off r mu w k hoff hr h_err
  set q : ℤ := babaiEncodeQOff M P off w k
  unfold tMinFloor
  refine max_le (div_nonneg (abs_nonneg _) (le_of_lt hr)) ?_
  have habs_pos : gsCoord r mu w k / r k ≤ |gsCoord r mu w k| / r k :=
    div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hr)
  have habs_neg : -(gsCoord r mu w k / r k) ≤ |gsCoord r mu w k| / r k := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_abs _) (le_of_lt hr)
  by_cases hq0 : 0 ≤ q
  · have hdiv : zigzag q / 2 = q.toNat := by unfold zigzag; simp only [hq0, ↓reduceIte]; omega
    rw [hdiv]
    have hcast : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hq0
    linarith
  · have hdiv : zigzag q / 2 = (-q).toNat - 1 := by
      unfold zigzag; simp only [hq0, ↓reduceIte]; omega
    rw [hdiv]
    have hge1 : 1 ≤ (-q).toNat := by omega
    have hcast : (((-q).toNat - 1 : ℕ) : ℝ) = -(q : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have h1 : (((-q).toNat : ℕ) : ℝ) = (-q : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -q)
      push_cast at h1
      linarith
    linarith

/-! ## Section 2: Exact Bit-Level 2-Mode Pure-Shift Rice Codec (`Unary` + `Shifted-3`) -/

/-- Zero-terminated-by-one unary code `0^q 1` (matches `BitWriter.write_zeros_then_one`). -/
def encodeUnary0 (q : ℕ) : List Bool :=
  List.replicate q false ++ [true]

/-- Prefix-free decoder for `encodeUnary0`. -/
def decodeUnary0 : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: bs => some (0, bs)
  | false :: bs =>
    match decodeUnary0 bs with
    | none => none
    | some (q, rest) => some (q + 1, rest)

theorem encodeUnary0_length (q : ℕ) : (encodeUnary0 q).length = q + 1 := by
  simp [encodeUnary0]

theorem decodeUnary0_encodeUnary0 (q : ℕ) (rest : List Bool) :
    decodeUnary0 (encodeUnary0 q ++ rest) = some (q, rest) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [encodeUnary0, List.replicate_succ, List.cons_append] at ih ⊢
    simp only [decodeUnary0, ih]

theorem encodeUnary0_of_decodeUnary0 :
    ∀ (bs : List Bool) (q : ℕ) (rest : List Bool),
      decodeUnary0 bs = some (q, rest) → bs = encodeUnary0 q ++ rest
  | [], _, _, h => by simp [decodeUnary0] at h
  | true :: bs, q, rest, h => by
    simp only [decodeUnary0, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | false :: bs, q, rest, h => by
    simp only [decodeUnary0] at h
    cases hd : decodeUnary0 bs with
    | none => simp [hd] at h
    | some qr =>
      rcases qr with ⟨q', rest'⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := encodeUnary0_of_decodeUnary0 bs q' rest' hd
      simp only [encodeUnary0, List.replicate_succ, List.cons_append]
      exact congrArg (false :: ·) ih

/-- LSB-first `k`-bit unsigned binary encoder (matches `BitWriter.write_bits`). -/
def encodeFixedLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, v => decide (v % 2 = 1) :: encodeFixedLE k (v / 2)

/-- LSB-first `k`-bit unsigned binary decoder (matches `BitReader.read_bits`). -/
def decodeFixedLE : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    match decodeFixedLE k bs with
    | none => none
    | some (v, rest) => some ((if b then 1 else 0) + 2 * v, rest)

theorem encodeFixedLE_length (k v : ℕ) : (encodeFixedLE k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [encodeFixedLE, ih]

theorem decodeFixedLE_encodeFixedLE (k v : ℕ) (hv : v < 2 ^ k) (rest : List Bool) :
    decodeFixedLE k (encodeFixedLE k v ++ rest) = some (v, rest) := by
  induction k generalizing v with
  | zero =>
    have hv0 : v = 0 := by omega
    subst hv0
    rfl
  | succ k ih =>
    have hdiv_lt : v / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    simp only [encodeFixedLE, List.cons_append, decodeFixedLE, ih (v / 2) hdiv_lt]
    congr 1
    refine Prod.ext ?_ rfl
    by_cases hodd : v % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

theorem encodeFixedLE_of_decodeFixedLE :
    ∀ (k : ℕ) (bs : List Bool) (v : ℕ) (rest : List Bool),
      decodeFixedLE k bs = some (v, rest) → v < 2 ^ k ∧ bs = encodeFixedLE k v ++ rest
  | 0, bs, v, rest, h => by
    simp only [decodeFixedLE, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by norm_num, rfl⟩
  | _ + 1, [], _, _, h => by simp [decodeFixedLE] at h
  | k + 1, b :: bs, v, rest, h => by
    simp only [decodeFixedLE] at h
    cases hd : decodeFixedLE k bs with
    | none => simp [hd] at h
    | some vr =>
      rcases vr with ⟨v', rest'⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hv', hbs⟩ := encodeFixedLE_of_decodeFixedLE k bs v' rest' hd
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        refine ⟨by omega, ?_⟩
        simp only [encodeFixedLE, List.cons_append]
        have hmod : (2 * v') % 2 = 0 := by omega
        have hdiv : (2 * v') / 2 = v' := by omega
        simp [hmod, hdiv, hbs]
      · simp only [↓reduceIte]
        refine ⟨by omega, ?_⟩
        simp only [encodeFixedLE, List.cons_append]
        have hmod : (1 + 2 * v') % 2 = 1 := by omega
        have hdiv : (1 + 2 * v') / 2 = v' := by omega
        simp [hmod, hdiv, hbs]

/-- Shifted-3 prefix-free quotient code (matches `babai_params.py` lines 580–605 bit-for-bit):
- `q ∈ {0, 1, 2}`: 2-bit LSB-first tag (`00, 10, 01`), length `2`.
- `q ≥ 3`: `(q - 1)` ones followed by `false` (`'11'` + `(q - 3)` ones + `'0'`), length `q`. -/
def encodeShifted3 (q : ℕ) : List Bool :=
  if q < 3 then encodeFixedLE 2 q
  else encodeUnary (q - 1)

/-- Prefix-free decoder for `encodeShifted3`. -/
def decodeShifted3 : List Bool → Option (ℕ × List Bool)
  | false :: false :: rest => some (0, rest)
  | true :: false :: rest => some (1, rest)
  | false :: true :: rest => some (2, rest)
  | true :: true :: rest =>
    match decodeUnary rest with
    | none => none
    | some (k, rest') => some (k + 3, rest')
  | _ => none

theorem encodeShifted3_length (q : ℕ) :
    (encodeShifted3 q).length = if q < 3 then 2 else q := by
  unfold encodeShifted3
  split_ifs with h
  · exact encodeFixedLE_length 2 q
  · rw [encodeUnary_length]; omega

theorem decodeShifted3_encodeShifted3 (q : ℕ) (rest : List Bool) :
    decodeShifted3 (encodeShifted3 q ++ rest) = some (q, rest) := by
  unfold encodeShifted3
  split_ifs with h
  · match q with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub]
    simp only [encodeUnary, List.replicate_succ, List.cons_append, decodeShifted3]
    rw [show List.replicate k true ++ [false] ++ rest = encodeUnary k ++ rest from rfl,
      decodeUnary_encodeUnary]

theorem encodeShifted3_of_decodeShifted3 (bs : List Bool) (q : ℕ) (rest : List Bool)
    (h : decodeShifted3 bs = some (q, rest)) :
    bs = encodeShifted3 q ++ rest := by
  match bs with
  | false :: false :: rest0 =>
    simp only [decodeShifted3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: false :: rest0 =>
    simp only [decodeShifted3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | false :: true :: rest0 =>
    simp only [decodeShifted3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: true :: rest0 =>
    simp only [decodeShifted3] at h
    cases hd : decodeUnary rest0 with
    | none => simp [hd] at h
    | some kr =>
      rcases kr with ⟨k, rest'⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hrest0 := encodeUnary_of_decodeUnary rest0 k rest' hd
      unfold encodeShifted3
      have hge3 : ¬ (k + 3 < 3) := by omega
      simp only [hge3, ↓reduceIte]
      have hsub : k + 3 - 1 = k + 2 := by omega
      rw [hsub, hrest0]
      simp [encodeUnary, List.replicate_succ]
  | [] => simp [decodeShifted3] at h
  | [_] => simp [decodeShifted3] at h

/-- Quotient coding mode for 2-Mode Pure-Shift Rice. -/
inductive RiceMode where
  | unary
  | shifted3
  deriving DecidableEq, Repr

/-- Per-coordinate configuration for 2-Mode Pure-Shift Rice with Adaptive Half-Shift. -/
structure RiceCoordParam where
  shift : ℕ
  mode : RiceMode
  centered : Bool
  deriving DecidableEq, Repr

/-- Integer rounding offset `off_k ∈ {0, 2^(P-1)}` induced by `RiceCoordParam`. -/
def RiceCoordParam.offset (P : ℕ) (cp : RiceCoordParam) : ℤ :=
  if cp.centered then (2 : ℤ) ^ (P - 1) else 0

/-- Single-coordinate 2-Mode Pure-Shift Rice bit-stream encoder. -/
def encodeCoord2M (cp : RiceCoordParam) (u : ℕ) : List Bool :=
  let Q := u / 2 ^ cp.shift
  let rem := u % 2 ^ cp.shift
  (match cp.mode with
    | .unary => encodeUnary0 Q
    | .shifted3 => encodeShifted3 Q) ++ encodeFixedLE cp.shift rem

/-- Single-coordinate 2-Mode Pure-Shift Rice bit-stream decoder. -/
def decodeCoord2M (cp : RiceCoordParam) (bs : List Bool) : Option (ℕ × List Bool) :=
  let decQ := match cp.mode with
    | .unary => decodeUnary0 bs
    | .shifted3 => decodeShifted3 bs
  match decQ with
  | none => none
  | some (Q, bs1) =>
    match decodeFixedLE cp.shift bs1 with
    | none => none
    | some (rem, rest) => some (Q * 2 ^ cp.shift + rem, rest)

theorem encodeCoord2M_length (cp : RiceCoordParam) (u : ℕ) :
    (encodeCoord2M cp u).length =
      (match cp.mode with
        | .unary => u / 2 ^ cp.shift + 1
        | .shifted3 => if u / 2 ^ cp.shift < 3 then 2 else u / 2 ^ cp.shift) + cp.shift := by
  unfold encodeCoord2M
  cases cp.mode
  · simp [encodeUnary0_length, encodeFixedLE_length]
  · simp [encodeShifted3_length, encodeFixedLE_length]

theorem decodeCoord2M_encodeCoord2M (cp : RiceCoordParam) (u : ℕ) (rest : List Bool) :
    decodeCoord2M cp (encodeCoord2M cp u ++ rest) = some (u, rest) := by
  unfold encodeCoord2M decodeCoord2M
  dsimp only
  have hpow : 0 < 2 ^ cp.shift := Nat.two_pow_pos cp.shift
  cases cp.mode
  · rw [List.append_assoc, decodeUnary0_encodeUnary0]
    dsimp only
    rw [decodeFixedLE_encodeFixedLE cp.shift (u % 2 ^ cp.shift) (Nat.mod_lt u hpow)]
    dsimp only
    congr 1
    exact Prod.ext (by rw [mul_comm, Nat.div_add_mod]) rfl
  · rw [List.append_assoc, decodeShifted3_encodeShifted3]
    dsimp only
    rw [decodeFixedLE_encodeFixedLE cp.shift (u % 2 ^ cp.shift) (Nat.mod_lt u hpow)]
    dsimp only
    congr 1
    exact Prod.ext (by rw [mul_comm, Nat.div_add_mod]) rfl

theorem encodeCoord2M_of_decodeCoord2M (cp : RiceCoordParam)
    (bs : List Bool) (u : ℕ) (rest : List Bool)
    (h : decodeCoord2M cp bs = some (u, rest)) :
    bs = encodeCoord2M cp u ++ rest := by
  unfold decodeCoord2M at h
  dsimp only at h
  have hpow : 0 < 2 ^ cp.shift := Nat.two_pow_pos cp.shift
  cases hmode : cp.mode with
  | unary =>
    rw [hmode] at h
    cases hq : decodeUnary0 bs with
    | none => simp [hq] at h
    | some qr =>
      rcases qr with ⟨Q, bs1⟩
      rw [hq] at h; dsimp only at h
      cases hr : decodeFixedLE cp.shift bs1 with
      | none => simp [hr] at h
      | some rr =>
        rcases rr with ⟨rem, rest'⟩
        rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hbs := encodeUnary0_of_decodeUnary0 bs Q bs1 hq
        obtain ⟨hrem, hbs1⟩ := encodeFixedLE_of_decodeFixedLE cp.shift bs1 rem rest' hr
        have hdiv : (Q * 2 ^ cp.shift + rem) / 2 ^ cp.shift = Q := by
          rw [mul_comm Q _, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem, add_zero]
        have hmod : (Q * 2 ^ cp.shift + rem) % 2 ^ cp.shift = rem := by
          rw [mul_comm Q _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        unfold encodeCoord2M; dsimp only
        rw [hmode, hdiv, hmod, hbs, hbs1, List.append_assoc]
  | shifted3 =>
    rw [hmode] at h
    cases hq : decodeShifted3 bs with
    | none => simp [hq] at h
    | some qr =>
      rcases qr with ⟨Q, bs1⟩
      rw [hq] at h; dsimp only at h
      cases hr : decodeFixedLE cp.shift bs1 with
      | none => simp [hr] at h
      | some rr =>
        rcases rr with ⟨rem, rest'⟩
        rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hbs := encodeShifted3_of_decodeShifted3 bs Q bs1 hq
        obtain ⟨hrem, hbs1⟩ := encodeFixedLE_of_decodeFixedLE cp.shift bs1 rem rest' hr
        have hdiv : (Q * 2 ^ cp.shift + rem) / 2 ^ cp.shift = Q := by
          rw [mul_comm Q _, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem, add_zero]
        have hmod : (Q * 2 ^ cp.shift + rem) % 2 ^ cp.shift = rem := by
          rw [mul_comm Q _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        unfold encodeCoord2M; dsimp only
        rw [hmode, hdiv, hmod, hbs, hbs1, List.append_assoc]

/-- Encode vector `q : Fin d → ℤ` via 2-Mode Pure-Shift Rice. -/
def encodeVec2M : ∀ {d : ℕ}, (Fin d → RiceCoordParam) → (Fin d → ℤ) → List Bool
  | 0, _, _ => []
  | _ + 1, ps, q =>
    encodeCoord2M (ps 0) (zigzag (q 0)) ++
      encodeVec2M (fun i => ps i.succ) (fun i => q i.succ)

/-- Decode `d` coordinates from a 2-Mode Pure-Shift Rice bit-stream. -/
def decodeVec2M : ∀ {d : ℕ}, (Fin d → RiceCoordParam) → List Bool → Option ((Fin d → ℤ) × List Bool)
  | 0, _, bs => some (Fin.elim0, bs)
  | _ + 1, ps, bs =>
    match decodeCoord2M (ps 0) bs with
    | none => none
    | some (u, bs1) =>
      match decodeVec2M (fun i => ps i.succ) bs1 with
      | none => none
      | some (qtail, rest) => some (Fin.cons (unzigzag u) qtail, rest)

theorem encodeVec2M_length : ∀ {d : ℕ} (ps : Fin d → RiceCoordParam) (q : Fin d → ℤ),
    (encodeVec2M ps q).length = ∑ k : Fin d, (encodeCoord2M (ps k) (zigzag (q k))).length
  | 0, _, _ => by simp [encodeVec2M]
  | _ + 1, ps, q => by
    simp only [encodeVec2M, List.length_append, Fin.sum_univ_succ]
    rw [encodeVec2M_length]

theorem decodeVec2M_encodeVec2M :
    ∀ {d : ℕ} (ps : Fin d → RiceCoordParam) (q : Fin d → ℤ) (rest : List Bool),
      decodeVec2M ps (encodeVec2M ps q ++ rest) = some (q, rest)
  | 0, _, q, rest => by
    simp only [encodeVec2M, List.nil_append, decodeVec2M, Option.some.injEq, Prod.mk.injEq, and_true]
    funext k; exact Fin.elim0 k
  | _ + 1, ps, q, rest => by
    simp only [encodeVec2M, List.append_assoc, decodeVec2M]
    rw [decodeCoord2M_encodeCoord2M]
    dsimp only
    rw [decodeVec2M_encodeVec2M]
    simp only [unzigzag_zigzag, Option.some.injEq, Prod.mk.injEq, and_true]
    funext k
    refine Fin.cases ?_ ?_ k <;> simp

theorem encodeVec2M_of_decodeVec2M :
    ∀ {d : ℕ} (ps : Fin d → RiceCoordParam) (bs : List Bool) (q : Fin d → ℤ) (rest : List Bool),
      decodeVec2M ps bs = some (q, rest) → bs = encodeVec2M ps q ++ rest
  | 0, _, bs, q, rest, h => by
    simp only [decodeVec2M, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; rfl
  | _ + 1, ps, bs, q, rest, h => by
    simp only [decodeVec2M] at h
    cases h0 : decodeCoord2M (ps 0) bs with
    | none => simp [h0] at h
    | some ur =>
      rcases ur with ⟨u, bs1⟩
      rw [h0] at h; dsimp only at h
      cases ht : decodeVec2M (fun i => ps i.succ) bs1 with
      | none => simp [ht] at h
      | some qr =>
        rcases qr with ⟨qtail, rest'⟩
        rw [ht] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hbs := encodeCoord2M_of_decodeCoord2M (ps 0) bs u bs1 h0
        have hbs1 := encodeVec2M_of_decodeVec2M (fun i => ps i.succ) bs1 qtail rest' ht
        simp only [encodeVec2M, Fin.cons_zero, Fin.cons_succ, zigzag_unzigzag]
        rw [hbs, hbs1, List.append_assoc]

/-! ### Canonical Zero-Padded Fixed-Width `BitVec B` Packing for 2-Mode Rice -/

/-- Full 2-Mode Pure-Shift Rice + Adaptive Half-Shift Babai fixed-width encoder. -/
def encodePacked2M {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (ps : Fin d → RiceCoordParam)
    (w : Fin d → ℤ) : Option (BitVec B) :=
  let off : Fin d → ℤ := fun k => (ps k).offset P
  let bs := encodeVec2M ps (babaiEncodeQOff M P off w)
  if bs.length ≤ B then some (packBits B bs) else none

/-- Fast 2-Mode Rice decoder (stops after `d` coordinates; matches RV64IM decode). -/
def decodePacked2MFast {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (ps : Fin d → RiceCoordParam)
    (p : BitVec B) : Option (Fin d → ℤ) :=
  let off : Fin d → ℤ := fun k => (ps k).offset P
  match decodeVec2M ps (unpackBits p) with
  | none => none
  | some (q, _) => some (babaiDecodeWOff M P off q)

/-- Canonical 2-Mode Rice decoder (also checks all trailing padding bits are zero). -/
def decodePacked2MCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ) (ps : Fin d → RiceCoordParam)
    (p : BitVec B) : Option (Fin d → ℤ) :=
  let off : Fin d → ℤ := fun k => (ps k).offset P
  match decodeVec2M ps (unpackBits p) with
  | none => none
  | some (q, rest) =>
    if rest.all (fun b => !b) then some (babaiDecodeWOff M P off q) else none

theorem encodePacked2M_isSome_iff {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) (w : Fin d → ℤ) :
    (encodePacked2M M P B ps w).isSome ↔
      (encodeVec2M ps (babaiEncodeQOff M P (fun k => (ps k).offset P) w)).length ≤ B := by
  unfold encodePacked2M; dsimp only
  split_ifs with h <;> simp [h]

theorem decodePacked2MFast_encodePacked2M {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) (w : Fin d → ℤ) (p : BitVec B)
    (h : encodePacked2M M P B ps w = some p) :
    decodePacked2MFast M P B ps p = some w := by
  unfold encodePacked2M at h; dsimp only at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    unfold decodePacked2MFast; dsimp only
    rw [unpackBits_packBits _ hlen, decodeVec2M_encodeVec2M]
    dsimp only
    rw [babaiDecodeWOff_babaiEncodeQOff]

theorem decodePacked2MCanonical_encodePacked2M {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) (w : Fin d → ℤ) (p : BitVec B)
    (h : encodePacked2M M P B ps w = some p) :
    decodePacked2MCanonical M P B ps p = some w := by
  unfold encodePacked2M at h; dsimp only at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    unfold decodePacked2MCanonical; dsimp only
    rw [unpackBits_packBits _ hlen, decodeVec2M_encodeVec2M]
    dsimp only
    rw [babaiDecodeWOff_babaiEncodeQOff]
    have hall : (List.replicate (B - (encodeVec2M ps
        (babaiEncodeQOff M P (fun k => (ps k).offset P) w)).length) false).all
        (fun b => !b) = true := by
      simp [List.all_replicate]
    simp [hall]

private theorem eq_replicate_false_of_all_not' :
    ∀ (l : List Bool), l.all (fun b => !b) = true → l = List.replicate l.length false
  | [], _ => rfl
  | b :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨rfl, hl⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) (eq_replicate_false_of_all_not' l hl)

/-- Exact bit-representation uniqueness for 2-Mode Pure-Shift Rice. -/
theorem encodePacked2M_of_decodePacked2MCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) (p : BitVec B) (w : Fin d → ℤ)
    (h : decodePacked2MCanonical M P B ps p = some w) :
    encodePacked2M M P B ps w = some p := by
  unfold decodePacked2MCanonical at h; dsimp only at h
  cases hd : decodeVec2M ps (unpackBits p) with
  | none => simp [hd] at h
  | some qr =>
    rcases qr with ⟨q, rest⟩
    rw [hd] at h; dsimp only at h
    split_ifs at h with hall
    · simp only [Option.some.injEq] at h
      subst h
      have hunpack := encodeVec2M_of_decodeVec2M ps (unpackBits p) q rest hd
      have hq_eq : babaiEncodeQOff M P (fun k => (ps k).offset P)
          (babaiDecodeWOff M P (fun k => (ps k).offset P) q) = q :=
        babaiEncodeQOff_babaiDecodeWOff M P _ q
      have hlen_total : (encodeVec2M ps q).length + rest.length = B := by
        have := congrArg List.length hunpack
        rw [unpackBits_length, List.length_append] at this
        omega
      have hlen : (encodeVec2M ps q).length ≤ B := by omega
      have hrest_eq : rest = List.replicate (B - (encodeVec2M ps q).length) false := by
        have := eq_replicate_false_of_all_not' rest hall
        have hrl : rest.length = B - (encodeVec2M ps q).length := by omega
        rwa [hrl] at this
      have hp_eq : packBits B (encodeVec2M ps q) = p := by
        apply unpackBits_injective
        rw [unpackBits_packBits _ hlen, hunpack, hrest_eq]
      unfold encodePacked2M; dsimp only
      rw [hq_eq]
      simp [hlen, hp_eq]

/-- Exact partial bijection between integer vectors `w` and canonical 2-Mode `BitVec B`. -/
theorem encodePacked2M_iff_decodePacked2MCanonical {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) (w : Fin d → ℤ) (p : BitVec B) :
    encodePacked2M M P B ps w = some p ↔ decodePacked2MCanonical M P B ps p = some w :=
  ⟨decodePacked2MCanonical_encodePacked2M M P B ps w p,
    encodePacked2M_of_decodePacked2MCanonical M P B ps p w⟩

/-- Canonical bit-equality for 2-Mode Pure-Shift Rice: `p₁ = p₂ ↔ w₁ = w₂`. -/
theorem encodePacked2M_canonical_eq {d : ℕ} (M : Fin d → Fin d → ℤ) (P B : ℕ)
    (ps : Fin d → RiceCoordParam) {w₁ w₂ : Fin d → ℤ} {p₁ p₂ : BitVec B}
    (h1 : encodePacked2M M P B ps w₁ = some p₁) (h2 : encodePacked2M M P B ps w₂ = some p₂) :
    p₁ = p₂ ↔ w₁ = w₂ := by
  constructor
  · rintro rfl
    have hd1 := decodePacked2MFast_encodePacked2M M P B ps w₁ p₁ h1
    have hd2 := decodePacked2MFast_encodePacked2M M P B ps w₂ p₁ h2
    rw [hd1] at hd2
    exact Option.some.inj hd2
  · rintro rfl
    rw [h1] at h2
    exact Option.some.inj h2

/-! ## Section 3: All 5 Closed-Form 1-Line Quadratic Lagrangian Bounds -/

/-- Closed-form Lagrangian excess for `m = 0`, Centered, Unary (`babai-design.md` §2.2). -/
noncomputable def phiM0Centered (r_k lam eps : ℝ) : ℝ :=
  let a := lam * r_k ^ 2
  let v0 := (1 / 2 : ℝ) - eps
  if 1 ≤ a * v0 then max 1 (3 - a * v0 ^ 2) else 2 + 2 * eps + 1 / a

/-- Closed-form Lagrangian excess for `m ≥ 1`, Floor, Unary (`babai-design.md` §2.2). -/
noncomputable def phiUnaryFloor (m : ℕ) (r_k lam eps : ℝ) : ℝ :=
  let beta := lam * (r_k * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2
  (m : ℝ) + if 1 ≤ beta then 1 else if (1 / 3 : ℝ) ≤ beta then 2 - beta else 1 + 1 / (4 * beta)

/-- Closed-form Lagrangian excess for `m ≥ 1`, Floor, Shifted-3 (`babai-design.md` §2.2). -/
noncomputable def phiS3Floor (m : ℕ) (r_k lam eps : ℝ) : ℝ :=
  let beta := lam * (r_k * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2
  (m : ℝ) + if (1 / 8 : ℝ) ≤ beta then 2 else 1 / (4 * beta)

/-- Closed-form Lagrangian excess for `m ≥ 1`, Centered, Unary. -/
noncomputable def phiUnaryCentered (m : ℕ) (r_k lam eps : ℝ) : ℝ :=
  let beta := lam * (r_k * ((2 : ℝ) ^ (m - 1) - 1 / 2 - eps)) ^ 2
  (m : ℝ) + if 1 ≤ beta then 1 else if (1 / 3 : ℝ) ≤ beta then 2 - beta else 1 + 1 / (4 * beta)

/-- Closed-form Lagrangian excess for `m ≥ 1`, Centered, Shifted-3. -/
noncomputable def phiS3Centered (m : ℕ) (r_k lam eps : ℝ) : ℝ :=
  let beta := lam * (r_k * ((2 : ℝ) ^ (m - 1) - (1 / 2 + eps) / 3)) ^ 2
  (m : ℝ) + if (1 / 8 : ℝ) ≤ beta then 2 else 1 / (4 * beta)

/-- Unified closed-form Lagrangian excess for any `RiceCoordParam`. -/
noncomputable def coordPhi (cp : RiceCoordParam) (r_k lam eps : ℝ) : ℝ :=
  if cp.shift = 0 then phiM0Centered r_k lam eps
  else match cp.mode, cp.centered with
    | .unary, false => phiUnaryFloor cp.shift r_k lam eps
    | .shifted3, false => phiS3Floor cp.shift r_k lam eps
    | .unary, true => phiUnaryCentered cp.shift r_k lam eps
    | .shifted3, true => phiS3Centered cp.shift r_k lam eps

/-- Pure algebraic 3-case Unary quadratic bound: for all `Q : ℕ` and `beta > 0`,
`Q + 1 - beta * Q^2 ≤ (if 1 ≤ beta then 1 else if 1/3 ≤ beta then 2 - beta else 1 + 1/(4*beta))`. -/
theorem unary_quad_bound (Q : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    (Q : ℝ) + 1 - beta * (Q : ℝ) ^ 2 ≤
      if 1 ≤ beta then 1 else if (1 / 3 : ℝ) ≤ beta then 2 - beta else 1 + 1 / (4 * beta) := by
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  split_ifs with h1 h2
  · cases Q with
    | zero => simp
    | succ q =>
      have hge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      nlinarith
  · match Q with
    | 0 => simp; linarith
    | 1 => norm_num
    | q + 2 =>
      have hge2 : (2 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q + 2)
      have hfac : ((q + 2 : ℕ) : ℝ) ^ 2 - 1 =
          (((q + 2 : ℕ) : ℝ) - 1) * (((q + 2 : ℕ) : ℝ) + 1) := by ring
      have h3 : 3 * (((q + 2 : ℕ) : ℝ) - 1) ≤ ((q + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      nlinarith
  · have hsq : 0 ≤ (beta * (Q : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    have h4 : (Q : ℝ) - beta * (Q : ℝ) ^ 2 ≤ 1 / (4 * beta) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * beta)]
      nlinarith
    linarith

/-- Pure algebraic 1-line Shifted-3 quadratic bound (`(Q - 4)^2 / 8 ≥ 0`!):
for all `Q : ℕ` and `beta > 0`,
`(if Q < 3 then 2 else Q) - beta * Q^2 ≤ (if 1/8 ≤ beta then 2 else 1 / (4 * beta))`. -/
theorem s3_quad_bound (Q : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    ((if Q < 3 then (2 : ℕ) else Q : ℕ) : ℝ) - beta * (Q : ℝ) ^ 2 ≤
      if (1 / 8 : ℝ) ≤ beta then 2 else 1 / (4 * beta) := by
  split_ifs with hQ h1 h2
  · push_cast; nlinarith [sq_nonneg (Q : ℝ)]
  · push_cast
    have hge2 : (2 : ℝ) ≤ 1 / (4 * beta) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * beta)]; linarith
    nlinarith [sq_nonneg (Q : ℝ)]
  · -- 1-line Lean proof: `2 + Q^2 / 8 - Q = (Q - 4)^2 / 8 ≥ 0`!
    have hsq : 0 ≤ ((Q : ℝ) - 4) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (Q : ℝ)]
  · have hsq : 0 ≤ (beta * (Q : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by positivity : 0 < 4 * beta)]
    nlinarith

/-- Lemma 1 (`m = 0`, Centered, Unary): unconditional per-coordinate quadratic bound. -/
theorem phiM0Centered_spec (u : ℕ) {r_k lam eps t : ℝ}
    (hr : 0 < r_k) (hlam : 0 < lam) (heps0 : 0 ≤ eps) (heps : eps < 1 / 2)
    (ht : tMinCent u eps ≤ t) :
    ((u + 1 : ℕ) : ℝ) - lam * (r_k * t) ^ 2 ≤ phiM0Centered r_k lam eps := by
  unfold phiM0Centered
  dsimp only
  set a : ℝ := lam * r_k ^ 2
  set v0 : ℝ := 1 / 2 - eps
  have ha : 0 < a := mul_pos hlam (sq_pos_of_pos hr)
  have hv0 : 0 < v0 := by dsimp only [v0]; linarith
  have ht0 : 0 ≤ t := (tMinCent_nonneg u eps).trans ht
  have hmul_sq : lam * (r_k * t) ^ 2 = a * t ^ 2 := by dsimp only [a]; ring
  rw [hmul_sq]
  cases u with
  | zero =>
    simp only [Nat.cast_one, Nat.zero_add]
    split_ifs with hav
    · have h1 : (1 : ℝ) ≤ max 1 (3 - a * v0 ^ 2) := le_max_left _ _
      nlinarith [sq_nonneg t]
    · have hinv : 0 < 1 / a := div_pos zero_lt_one ha
      nlinarith [sq_nonneg t]
  | succ u' =>
    set u := u' + 1
    have hu_ge1 : 1 ≤ u := Nat.succ_pos u'
    have hdiv_ge : 1 ≤ (u + 1) / 2 := by omega
    have hu_le : (u : ℝ) ≤ 2 * (((u + 1) / 2 : ℕ) : ℝ) := by
      have hnat : u ≤ 2 * ((u + 1) / 2) := by omega
      exact_mod_cast hnat
    set v : ℝ := (((u + 1) / 2 : ℕ) : ℝ) - 1 / 2 - eps
    have hv_ge : v0 ≤ v := by
      dsimp only [v, v0]
      have h1 : (1 : ℝ) ≤ (((u + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      linarith
    have hv_le_t : v ≤ t := (le_max_right 0 v).trans ht
    have hv_sq : v ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hv_le_t
    have hu1_le : ((u + 1 : ℕ) : ℝ) ≤ 2 * v + 2 + 2 * eps := by
      push_cast; dsimp only [v]; linarith
    split_ifs with hav
    · have hmax : 3 - a * v0 ^ 2 ≤ max 1 (3 - a * v0 ^ 2) := le_max_right _ _
      have hdec : 2 * v + 2 + 2 * eps - a * v ^ 2 ≤ 3 - a * v0 ^ 2 := by
        have h3 : 2 * v0 + 2 + 2 * eps = 3 := by dsimp only [v0]; ring
        have hquad : 2 * (v - v0) ≤ a * (v ^ 2 - v0 ^ 2) := by
          have hfac : v ^ 2 - v0 ^ 2 = (v - v0) * (v + v0) := by ring
          have h2le : 2 ≤ a * (v + v0) := by nlinarith
          rw [hfac]
          have hmul : 2 * (v - v0) ≤ (a * (v + v0)) * (v - v0) :=
            mul_le_mul_of_nonneg_right h2le (by linarith)
          linarith
        linarith
      nlinarith
    · have hsq : 0 ≤ (a * v - 1) ^ 2 := sq_nonneg _
      have hcompl : 2 * v - a * v ^ 2 ≤ 1 / a := by
        rw [le_div_iff₀ ha]; nlinarith
      nlinarith

/-- Helper: for `m ≥ 1`, Floor offset gives `tMinFloor u eps ≥ Q * (2^(m-1) - eps)` where `Q = u / 2^m`. -/
private theorem floor_tMin_ge_mul (m u : ℕ) (hm : 1 ≤ m) {eps : ℝ} (heps0 : 0 ≤ eps) :
    ((u / 2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - eps) ≤ tMinFloor u eps := by
  set Q := u / 2 ^ m
  cases hQ : Q with
  | zero => simp [tMinFloor_nonneg]
  | succ q =>
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ m' => simp [pow_succ, mul_comm]
    have hdiv_ge : (q + 1) * 2 ^ (m - 1) ≤ u / 2 := by
      have h1 : Q * 2 ^ m ≤ u := Nat.div_mul_le_self u (2 ^ m)
      rw [hQ, hpow] at h1
      have h2 : 2 * ((q + 1) * 2 ^ (m - 1)) ≤ u := by linarith
      omega
    have hdiv_r : ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) ≤ ((u / 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_ge
    have hge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    have hle : ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - eps) ≤ ((u / 2 : ℕ) : ℝ) - eps := by
      nlinarith
    exact hle.trans (le_max_right 0 _)

/-- Lemma 2 (`m ≥ 1`, Floor, Unary): unconditional per-coordinate quadratic bound. -/
theorem phiUnaryFloor_spec {m : ℕ} (hm : 1 ≤ m) (u : ℕ) {r_k lam eps t : ℝ}
    (hr : 0 < r_k) (hlam : 0 < lam) (heps0 : 0 ≤ eps) (heps : eps < (2 : ℝ) ^ (m - 1))
    (ht : tMinFloor u eps ≤ t) :
    (((u / 2 ^ m + 1) + m : ℕ) : ℝ) - lam * (r_k * t) ^ 2 ≤ phiUnaryFloor m r_k lam eps := by
  unfold phiUnaryFloor; dsimp only
  set Q := u / 2 ^ m
  set step : ℝ := (2 : ℝ) ^ (m - 1) - eps
  have hstep : 0 < step := by dsimp only [step]; linarith
  have hbeta_pos : 0 < lam * (r_k * step) ^ 2 := mul_pos hlam (sq_pos_of_pos (mul_pos hr hstep))
  have hQt : (Q : ℝ) * step ≤ t := (floor_tMin_ge_mul m u hm heps0).trans ht
  have ht_sq : ((Q : ℝ) * step) ^ 2 ≤ t ^ 2 :=
    sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) Q]) hQt
  have hquad_le : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 ≤ lam * (r_k * t) ^ 2 := by
    have h1 : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 = lam * r_k ^ 2 * ((Q : ℝ) * step) ^ 2 := by ring
    have h2 : lam * (r_k * t) ^ 2 = lam * r_k ^ 2 * t ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
  have hub := unary_quad_bound Q hbeta_pos
  push_cast
  linarith

/-- Lemma 3 (`m ≥ 1`, Floor, Shifted-3): unconditional per-coordinate quadratic bound. -/
theorem phiS3Floor_spec {m : ℕ} (hm : 1 ≤ m) (u : ℕ) {r_k lam eps t : ℝ}
    (hr : 0 < r_k) (hlam : 0 < lam) (heps0 : 0 ≤ eps) (heps : eps < (2 : ℝ) ^ (m - 1))
    (ht : tMinFloor u eps ≤ t) :
    (((if u / 2 ^ m < 3 then 2 else u / 2 ^ m) + m : ℕ) : ℝ) - lam * (r_k * t) ^ 2 ≤
      phiS3Floor m r_k lam eps := by
  unfold phiS3Floor; dsimp only
  set Q := u / 2 ^ m
  set step : ℝ := (2 : ℝ) ^ (m - 1) - eps
  have hstep : 0 < step := by dsimp only [step]; linarith
  have hbeta_pos : 0 < lam * (r_k * step) ^ 2 := mul_pos hlam (sq_pos_of_pos (mul_pos hr hstep))
  have hQt : (Q : ℝ) * step ≤ t := (floor_tMin_ge_mul m u hm heps0).trans ht
  have ht_sq : ((Q : ℝ) * step) ^ 2 ≤ t ^ 2 :=
    sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) Q]) hQt
  have hquad_le : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 ≤ lam * (r_k * t) ^ 2 := by
    have h1 : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 = lam * r_k ^ 2 * ((Q : ℝ) * step) ^ 2 := by ring
    have h2 : lam * (r_k * t) ^ 2 = lam * r_k ^ 2 * t ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
  have hub := s3_quad_bound Q hbeta_pos
  push_cast at hub ⊢
  linarith

/-- Lemma 4 (`m ≥ 1`, Centered, Unary): unconditional per-coordinate quadratic bound. -/
theorem phiUnaryCentered_spec {m : ℕ} (hm : 1 ≤ m) (u : ℕ) {r_k lam eps t : ℝ}
    (hr : 0 < r_k) (hlam : 0 < lam) (heps0 : 0 ≤ eps) (heps : 1 / 2 + eps < (2 : ℝ) ^ (m - 1))
    (ht : tMinCent u eps ≤ t) :
    (((u / 2 ^ m + 1) + m : ℕ) : ℝ) - lam * (r_k * t) ^ 2 ≤ phiUnaryCentered m r_k lam eps := by
  unfold phiUnaryCentered; dsimp only
  set Q := u / 2 ^ m
  set step : ℝ := (2 : ℝ) ^ (m - 1) - 1 / 2 - eps
  have hstep : 0 < step := by dsimp only [step]; linarith
  have hbeta_pos : 0 < lam * (r_k * step) ^ 2 := mul_pos hlam (sq_pos_of_pos (mul_pos hr hstep))
  have hQt : (Q : ℝ) * step ≤ t := by
    cases hQ : Q with
    | zero => simp [(tMinCent_nonneg u eps).trans ht]
    | succ q =>
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with | zero => omega | succ m' => simp [pow_succ, mul_comm]
      have hdiv_ge : (q + 1) * 2 ^ (m - 1) ≤ (u + 1) / 2 := by
        have h1 : Q * 2 ^ m ≤ u := Nat.div_mul_le_self u (2 ^ m)
        rw [hQ, hpow] at h1
        have h2 : 2 * ((q + 1) * 2 ^ (m - 1)) ≤ u := by linarith
        omega
      have hdiv_r : ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) ≤ (((u + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hdiv_ge
      have hge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      have hle : ((q + 1 : ℕ) : ℝ) * step ≤ (((u + 1) / 2 : ℕ) : ℝ) - 1 / 2 - eps := by
        dsimp only [step]; nlinarith
      exact (hle.trans (le_max_right 0 _)).trans ht
  have ht_sq : ((Q : ℝ) * step) ^ 2 ≤ t ^ 2 :=
    sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) Q]) hQt
  have hquad_le : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 ≤ lam * (r_k * t) ^ 2 := by
    have h1 : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 = lam * r_k ^ 2 * ((Q : ℝ) * step) ^ 2 := by ring
    have h2 : lam * (r_k * t) ^ 2 = lam * r_k ^ 2 * t ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
  have hub := unary_quad_bound Q hbeta_pos
  push_cast
  linarith

/-- Lemma 5 (`m ≥ 1`, Centered, Shifted-3): unconditional per-coordinate quadratic bound. -/
theorem phiS3Centered_spec {m : ℕ} (hm : 1 ≤ m) (u : ℕ) {r_k lam eps t : ℝ}
    (hr : 0 < r_k) (hlam : 0 < lam) (heps0 : 0 ≤ eps)
    (heps : (1 / 2 + eps) / 3 < (2 : ℝ) ^ (m - 1))
    (ht : tMinCent u eps ≤ t) :
    (((if u / 2 ^ m < 3 then 2 else u / 2 ^ m) + m : ℕ) : ℝ) - lam * (r_k * t) ^ 2 ≤
      phiS3Centered m r_k lam eps := by
  unfold phiS3Centered; dsimp only
  set Q := u / 2 ^ m
  set step : ℝ := (2 : ℝ) ^ (m - 1) - (1 / 2 + eps) / 3
  have hstep : 0 < step := by dsimp only [step]; linarith
  have hbeta_pos : 0 < lam * (r_k * step) ^ 2 := mul_pos hlam (sq_pos_of_pos (mul_pos hr hstep))
  by_cases hQ3 : Q < 3
  · simp only [hQ3, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
    have hge2 : (2 : ℝ) ≤ if (1 / 8 : ℝ) ≤ lam * (r_k * step) ^ 2 then 2
        else 1 / (4 * (lam * (r_k * step) ^ 2)) := by
      split_ifs with h1
      · exact le_refl 2
      · rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg (r_k * t)]
  · have hQge3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 3 ≤ Q)
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      cases m with | zero => omega | succ m' => simp [pow_succ, mul_comm]
    have hdiv_ge : Q * 2 ^ (m - 1) ≤ (u + 1) / 2 := by
      have h1 : Q * 2 ^ m ≤ u := Nat.div_mul_le_self u (2 ^ m)
      rw [hpow] at h1
      have h2 : 2 * (Q * 2 ^ (m - 1)) ≤ u := by linarith
      omega
    have hdiv_r : (Q : ℝ) * (2 : ℝ) ^ (m - 1) ≤ (((u + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_ge
    have hQt : (Q : ℝ) * step ≤ t := by
      have hle : (Q : ℝ) * step ≤ (((u + 1) / 2 : ℕ) : ℝ) - 1 / 2 - eps := by
        dsimp only [step]; nlinarith
      exact (hle.trans (le_max_right 0 _)).trans ht
    have ht_sq : ((Q : ℝ) * step) ^ 2 ≤ t ^ 2 :=
      sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) Q]) hQt
    have hquad_le : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 ≤ lam * (r_k * t) ^ 2 := by
      have h1 : lam * (r_k * step) ^ 2 * (Q : ℝ) ^ 2 = lam * r_k ^ 2 * ((Q : ℝ) * step) ^ 2 := by ring
      have h2 : lam * (r_k * t) ^ 2 = lam * r_k ^ 2 * t ^ 2 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
    have hub := s3_quad_bound Q hbeta_pos
    simp only [hQ3, ↓reduceIte] at hub ⊢
    push_cast
    linarith

/-- **Master Quadratic Lagrangian Euclidean-Ball Non-Overflow Theorem (2-Mode Pure-Shift Rice):**
For ANY `lam > 0`, ANY valid per-coordinate configuration `ps : Fin d → RiceCoordParam`
(with `shift = 0 → mode = unary ∧ centered = true`), and EVERY `w : Fin d → ℤ` with
`gsNorm r mu w ≤ R` and row errors `≤ eps_mu < 1/2`:
`length ≤ lam * R^2 + ∑_k coordPhi (ps k) (r k) lam eps_mu`. -/
theorem encodeVec2M_length_le_lagrangian {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (ps : Fin d → RiceCoordParam) (w : Fin d → ℤ)
    {R lam eps_mu : ℝ} (hr : ∀ k, 0 < r k) (hlam : 0 < lam)
    (heps0 : 0 ≤ eps_mu) (heps : eps_mu < 1 / 2)
    (hvalid : ∀ k, (ps k).shift = 0 → (ps k).mode = .unary ∧ (ps k).centered = true)
    (hR : gsNorm r mu w ≤ R)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    let off : Fin d → ℤ := fun k => (ps k).offset P
    ((encodeVec2M ps (babaiEncodeQOff M P off w)).length : ℝ) ≤
      lam * R ^ 2 + ∑ k : Fin d, coordPhi (ps k) (r k) lam eps_mu := by
  intro off
  rw [encodeVec2M_length, Nat.cast_sum]
  have hsum_le : ∑ k : Fin d,
        (((encodeCoord2M (ps k) (zigzag (babaiEncodeQOff M P off w k))).length : ℝ) -
          lam * (gsCoord r mu w k) ^ 2) ≤
      ∑ k : Fin d, coordPhi (ps k) (r k) lam eps_mu := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hsq_eq : (gsCoord r mu w k) ^ 2 = (r k * (|gsCoord r mu w k| / r k)) ^ 2 := by
      rw [mul_div_cancel₀ _ (ne_of_gt (hr k)), sq_abs]
    rw [hsq_eq]
    rw [encodeCoord2M_length]
    unfold coordPhi
    by_cases hsh : (ps k).shift = 0
    · obtain ⟨hmode, hcent⟩ := hvalid k hsh
      simp only [hsh, ↓reduceIte, hmode, pow_zero, Nat.div_one, add_zero]
      have hoff_k : off k = (2 : ℤ) ^ (P - 1) := by
        simp only [off, RiceCoordParam.offset, hcent, ↓reduceIte]
      have ht := tMinCent_le_abs_div M hP off r mu w k hoff_k (hr k) (h_err k)
      exact phiM0Centered_spec _ (hr k) hlam heps0 heps ht
    · have hm : 1 ≤ (ps k).shift := Nat.pos_of_ne_zero hsh
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ps k).shift - 1) := by
        have : 1 ≤ 2 ^ ((ps k).shift - 1) := Nat.one_le_two_pow
        exact_mod_cast this
      simp only [hsh, ↓reduceIte]
      cases hmode : (ps k).mode <;> cases hcent : (ps k).centered
      · have hoff_k : off k = 0 := by simp [off, RiceCoordParam.offset, hcent]
        have ht := tMinFloor_le_abs_div M P off r mu w k hoff_k (hr k) (h_err k)
        exact phiUnaryFloor_spec hm _ (hr k) hlam heps0 (by linarith) ht
      · have hoff_k : off k = (2 : ℤ) ^ (P - 1) := by simp [off, RiceCoordParam.offset, hcent]
        have ht := tMinCent_le_abs_div M hP off r mu w k hoff_k (hr k) (h_err k)
        exact phiUnaryCentered_spec hm _ (hr k) hlam heps0 (by linarith) ht
      · have hoff_k : off k = 0 := by simp [off, RiceCoordParam.offset, hcent]
        have ht := tMinFloor_le_abs_div M P off r mu w k hoff_k (hr k) (h_err k)
        exact phiS3Floor_spec hm _ (hr k) hlam heps0 (by linarith) ht
      · have hoff_k : off k = (2 : ℤ) ^ (P - 1) := by simp [off, RiceCoordParam.offset, hcent]
        have ht := tMinCent_le_abs_div M hP off r mu w k hoff_k (hr k) (h_err k)
        exact phiS3Centered_spec hm _ (hr k) hlam heps0 (by linarith) ht
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hnorm_sq : ∑ k : Fin d, (gsCoord r mu w k) ^ 2 ≤ R ^ 2 := by
    rw [← sq_gsNorm]
    exact sq_le_sq' (by linarith [gsNorm_nonneg r mu w]) hR
  nlinarith

/-! ## Section 4: Sharp Global Unconditional `C_0` Formula for 2-Mode Adaptive-Half-Shift Rice -/

/-- Exact closed-form per-coordinate excess constant at `γ = 13/18`, `κ = c/2`:
`C_0(eps) = 67/18 + (1/2) log₂(9/26) - log₂(1 - eps/2)` (`≈ 2.9683` at `eps = 1/64`,
`≈ 3.0027` at `eps = 1/16`, only `+0.92` b/c above the Euclidean ball volume lower bound!). -/
noncomputable def twoModeC0 (eps : ℝ) : ℝ :=
  (67 / 18 : ℝ) + (1 / 2 : ℝ) * Real.logb 2 (9 / 26 : ℝ) - Real.logb 2 (1 - eps / 2)

/-- Elementary concavity inequality on `beta ∈ [1/4, 1/3]`:
`1 / (4 * beta) + (1/2) * log₂ beta ≤ 0` (uses only `8 ≤ 9` and concavity of `Real.log`!). -/
private theorem inv_four_add_half_logb_le_zero {beta : ℝ}
    (hlo : (1 / 4 : ℝ) ≤ beta) (hhi : beta ≤ 1 / 3) :
    1 / (4 * beta) + (1 / 2 : ℝ) * Real.logb 2 beta ≤ 0 := by
  have hbeta_pos : 0 < beta := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 1 / beta
  have ht_ge : (3 : ℝ) ≤ t := by dsimp only [t]; rw [le_div_iff₀ hbeta_pos]; linarith
  have ht_le : t ≤ 4 := by dsimp only [t]; rw [div_le_iff₀ hbeta_pos]; linarith
  set lam : ℝ := t - 3
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam1 : 0 ≤ 1 - lam := by dsimp only [lam]; linarith
  have hsum1 : (1 - lam) + lam = 1 := by ring
  have hcomb : (1 - lam) • (3 : ℝ) + lam • (4 : ℝ) = t := by
    simp only [smul_eq_mul, lam]; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hlog_ge : (1 - lam) • Real.log 3 + lam • Real.log 4 ≤ Real.log t := by
    have h := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 4)) hlam1 hlam0 hsum1
    rwa [hcomb] at h
  have hlog3 : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have h89 : (8 : ℝ) ≤ (9 : ℝ) := by norm_num
    have hlog89 := Real.log_le_log (by norm_num) h89
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hlog_t_ge : (t / 2) * Real.log 2 ≤ Real.log t := by
    simp only [smul_eq_mul, hlog4] at hlog_ge
    have hlin : (1 - lam) * ((3 / 2 : ℝ) * Real.log 2) + lam * (2 * Real.log 2) =
        (t / 2) * Real.log 2 := by dsimp only [lam]; ring
    nlinarith
  have hlogb_beta : Real.logb 2 beta = -Real.log t / Real.log 2 := by
    dsimp only [t]
    rw [one_div, Real.log_inv, neg_neg]
    rfl
  rw [hlogb_beta]
  have ht_div : 1 / (4 * beta) = t / 4 := by dsimp only [t]; ring
  rw [ht_div]
  have hmul : (t / 4 + (1 / 2 : ℝ) * (-Real.log t / Real.log 2)) * (2 * Real.log 2) =
      (t / 2) * Real.log 2 - Real.log t := by
    field_simp [ne_of_gt hlog2_pos]; ring
  nlinarith

/-- Elementary 4-line inequality on `beta ∈ (0, 1/2]`:
`2 - beta + (1/2) * log₂ beta ≤ 1` (uses ONLY `Real.log x ≤ x - 1`!). -/
private theorem two_sub_beta_add_half_logb_le_one {beta : ℝ}
    (hpos : 0 < beta) (hhi : beta ≤ 1 / 2) :
    2 - beta + (1 / 2 : ℝ) * Real.logb 2 beta ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_2b : Real.log (2 * beta) ≤ 2 * beta - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hstep : 2 * beta - 1 ≤ Real.log 2 * (2 * beta - 1) := by nlinarith
  have hlog_mul : Real.log (2 * beta) = Real.log 2 + Real.log beta :=
    Real.log_mul (by norm_num) (ne_of_gt hpos)
  have hlogb : (1 / 2 : ℝ) * Real.logb 2 beta ≤ beta - 1 := by
    unfold Real.logb
    have hmul : (1 / 2 : ℝ) * (Real.log beta / Real.log 2) * (2 * Real.log 2) = Real.log beta := by
      field_simp [ne_of_gt hlog2_pos]
    have h1 : Real.log beta ≤ (beta - 1) * (2 * Real.log 2) := by linarith
    nlinarith
  linarith

private theorem twoModeC0_ge_49_18 {eps : ℝ} (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 16) :
    (49 / 18 : ℝ) ≤ twoModeC0 eps := by
  unfold twoModeC0
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog926 : (-2 : ℝ) ≤ Real.logb 2 (9 / 26 : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 9 / 26)
    have hq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, hlog2_2]; ring
    linarith
  have hlog_eps : Real.logb 2 (1 - eps / 2) ≤ 0 := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith : (0 : ℝ) < 1 - eps / 2)
      (by linarith : 1 - eps / 2 ≤ 1)
    simpa [Real.logb_one] using h1
  linarith

private theorem twoModeC0_eq_gamma (eps : ℝ) :
    twoModeC0 eps =
      (13 / 18 : ℝ) + 2 - (1 / 2 : ℝ) * Real.logb 2 (13 / 18 : ℝ) - Real.logb 2 (1 - eps / 2) := by
  unfold twoModeC0
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h926_eq : (9 / 26 : ℝ) = (1 / 4 : ℝ) / (13 / 18 : ℝ) := by norm_num
  rw [h926_eq, Real.logb_div (by norm_num) (by norm_num)]
  have hlogq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [this, Real.logb_inv, Real.logb_pow, hlog2_2]; ring
  rw [hlogq]; ring

/-- Helper for the tiny `m = n0 + 1` overshoot subcase (`beta n0 < 1/8` and `beta (n0 + 1) > 1/2`):
choosing `⟨n0, shifted3, false⟩` satisfies the exact `twoModeC0 eps` bound via `31^4 ≤ 2 * 30^4`. -/
private theorem twoMode_overshoot_bound {r_k s c eps : ℝ} {n0 : ℕ}
    (hr : 0 < r_k) (hs : 0 < s) (hc : 0 < c) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 16)
    (hn0_pos : 0 < n0)
    (hprev_lt : ((13 / 18 : ℝ) / (c * s) ^ 2) * (r_k * ((2 : ℝ) ^ (n0 - 1) - eps)) ^ 2 < 1 / 8)
    (hbm_gt : (1 / 2 : ℝ) < ((13 / 18 : ℝ) / (c * s) ^ 2) * (r_k * ((2 : ℝ) ^ n0 - eps)) ^ 2) :
    (13 / 18 : ℝ) + coordPhi ⟨n0, .shifted3, false⟩ r_k ((13 / 18 : ℝ) / (c * s) ^ 2) eps ≤
      -Real.logb 2 (r_k / (c * s)) + twoModeC0 eps := by
  set γ : ℝ := 13 / 18
  set lam : ℝ := γ / (c * s) ^ 2
  set z : ℝ := r_k / (c * s)
  have hcs_pos : 0 < c * s := mul_pos hc hs
  have hz_pos : 0 < z := div_pos hr hcs_pos
  have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  let beta : ℕ → ℝ := fun m => lam * (r_k * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2
  have hbeta_eq : ∀ m, beta m = γ * (z * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2 := by
    intro m; dsimp only [beta, lam, z]; field_simp [ne_of_gt hcs_pos]
  have hpow_n0 : (1 : ℝ) ≤ (2 : ℝ) ^ (n0 - 1) := by
    have : 1 ≤ 2 ^ (n0 - 1) := Nat.one_le_two_pow
    exact_mod_cast this
  have hpow_succ : (2 : ℝ) ^ n0 = 2 * (2 : ℝ) ^ (n0 - 1) := by
    have hsub : n0 = (n0 - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ, mul_comm]
  have hratio : (2 : ℝ) ^ n0 - eps ≤ (31 / 15 : ℝ) * ((2 : ℝ) ^ (n0 - 1) - eps) := by
    rw [hpow_succ]; linarith
  have hsub_pos : 0 < (2 : ℝ) ^ n0 - eps := by rw [hpow_succ]; linarith
  have hbn0_ge : (1 / 9 : ℝ) ≤ beta n0 := by
    have hle_bm : beta (n0 + 1) ≤ (31 / 15 : ℝ) ^ 2 * beta n0 := by
      rw [hbeta_eq (n0 + 1), hbeta_eq n0, Nat.add_sub_cancel]
      have h1 : z * ((2 : ℝ) ^ n0 - eps) ≤
          (31 / 15 : ℝ) * (z * ((2 : ℝ) ^ (n0 - 1) - eps)) := by
        have := mul_le_mul_of_nonneg_left hratio (le_of_lt hz_pos); linarith
      have hnonneg : 0 ≤ z * ((2 : ℝ) ^ n0 - eps) :=
        mul_nonneg (le_of_lt hz_pos) (le_of_lt hsub_pos)
      have h2 : (z * ((2 : ℝ) ^ n0 - eps)) ^ 2 ≤
          ((31 / 15 : ℝ) * (z * ((2 : ℝ) ^ (n0 - 1) - eps))) ^ 2 :=
        sq_le_sq' (by linarith) h1
      have h3 : ((31 / 15 : ℝ) * (z * ((2 : ℝ) ^ (n0 - 1) - eps))) ^ 2 =
          (31 / 15 : ℝ) ^ 2 * (z * ((2 : ℝ) ^ (n0 - 1) - eps)) ^ 2 := by ring
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hγ_pos)
      linarith
    have hbm_gt' : (1 / 2 : ℝ) < beta (n0 + 1) := by
      simpa only [beta, Nat.add_sub_cancel] using hbm_gt
    have hconst : (1 / 9 : ℝ) * (31 / 15 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    linarith
  have hbn0_pos : 0 < beta n0 := by linarith
  have hphi : coordPhi ⟨n0, .shifted3, false⟩ r_k lam eps = (n0 : ℝ) + 1 / (4 * beta n0) := by
    unfold coordPhi phiS3Floor
    have hne : n0 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hnot : ¬ ((1 / 8 : ℝ) ≤ beta n0) := not_le.mpr hprev_lt
    show (n0 : ℝ) + (if (1 / 8 : ℝ) ≤ beta n0 then 2 else 1 / (4 * beta n0)) = _
    simp only [hnot, ↓reduceIte]
  have hfact0_pos : 0 < 1 - eps / (2 : ℝ) ^ (n0 - 1) := by
    have : eps / (2 : ℝ) ^ (n0 - 1) ≤ eps := by
      simpa using div_le_div_of_nonneg_left heps0 zero_lt_one hpow_n0
    linarith
  have hn0_log_id : (n0 : ℝ) + Real.logb 2 z =
      1 + (1 / 2 : ℝ) * (Real.logb 2 (beta n0) - Real.logb 2 γ) -
        Real.logb 2 (1 - eps / (2 : ℝ) ^ (n0 - 1)) := by
    have hdiv : beta n0 / γ =
        (z * (2 : ℝ) ^ (n0 - 1) * (1 - eps / (2 : ℝ) ^ (n0 - 1))) ^ 2 := by
      rw [hbeta_eq n0, mul_div_cancel_left₀ _ (ne_of_gt hγ_pos)]
      congr 1
      have h2ne : (2 : ℝ) ^ (n0 - 1) ≠ 0 := by positivity
      field_simp [h2ne]
    rw [← Real.logb_div (ne_of_gt hbn0_pos) (ne_of_gt hγ_pos), hdiv, Real.logb_pow]
    push_cast
    have hprod1 : 0 < z * (2 : ℝ) ^ (n0 - 1) := by positivity
    rw [Real.logb_mul (ne_of_gt hprod1) (ne_of_gt hfact0_pos),
      Real.logb_mul (ne_of_gt hz_pos) (by positivity),
      Real.logb_pow, hlog2_2, mul_one]
    have hsub : ((n0 - 1 : ℕ) : ℝ) = (n0 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n0), Nat.cast_one]
    rw [hsub]; ring
  have hinv_le : 1 / (4 * beta n0) ≤ 9 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_bn0_le : Real.logb 2 (beta n0) ≤ -3 := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbn0_pos (le_of_lt hprev_lt)
    have h8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, hlog2_2]; ring
    linarith
  have heps_gap : -Real.logb 2 (1 - eps / (2 : ℝ) ^ (n0 - 1)) +
      Real.logb 2 (1 - eps / 2) ≤ 1 / 4 := by
    have hge_eps : 1 - eps ≤ 1 - eps / (2 : ℝ) ^ (n0 - 1) := by
      have : eps / (2 : ℝ) ^ (n0 - 1) ≤ eps := by
        simpa using div_le_div_of_nonneg_left heps0 zero_lt_one hpow_n0
      linarith
    have hlog_eps : Real.logb 2 (1 - eps) ≤ Real.logb 2 (1 - eps / (2 : ℝ) ^ (n0 - 1)) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hge_eps
    have hquot : (1 - eps / 2) / (1 - eps) ≤ 31 / 30 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_quot : Real.logb 2 ((1 - eps / 2) / (1 - eps)) ≤ 1 / 4 := by
      have hposq : 0 < (1 - eps / 2) / (1 - eps) := div_pos (by linarith) (by linarith)
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hposq hquot
      have hpow4 : ((31 / 30 : ℝ) ^ (4 : ℕ)) ≤ 2 := by norm_num
      have hlog4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow4
      rw [Real.logb_pow, hlog2_2] at hlog4
      linarith
    rw [Real.logb_div (by linarith) (by linarith)] at hlog_quot
    linarith
  have hC0_rew := twoModeC0_eq_gamma eps
  rw [hphi, hC0_rew]
  dsimp only [γ, z] at hn0_log_id ⊢
  linarith

/-- Constructive existence of a 2-Mode Adaptive-Half-Shift Rice coordinate parameter achieving
the sharp `twoModeC0 eps` bound at `γ = 13/18`, `κ = c / 2` for EVERY `r_k > 0` and
`0 ≤ eps ≤ 1/16`. -/
theorem exists_twoMode_coordParam {r_k s c eps : ℝ}
    (hr : 0 < r_k) (hs : 0 < s) (hc : 0 < c) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 16) :
    ∃ cp : RiceCoordParam, 1 ≤ cp.shift ∧ cp.centered = false ∧
      (13 / 18 : ℝ) + coordPhi cp r_k ((13 / 18 : ℝ) / (c * s) ^ 2) eps ≤
        max 0 (Real.logb 2 ((c / 2) * s / r_k)) + Real.logb 2 2 + twoModeC0 eps := by
  set γ : ℝ := 13 / 18
  set lam : ℝ := γ / (c * s) ^ 2
  set z : ℝ := r_k / (c * s)
  have hcs_pos : 0 < c * s := mul_pos hc hs
  have hz_pos : 0 < z := div_pos hr hcs_pos
  have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
  have hlam_pos : 0 < lam := div_pos hγ_pos (sq_pos_of_pos hcs_pos)
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hC0_ge_49_18 : (49 / 18 : ℝ) ≤ twoModeC0 eps := twoModeC0_ge_49_18 heps0 heps
  -- Helper: `beta m = γ * (z * (2^(m-1) - eps))^2`
  let beta : ℕ → ℝ := fun m => lam * (r_k * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2
  have hbeta_eq : ∀ m, beta m = γ * (z * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2 := by
    intro m
    dsimp only [beta, lam, z]
    field_simp [ne_of_gt hcs_pos]
  by_cases hz_ge : (1 / 2 : ℝ) ≤ z
  · -- Case 1: `z ≥ 1/2`: use `⟨1, shifted3, false⟩`; `beta 1 ≥ 1/8` unconditionally!
    refine ⟨⟨1, .shifted3, false⟩, le_refl 1, rfl, ?_⟩
    have hb1 : (1 / 8 : ℝ) ≤ beta 1 := by
      rw [hbeta_eq 1]; simp only [Nat.sub_self, pow_zero]
      have h1 : (15 / 32 : ℝ) ≤ z * (1 - eps) := by nlinarith
      dsimp only [γ]; nlinarith
    have hphi : coordPhi ⟨1, .shifted3, false⟩ r_k lam eps = 3 := by
      unfold coordPhi phiS3Floor
      simp only [one_ne_zero, ↓reduceIte]
      have : (1 / 8 : ℝ) ≤ lam * (r_k * ((2 : ℝ) ^ (1 - 1) - eps)) ^ 2 := hb1
      simp only [this, ↓reduceIte, Nat.cast_one]
      ring
    rw [hphi, hlog2_2]
    have hmax : (0 : ℝ) ≤ max 0 (Real.logb 2 ((c / 2) * s / r_k)) := le_max_left _ _
    linarith
  · -- Case 2: `z < 1/2`, so `log₂((c/2) * s / r_k) = -1 - log₂ z > 0`
    have hz_lt : z < 1 / 2 := lt_of_not_ge hz_ge
    have hlog_max : max 0 (Real.logb 2 ((c / 2) * s / r_k)) + Real.logb 2 2 = -Real.logb 2 z := by
      have hpos_div : 1 < (c / 2) * s / r_k := by
        rw [one_lt_div hr]
        dsimp only [z] at hz_lt
        rw [div_lt_iff₀ hcs_pos] at hz_lt
        linarith
      have hlog_pos : 0 ≤ Real.logb 2 ((c / 2) * s / r_k) := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) zero_lt_one (le_of_lt hpos_div)
        simpa [Real.logb_one] using this
      rw [max_eq_right hlog_pos]
      have heq : (c / 2) * s / r_k = (2 * z)⁻¹ := by
        dsimp only [z]; field_simp [ne_of_gt hr, ne_of_gt hcs_pos]
      rw [heq, Real.logb_inv, Real.logb_mul (by norm_num) (ne_of_gt hz_pos), hlog2_2]
      ring
    rw [hlog_max]
    by_cases hb1 : (1 / 8 : ℝ) ≤ beta 1
    · -- Subcase 2a: `beta 1 ≥ 1/8` and `z < 1/2`: `⟨1, shifted3, false⟩` gives `γ + 3 ≤ 49/18 - log₂ z`!
      refine ⟨⟨1, .shifted3, false⟩, le_refl 1, rfl, ?_⟩
      have hphi : coordPhi ⟨1, .shifted3, false⟩ r_k lam eps = 3 := by
        unfold coordPhi phiS3Floor
        simp only [one_ne_zero, ↓reduceIte]
        have : (1 / 8 : ℝ) ≤ lam * (r_k * ((2 : ℝ) ^ (1 - 1) - eps)) ^ 2 := hb1
        simp only [this, ↓reduceIte, Nat.cast_one]
        ring
      have hlogz_le : Real.logb 2 z ≤ -1 := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hz_pos (le_of_lt hz_lt)
        have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, hlog2_2]
        linarith
      rw [hphi]
      dsimp only [γ]
      linarith
    · -- Subcase 2b: `beta 1 < 1/8`. Find smallest `m ≥ 2` with `beta m ≥ 1/8`!
      have hex : ∃ n : ℕ, (1 / 8 : ℝ) ≤ beta (n + 1) := by
        -- Choose `n` large enough that `2^n ≥ 1 / z + 1`
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / z + 1)
        refine ⟨n, ?_⟩
        rw [hbeta_eq (n + 1), Nat.add_sub_cancel]
        have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
        have hprod : (1 : ℝ) ≤ z * ((2 : ℝ) ^ n - eps) := by
          have h1 : 1 / z ≤ (2 : ℝ) ^ n - eps := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hz_pos)
          rwa [mul_one_div_cancel (ne_of_gt hz_pos)] at h2
        dsimp only [γ]; nlinarith
      classical
      obtain ⟨n0, hn0_spec, hn0_min⟩ :
          ∃ n0 : ℕ, (1 / 8 : ℝ) ≤ beta (n0 + 1) ∧ ∀ j < n0, ¬ ((1 / 8 : ℝ) ≤ beta (j + 1)) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
      have hn0_pos : 0 < n0 := by
        by_contra h0
        have h0' : n0 = 0 := by omega
        rw [h0'] at hn0_spec
        exact hb1 hn0_spec
      have hprev_lt : beta n0 < 1 / 8 := by
        have hlt : n0 - 1 < n0 := by omega
        have hnot := hn0_min (n0 - 1) hlt
        have hsub : n0 - 1 + 1 = n0 := by omega
        rw [hsub] at hnot
        exact lt_of_not_ge hnot
      set m : ℕ := n0 + 1
      have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
      have hpow_m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hfactor_ge : 1 - eps / 2 ≤ 1 - eps / (2 : ℝ) ^ (m - 1) := by
        have h1 : eps / (2 : ℝ) ^ (m - 1) ≤ eps / 2 :=
          div_le_div_of_nonneg_left heps0 (by norm_num) hpow_m_ge2
        linarith
      -- Express `(m : ℝ) + log₂ z` in terms of `beta m`:
      have hbm_pos : 0 < beta m := by linarith
      have hsub_pos : 0 < (2 : ℝ) ^ (m - 1) - eps := by linarith
      have hfact_pos : 0 < 1 - eps / (2 : ℝ) ^ (m - 1) := by
        have : eps / (2 : ℝ) ^ (m - 1) ≤ 1 / 32 := by
          have := div_le_div_of_nonneg_left heps0 (by norm_num : (0 : ℝ) < 2) hpow_m_ge2
          linarith
        linarith
      have hm_log_id : (m : ℝ) + Real.logb 2 z =
          1 + (1 / 2 : ℝ) * Real.logb 2 (beta m / γ) -
            Real.logb 2 (1 - eps / (2 : ℝ) ^ (m - 1)) := by
        have hbm_div : beta m / γ = (z * (2 : ℝ) ^ (m - 1) * (1 - eps / (2 : ℝ) ^ (m - 1))) ^ 2 := by
          rw [hbeta_eq m, mul_div_cancel_left₀ _ (ne_of_gt hγ_pos)]
          congr 1
          have h2ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp [h2ne]
        rw [hbm_div, Real.logb_pow]
        push_cast
        have hprod1 : 0 < z * (2 : ℝ) ^ (m - 1) := by positivity
        rw [Real.logb_mul (ne_of_gt hprod1) (ne_of_gt hfact_pos),
          Real.logb_mul (ne_of_gt hz_pos) (by positivity),
          Real.logb_pow, hlog2_2, mul_one]
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hm_sub]
        ring
      have hlog_fact_le : -Real.logb 2 (1 - eps / (2 : ℝ) ^ (m - 1)) ≤
          -Real.logb 2 (1 - eps / 2) := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hfactor_ge
        linarith
      have hC0_rew : twoModeC0 eps =
          γ + 2 - (1 / 2 : ℝ) * Real.logb 2 γ - Real.logb 2 (1 - eps / 2) := twoModeC0_eq_gamma eps
      -- Split on `beta m`: `[1/8, 1/4]`, `(1/4, 1/3]`, `(1/3, 1/2]`, or `> 1/2`
      by_cases hb_14 : beta m ≤ 1 / 4
      · -- Subcase (i): `beta m ∈ [1/8, 1/4]` -> `(m, shifted3, false)`
        refine ⟨⟨m, .shifted3, false⟩, Nat.succ_pos n0, rfl, ?_⟩
        have hphi : coordPhi ⟨m, .shifted3, false⟩ r_k lam eps = (m : ℝ) + 2 := by
          unfold coordPhi phiS3Floor
          have hne : m ≠ 0 := Nat.succ_ne_zero n0
          simp only [hne, ↓reduceIte]
          have : (1 / 8 : ℝ) ≤ lam * (r_k * ((2 : ℝ) ^ (m - 1) - eps)) ^ 2 := hn0_spec
          simp only [this, ↓reduceIte]
        rw [hphi, hC0_rew]
        have hlog_bm : Real.logb 2 (beta m / γ) ≤ -2 - Real.logb 2 γ := by
          rw [Real.logb_div (ne_of_gt hbm_pos) (ne_of_gt hγ_pos)]
          have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbm_pos hb_14
          have hq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
            have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
            rw [this, Real.logb_inv, Real.logb_pow, hlog2_2]; ring
          linarith
        linarith
      · by_cases hb_13 : beta m < 1 / 3
        · -- Subcase (ii): `beta m ∈ (1/4, 1/3)` -> `(m, unary, false)`
          refine ⟨⟨m, .unary, false⟩, Nat.succ_pos n0, rfl, ?_⟩
          have hphi : coordPhi ⟨m, .unary, false⟩ r_k lam eps =
              (m : ℝ) + (1 + 1 / (4 * beta m)) := by
            unfold coordPhi phiUnaryFloor
            have hne : m ≠ 0 := Nat.succ_ne_zero n0
            simp only [hne, ↓reduceIte]
            have h1 : ¬ (1 ≤ beta m) := by linarith
            have h2 : ¬ ((1 / 3 : ℝ) ≤ beta m) := by linarith
            show (m : ℝ) + (if 1 ≤ beta m then 1 else if (1 / 3 : ℝ) ≤ beta m then 2 - beta m
                else 1 + 1 / (4 * beta m)) = _
            simp only [h1, h2, ↓reduceIte]
          rw [hphi, hC0_rew]
          have hconc := inv_four_add_half_logb_le_zero (le_of_not_ge hb_14) (le_of_lt hb_13)
          rw [Real.logb_div (ne_of_gt hbm_pos) (ne_of_gt hγ_pos)] at hm_log_id
          linarith
        · by_cases hb_12 : beta m ≤ 1 / 2
          · -- Subcase (iii): `beta m ∈ [1/3, 1/2]` -> `(m, unary, false)`
            refine ⟨⟨m, .unary, false⟩, Nat.succ_pos n0, rfl, ?_⟩
            have hphi : coordPhi ⟨m, .unary, false⟩ r_k lam eps = (m : ℝ) + (2 - beta m) := by
              unfold coordPhi phiUnaryFloor
              have hne : m ≠ 0 := Nat.succ_ne_zero n0
              simp only [hne, ↓reduceIte]
              have h1 : ¬ (1 ≤ beta m) := by linarith
              have h2 : (1 / 3 : ℝ) ≤ beta m := le_of_not_gt hb_13
              show (m : ℝ) + (if 1 ≤ beta m then 1 else if (1 / 3 : ℝ) ≤ beta m then 2 - beta m
                  else 1 + 1 / (4 * beta m)) = _
              simp only [h1, h2, ↓reduceIte]
            rw [hphi, hC0_rew]
            have hlin := two_sub_beta_add_half_logb_le_one hbm_pos hb_12
            rw [Real.logb_div (ne_of_gt hbm_pos) (ne_of_gt hγ_pos)] at hm_log_id
            linarith
          · -- Subcase (iv): `beta m > 1/2` (tiny overshoot when `beta (m - 1) ∈ (1/9, 1/8)`):
            refine ⟨⟨n0, .shifted3, false⟩, hn0_pos, rfl, ?_⟩
            have hbm_gt' : (1 / 2 : ℝ) <
                ((13 / 18 : ℝ) / (c * s) ^ 2) * (r_k * ((2 : ℝ) ^ n0 - eps)) ^ 2 := by
              have hlt := lt_of_not_ge hb_12
              simpa only [beta, m, Nat.add_sub_cancel] using hlt
            exact twoMode_overshoot_bound hr hs hc heps0 heps hn0_pos hprev_lt hbm_gt'

/-- Clean rational upper bound on `twoModeC0` at `eps ≤ 1/64` (Tier-1 `P = 63` at `d = 80, ρ = 2^12`):
`twoModeC0 eps ≤ 107 / 36 ≈ 2.9722` (proven via `8 * 9^2 * 128^4 ≤ 26^2 * 127^4`). -/
theorem twoModeC0_le_at_one_64 {eps : ℝ} (heps : eps ≤ 1 / 64) :
    twoModeC0 eps ≤ 107 / 36 := by
  unfold twoModeC0
  have h1 : 127 / 128 ≤ 1 - eps / 2 := by linarith
  have hlog_eps : Real.logb 2 (127 / 128 : ℝ) ≤ Real.logb 2 (1 - eps / 2) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
  have hcomb : (1 / 2 : ℝ) * Real.logb 2 (9 / 26 : ℝ) - Real.logb 2 (127 / 128 : ℝ) ≤ -(3 / 4 : ℝ) := by
    have hsq : ((9 / 26 : ℝ) * (128 / 127 : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) ≤ (1 / 8 : ℝ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hsq
    have hlog8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    rw [hlog8, Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hlog
    have hinv : Real.logb 2 (128 / 127 : ℝ) = -Real.logb 2 (127 / 128 : ℝ) := by
      rw [← inv_div, Real.logb_inv]
    rw [hinv] at hlog
    push_cast at hlog
    linarith
  linarith

/-- Clean rational upper bound on `twoModeC0` at `eps ≤ 1/16`:
`twoModeC0 eps ≤ 379 / 126 < 3.008 < 3.01` (proven via `2^10 * 9^7 * 32^14 ≤ 26^7 * 31^14`). -/
theorem twoModeC0_le_at_one_16 {eps : ℝ} (heps : eps ≤ 1 / 16) :
    twoModeC0 eps ≤ 379 / 126 := by
  unfold twoModeC0
  have h1 : 31 / 32 ≤ 1 - eps / 2 := by linarith
  have hlog_eps : Real.logb 2 (31 / 32 : ℝ) ≤ Real.logb 2 (1 - eps / 2) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
  have hcomb : (1 / 2 : ℝ) * Real.logb 2 (9 / 26 : ℝ) - Real.logb 2 (31 / 32 : ℝ) ≤ -(5 / 7 : ℝ) := by
    have hpow7 : ((9 / 26 : ℝ) * (32 / 31 : ℝ) ^ (2 : ℕ)) ^ (7 : ℕ) ≤ (1 / 1024 : ℝ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow7
    have hlog10 : Real.logb 2 (1 / 1024 : ℝ) = -10 := by
      have : (1 / 1024 : ℝ) = ((2 : ℝ) ^ (10 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    rw [hlog10, Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hlog
    have hinv : Real.logb 2 (32 / 31 : ℝ) = -Real.logb 2 (31 / 32 : ℝ) := by
      rw [← inv_div, Real.logb_inv]
    rw [hinv] at hlog
    push_cast at hlog
    linarith
  linarith

/-- **Global Unconditional `heuristic-remover` Formula Theorem (2-Mode Pure-Shift Rice,
Adaptive Half-Shift, `γ = 13/18`, `κ = c / 2`):**
For ANY basis profile `r : Fin d → ℝ` (`r k > 0`), `s > 0`, `c > 0`, and `0 ≤ eps_mu ≤ 1/16`,
there exists a 2-Mode Adaptive-Half-Shift Rice configuration `ps : Fin d → RiceCoordParam` such
that for EVERY `w : Fin d → ℤ` in the Euclidean ball `gsNorm r mu w ≤ c * √d * s` with row
errors `≤ eps_mu`:
`totalBits ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / ((c/2) * s))) + (log₂ c + twoModeC0 eps_mu) * d`!
At `eps_mu ≤ 1/64`: `twoModeC0 eps_mu ≤ 107/36 ≈ 2.9722` (matching `@babai-opt`'s `2.9668`).
At `eps_mu ≤ 1/16`: `twoModeC0 eps_mu ≤ 379/126 < 3.008 < 3.01` (matching `@babai-opt`'s `3.0017`). -/
theorem exists_twoMode_ball_formula {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c eps_mu : ℝ} (hr : ∀ k, 0 < r k) (hs : 0 < s) (hc : 0 < c)
    (heps0 : 0 ≤ eps_mu) (heps : eps_mu ≤ 1 / 16) :
    ∃ ps : Fin d → RiceCoordParam,
      (∀ k, 1 ≤ (ps k).shift ∧ (ps k).centered = false) ∧
      ∀ w : Fin d → ℤ,
        gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s →
        (∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) →
        ((encodeVec2M ps (babaiEncodeQOff M P (fun k => (ps k).offset P) w)).length : ℝ) ≤
          Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
          (∑ k : Fin d, max 0 (Real.logb 2 (r k / ((c / 2) * s)))) +
          (Real.logb 2 c + twoModeC0 eps_mu) * (d : ℝ) := by
  have hchoose : ∀ k : Fin d, ∃ cp : RiceCoordParam, 1 ≤ cp.shift ∧ cp.centered = false ∧
      (13 / 18 : ℝ) + coordPhi cp (r k) ((13 / 18 : ℝ) / (c * s) ^ 2) eps_mu ≤
        max 0 (Real.logb 2 ((c / 2) * s / r k)) + Real.logb 2 2 + twoModeC0 eps_mu :=
    fun k => exists_twoMode_coordParam (hr k) hs hc heps0 heps
  choose ps hps_sh hps_cent hps_bound using hchoose
  refine ⟨ps, fun k => ⟨hps_sh k, hps_cent k⟩, ?_⟩
  intro w hR h_err
  have hlam_pos : 0 < (13 / 18 : ℝ) / (c * s) ^ 2 := by positivity
  have hvalid : ∀ k, (ps k).shift = 0 → (ps k).mode = .unary ∧ (ps k).centered = true := by
    intro k h0; have := hps_sh k; omega
  have hlag := encodeVec2M_length_le_lagrangian M hP r mu ps w hr hlam_pos heps0
    (by linarith) hvalid hR h_err
  have hlam_R2 : ((13 / 18 : ℝ) / (c * s) ^ 2) * (c * Real.sqrt (d : ℝ) * s) ^ 2 =
      (13 / 18 : ℝ) * (d : ℝ) := by
    have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hcs_ne : (c * s) ^ 2 ≠ 0 := by positivity
    calc ((13 / 18 : ℝ) / (c * s) ^ 2) * (c * Real.sqrt (d : ℝ) * s) ^ 2
        = ((13 / 18 : ℝ) / (c * s) ^ 2) * ((c * s) ^ 2 * (Real.sqrt (d : ℝ)) ^ 2) := by ring
      _ = ((13 / 18 : ℝ) / (c * s) ^ 2) * ((c * s) ^ 2 * (d : ℝ)) := by rw [hsq_d]
      _ = (13 / 18 : ℝ) * (d : ℝ) := by field_simp [hcs_ne]
  have hsum_d : (13 / 18 : ℝ) * (d : ℝ) +
        ∑ k : Fin d, coordPhi (ps k) (r k) ((13 / 18 : ℝ) / (c * s) ^ 2) eps_mu ≤
      (∑ k : Fin d, max 0 (Real.logb 2 ((c / 2) * s / r k))) +
        (Real.logb 2 2 + twoModeC0 eps_mu) * (d : ℝ) := by
    have h1 : (13 / 18 : ℝ) * (d : ℝ) = ∑ _ : Fin d, (13 / 18 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (Real.logb 2 2 + twoModeC0 eps_mu) * (d : ℝ) =
        ∑ _ : Fin d, (Real.logb 2 2 + twoModeC0 eps_mu) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hps_bound k]
  have hlog_id := sum_max_logb_eq r hr hs (by linarith : (0 : ℝ) < c / 2)
  have hlog_half : Real.logb 2 (c / 2) = Real.logb 2 c - Real.logb 2 2 :=
    Real.logb_div (ne_of_gt hc) (by norm_num)
  rw [hlog_half] at hlog_id
  rw [hlam_R2] at hlag
  linarith

end Compressor.Babai
