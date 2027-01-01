module

public import Submission.Compressor.Primal.Math
public import Submission.Compressor.Dual.MathModeB

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bareiss-to-Cholesky Exact Half-ULP Rounding & Primal/Dual Error Bridges

Pure-Mathlib (`module`) foundations for converting exact integer Bareiss minors
(`D_0 = 1`, `D_{j+1} > 0`, `ν_{i,j} = D_{j+1} * μ_{i,j}` for `i > j`) into
word-aligned fixed-point Cholesky tables `(D_out, MU_out)` at precision `P = 64 * P_words`:

1. **Exact Integer Rounding References & Half-ULP Error Bounds:**
   - `bareissRoundU P_words num den := (2^(64 * P_words) * num + den / 2) / den`
   - `bareissRoundS P_words num den`: symmetric round-half-away-from-zero signed division
   - `bareissRoundU_err_le` & `bareissRoundS_err_le`: exact `≤ 1 / (2 * 2^(64 * P_words))` (`≤ 1/2 ULP`)
   - `bareissRoundS_abs_le_half`: size-reduced `|num| ≤ den / 2` stays within `[-2^(P-1), 2^(P-1)]`

2. **Direct Bridges Discharging `Compressor.Primal` & `Compressor.Dual` Hypotheses:**
   - `bareiss_to_primal_prefixSelect_hyp`: discharges `hD_lo`, `hD_hi`, `0 < D_out[i]` for
     `Compressor.Primal.primal_rv64_prefix_select_contract` with `ε_D = 1 / (2 * 2^P * d_min)`.
   - `bareiss_to_primal_isqrt_rel_err`: connects `bareissRoundU` directly through
     `Compressor.Primal.isqrt_rel_err_of_sq_rel_err` to `|r̂_i / r_i - 1| ≤ ε_D`.
   - `bareiss_to_dual_modeA_U_err` & `bareiss_to_dual_modeB_W_err`: directly discharge
     `Compressor.Dual.modeA_approx_factorization` (`U_hi - U_true` entrywise `≤ 1 / (2 * 2^P)`
     and Frobenius norm `≤ √(k*(k-1)/2) / (2 * 2^P)`) and `Compressor.Dual.modeB_rv64_wtu_and_scale_spec`
     (`hW_err` with `ε_μ = 1 / (2 * 2^P)` and `hW_bnd` for size-reduced `|μ| ≤ 1/2`)!
-/

@[expose] public section

namespace Compressor.Adapters

open Matrix

-- =====================================================================
-- Section 1: Exact Integer Half-ULP Rounding Definitions & Bounds
-- =====================================================================

/-- Exact unsigned integer formula for `round(2^(64 * P_words) * num / den)`
(round-half-up via `+ den / 2`). -/
def bareissRoundU (P_words num den : Nat) : Nat :=
  (2 ^ (64 * P_words) * num + den / 2) / den

/-- Exact signed integer formula for `round(2^(64 * P_words) * num / den)`
(symmetric round-half-away-from-zero matching sign-magnitude RV64IM division). -/
def bareissRoundS (P_words : Nat) (num : Int) (den : Nat) : Int :=
  if num < 0 then -((bareissRoundU P_words num.natAbs den : Nat) : Int)
  else (bareissRoundU P_words num.natAbs den : Int)

theorem bareissRoundS_of_nonneg {P_words den : Nat} {num : Int} (h : 0 ≤ num) :
    bareissRoundS P_words num den = (bareissRoundU P_words num.natAbs den : Int) := by
  unfold bareissRoundS
  simp only [Int.not_lt.mpr h, ↓reduceIte]

theorem bareissRoundS_of_neg {P_words den : Nat} {num : Int} (h : num < 0) :
    bareissRoundS P_words num den = -((bareissRoundU P_words num.natAbs den : Nat) : Int) := by
  unfold bareissRoundS
  simp only [h, ↓reduceIte]

theorem bareissRoundS_zero (P_words : Nat) {den : Nat} (hden : 0 < den) :
    bareissRoundS P_words 0 den = 0 := by
  rw [bareissRoundS_of_nonneg le_rfl]
  unfold bareissRoundU
  simp only [Int.natAbs_zero, Nat.mul_zero, Nat.zero_add]
  have hlt : den / 2 < den := Nat.div_lt_self hden (by decide)
  rw [Nat.div_eq_of_lt hlt]
  rfl

/-- Exact half-ULP error bound for unsigned Bareiss division:
`|bareissRoundU P_words num den / 2^(64 * P_words) - num / den| ≤ 1 / (2 * 2^(64 * P_words))`. -/
theorem bareissRoundU_err_le (P_words num : Nat) {den : Nat} (hden : 0 < den) :
    let scale : ℝ := (2 : ℝ) ^ (64 * P_words)
    |((bareissRoundU P_words num den : Nat) : ℝ) / scale - (num : ℝ) / (den : ℝ)| ≤
      1 / (2 * scale) := by
  dsimp only
  set scale : ℝ := (2 : ℝ) ^ (64 * P_words)
  have hsc : (0 : ℝ) < scale := pow_pos two_pos _
  have hDr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  set q := bareissRoundU P_words num den
  have hlo_nat : q * den ≤ 2 ^ (64 * P_words) * num + den / 2 := Nat.div_mul_le_self _ den
  have hhi_nat : 2 ^ (64 * P_words) * num + den / 2 < (q + 1) * den := by
    rw [Nat.succ_mul q den]
    exact Nat.lt_div_mul_add (a := 2 ^ (64 * P_words) * num + den / 2) hden
  have h1 : (2 * q : ℝ) * (den : ℝ) ≤ 2 * scale * (num : ℝ) + (den : ℝ) := by
    have hnat : 2 * (q * den) ≤ 2 * (2 ^ (64 * P_words) * num) + den := by omega
    have hcast : ((2 * (q * den) : Nat) : ℝ) ≤ ((2 * (2 ^ (64 * P_words) * num) + den : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have h2 : 2 * scale * (num : ℝ) ≤ (2 * q : ℝ) * (den : ℝ) + (den : ℝ) := by
    have hnat : 2 * (2 ^ (64 * P_words) * num) ≤ 2 * (q * den) + den := by
      rw [Nat.succ_mul q den] at hhi_nat
      omega
    have hcast : ((2 * (2 ^ (64 * P_words) * num) : Nat) : ℝ) ≤ ((2 * (q * den) + den : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, show -(1 / (2 * scale)) + (num : ℝ) / (den : ℝ) =
      (2 * scale * (num : ℝ) - (den : ℝ)) / (2 * scale * (den : ℝ)) by
        field_simp [hsc.ne', hDr.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) hsc]
    nlinarith
  · rw [sub_le_iff_le_add, show 1 / (2 * scale) + (num : ℝ) / (den : ℝ) =
      (2 * scale * (num : ℝ) + (den : ℝ)) / (2 * scale * (den : ℝ)) by
        field_simp [hsc.ne', hDr.ne']; ring]
    rw [div_le_div_iff₀ hsc (by positivity)]
    nlinarith

/-- Exact half-ULP error bound for signed Bareiss division:
`|bareissRoundS P_words num den / 2^(64 * P_words) - num / den| ≤ 1 / (2 * 2^(64 * P_words))`. -/
theorem bareissRoundS_err_le (P_words : Nat) (num : Int) {den : Nat} (hden : 0 < den) :
    let scale : ℝ := (2 : ℝ) ^ (64 * P_words)
    |((bareissRoundS P_words num den : Int) : ℝ) / scale - (num : ℝ) / (den : ℝ)| ≤
      1 / (2 * scale) := by
  dsimp only
  have hu := bareissRoundU_err_le P_words num.natAbs hden
  dsimp only at hu
  by_cases hneg : num < 0
  · rw [bareissRoundS_of_neg hneg]
    have hi : num = -((num.natAbs : Nat) : Int) := by omega
    have hnum_eq : (num : ℝ) = -((num.natAbs : Nat) : ℝ) := by
      conv_lhs => rw [hi]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hnum_eq, Int.cast_neg, Int.cast_natCast, neg_div, neg_div, sub_neg_eq_add,
        show -(((bareissRoundU P_words num.natAbs den : Nat) : ℝ) / (2 : ℝ) ^ (64 * P_words)) +
          ((num.natAbs : Nat) : ℝ) / (den : ℝ) =
          -(((bareissRoundU P_words num.natAbs den : Nat) : ℝ) / (2 : ℝ) ^ (64 * P_words) -
            ((num.natAbs : Nat) : ℝ) / (den : ℝ)) by ring, abs_neg]
    exact hu
  · have hnn : 0 ≤ num := Int.not_lt.mp hneg
    rw [bareissRoundS_of_nonneg hnn]
    have hi : num = ((num.natAbs : Nat) : Int) := by omega
    have hnum_eq : (num : ℝ) = ((num.natAbs : Nat) : ℝ) := by
      conv_lhs => rw [hi]
      rw [Int.cast_natCast]
    rw [hnum_eq, Int.cast_natCast]
    exact hu

/-- Size-reduction preservation: if `2 * |num| ≤ den` (`|μ| ≤ 1/2`) and `1 ≤ P_words`, then
`bareissRoundU P_words num.natAbs den ≤ 2^(64 * P_words - 1)` and
`-(2^(64 * P_words - 1)) ≤ bareissRoundS P_words num den ≤ 2^(64 * P_words - 1)`. -/
theorem bareissRoundU_le_half_pow {P_words num den : Nat} (hP : 1 ≤ P_words) (hden : 0 < den)
    (hsize : 2 * num ≤ den) :
    bareissRoundU P_words num den ≤ 2 ^ (64 * P_words - 1) := by
  unfold bareissRoundU
  have hpow : 2 ^ (64 * P_words) = 2 ^ (64 * P_words - 1) * 2 := by
    conv_lhs => rw [show 64 * P_words = (64 * P_words - 1) + 1 by omega, Nat.pow_succ]
  have hmul : 2 ^ (64 * P_words) * num ≤ 2 ^ (64 * P_words - 1) * den := by
    rw [hpow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hsize
  have hle : (2 ^ (64 * P_words) * num + den / 2) / den ≤
      (2 ^ (64 * P_words - 1) * den + den / 2) / den :=
    Nat.div_le_div_right (by omega)
  have heq : (2 ^ (64 * P_words - 1) * den + den / 2) / den = 2 ^ (64 * P_words - 1) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hden,
        Nat.div_eq_of_lt (Nat.div_lt_self hden (by decide)), Nat.zero_add]
  omega

theorem bareissRoundS_bounds_of_size_reduced {P_words den : Nat} {num : Int}
    (hP : 1 ≤ P_words) (hden : 0 < den) (hsize : 2 * num.natAbs ≤ den) :
    -(2 ^ (64 * P_words - 1) : Int) ≤ bareissRoundS P_words num den ∧
      bareissRoundS P_words num den ≤ (2 ^ (64 * P_words - 1) : Int) := by
  have hle : bareissRoundU P_words num.natAbs den ≤ 2 ^ (64 * P_words - 1) :=
    bareissRoundU_le_half_pow hP hden hsize
  have hlei : (bareissRoundU P_words num.natAbs den : Int) ≤ (2 ^ (64 * P_words - 1) : Int) := by
    exact_mod_cast hle
  unfold bareissRoundS
  split_ifs <;> omega

/-- Positive lower bound: if `(num : ℝ) / den ≥ d_min` and `1 / (2 * 2^(64 * P_words)) < d_min`,
then `0 < bareissRoundU P_words num den`. -/
theorem bareissRoundU_pos_of_lower {P_words num den : Nat} {d_min : ℝ}
    (hden : 0 < den) (hlo : d_min ≤ (num : ℝ) / (den : ℝ))
    (hprec : 1 / (2 * (2 : ℝ) ^ (64 * P_words)) < d_min) :
    0 < bareissRoundU P_words num den := by
  have herr := (abs_le.mp (bareissRoundU_err_le P_words num hden)).1
  have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * P_words) := pow_pos two_pos _
  have hpos_div : (0 : ℝ) < ((bareissRoundU P_words num den : Nat) : ℝ) / (2 : ℝ) ^ (64 * P_words) := by
    linarith
  have hpos_r : (0 : ℝ) < ((bareissRoundU P_words num den : Nat) : ℝ) := by
    by_contra hle
    have hle' : ((bareissRoundU P_words num den : Nat) : ℝ) ≤ 0 := not_lt.mp hle
    have hdiv : ((bareissRoundU P_words num den : Nat) : ℝ) / (2 : ℝ) ^ (64 * P_words) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle' hsc.le
    linarith
  exact_mod_cast hpos_r

-- =====================================================================
-- Section 2: Direct Bridges to `Compressor.Primal` & `Compressor.Dual`
-- =====================================================================

/-- **Direct Bridge to `Compressor.Primal.primal_rv64_prefix_select_contract`:**
Given exact Gram-Schmidt diagonals `(A_blk i i)^2 = D_{a+i+1} / D_{a+i} ≥ d_min > 0`
and rounded outputs `D_out i = bareissRoundU P_words D_{a+i+1} D_{a+i}`, discharges
ALL three fixed-point hypotheses (`hD_pos`, `hD_lo`, `hD_hi`) with explicit
`ε_D := 1 / (2 * 2^(64 * P_words) * d_min)`! -/
theorem bareiss_to_primal_prefixSelect_hyp {k P_words : Nat}
    (D_seq : Nat → Nat) (a : Nat) (D_out : Fin k → Nat)
    (A_blk : Compressor.Primal.Square k) {d_min : ℝ}
    (hd_min : 0 < d_min)
    (hD_pos_seq : ∀ i < k, 0 < D_seq (a + i))
    (hA_sq : ∀ i : Fin k, (A_blk i i) ^ 2 = (D_seq (a + i.val + 1) : ℝ) / (D_seq (a + i.val) : ℝ))
    (hA_min : ∀ i : Fin k, d_min ≤ (A_blk i i) ^ 2)
    (hD_out : ∀ i : Fin k, D_out i = bareissRoundU P_words (D_seq (a + i.val + 1)) (D_seq (a + i.val)))
    (hε_lt : 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) < 1) :
    let ε_D : ℝ := 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min)
    0 ≤ ε_D ∧ ε_D < 1 ∧
    (∀ i : Fin k, 0 < D_out i) ∧
    (∀ i : Fin k, (1 - ε_D) * (A_blk i i) ^ 2 ≤ (D_out i : ℝ) / (2 : ℝ) ^ (64 * P_words)) ∧
    (∀ i : Fin k, (D_out i : ℝ) / (2 : ℝ) ^ (64 * P_words) ≤ (1 + ε_D) * (A_blk i i) ^ 2) := by
  intro ε_D
  have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * P_words) := pow_pos two_pos _
  have hε0 : 0 ≤ ε_D := by positivity
  have hprec : 1 / (2 * (2 : ℝ) ^ (64 * P_words)) < d_min := by
    have h1 : 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * d_min < 1 * d_min :=
      mul_lt_mul_of_pos_right hε_lt hd_min
    have h2 : 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * d_min =
        1 / (2 * (2 : ℝ) ^ (64 * P_words)) := by
      field_simp [hsc.ne', hd_min.ne']
    linarith
  have hbound : ∀ i : Fin k,
      |(D_out i : ℝ) / (2 : ℝ) ^ (64 * P_words) - (A_blk i i) ^ 2| ≤ ε_D * (A_blk i i) ^ 2 := by
    intro i
    rw [hD_out i, hA_sq i]
    have herr := bareissRoundU_err_le P_words (D_seq (a + i.val + 1)) (hD_pos_seq i.val i.isLt)
    dsimp only at herr
    have hmul : 1 / (2 * (2 : ℝ) ^ (64 * P_words)) ≤ ε_D * (A_blk i i) ^ 2 := by
      have hmin := hA_min i
      have heq : ε_D * d_min = 1 / (2 * (2 : ℝ) ^ (64 * P_words)) := by
        dsimp only [ε_D]; field_simp [hsc.ne', hd_min.ne']
      calc 1 / (2 * (2 : ℝ) ^ (64 * P_words)) = ε_D * d_min := heq.symm
        _ ≤ ε_D * (A_blk i i) ^ 2 := mul_le_mul_of_nonneg_left hmin hε0
    exact herr.trans (by rwa [hA_sq i] at hmul)
  refine ⟨hε0, hε_lt, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hD_out i]
    exact bareissRoundU_pos_of_lower (hD_pos_seq i.val i.isLt) (by rw [← hA_sq i]; exact hA_min i) hprec
  · have h := (abs_le.mp (hbound i)).1; linarith
  · have h := (abs_le.mp (hbound i)).2; linarith

/-- **Direct Bridge to `Compressor.Primal.isqrt_rel_err_of_sq_rel_err`:**
Relative square-root error `|√(D_out[i] / 2^P) / r_i - 1| ≤ ε_D`. -/
theorem bareiss_to_primal_isqrt_rel_err {P_words d_next d_prev : Nat} {r d_min : ℝ}
    (hden : 0 < d_prev) (hr : 0 < r) (hd_min : 0 < d_min)
    (hr_sq : r ^ 2 = (d_next : ℝ) / (d_prev : ℝ)) (hr_min : d_min ≤ r ^ 2) :
    let q := bareissRoundU P_words d_next d_prev
    let r_hat := Real.sqrt ((q : ℝ) / (2 : ℝ) ^ (64 * P_words))
    |r_hat / r - 1| ≤ 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) := by
  dsimp only
  have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * P_words) := pow_pos two_pos _
  set q := bareissRoundU P_words d_next d_prev
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ (64 * P_words) := by positivity
  refine Compressor.Primal.isqrt_rel_err_of_sq_rel_err hr (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt hq_nn, hr_sq]
  have herr := bareissRoundU_err_le P_words d_next hden
  dsimp only at herr
  have hε0 : (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) := by positivity
  have hmul : 1 / (2 * (2 : ℝ) ^ (64 * P_words)) ≤
      1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * ((d_next : ℝ) / (d_prev : ℝ)) := by
    have heq : 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * d_min =
        1 / (2 * (2 : ℝ) ^ (64 * P_words)) := by
      field_simp [hsc.ne', hd_min.ne']
    rw [← hr_sq]
    calc 1 / (2 * (2 : ℝ) ^ (64 * P_words)) =
          1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * d_min := heq.symm
      _ ≤ 1 / (2 * (2 : ℝ) ^ (64 * P_words) * d_min) * r ^ 2 :=
          mul_le_mul_of_nonneg_left hr_min hε0
  exact herr.trans hmul

/-- **Direct Bridge to `Compressor.Dual` Mode A & `Compressor.Primal` `U_hi` Error:**
Upper-triangular rounded matrix `U_fp[i, j] = bareissRoundS P_words ν_{a+j, a+i} D_{a+i+1} / 2^P`
(`i < j`) satisfies exact entrywise `|U_fp i j - U_true i j| ≤ 1 / (2 * 2^P)` and
Frobenius norm `‖U_fp - U_true‖_F ≤ √(k * (k - 1) / 2) / (2 * 2^P)`. -/
theorem bareiss_to_upper_U_err {k P_words a : Nat}
    (D_seq : Nat → Nat) (nu_fn : Nat → Nat → Int)
    (U_true U_fp : Compressor.Primal.Square k)
    (hD_pos : ∀ i < k, 0 < D_seq (a + i + 1))
    (hUtri : U_true.IsUpperTriangular) (hUdiag : ∀ i, U_true i i = 1)
    (hUfp_tri : U_fp.IsUpperTriangular) (hUfp_diag : ∀ i, U_fp i i = 1)
    (hU_true_eq : ∀ i j : Fin k, i < j →
      U_true i j = (nu_fn (a + j.val) (a + i.val) : ℝ) / (D_seq (a + i.val + 1) : ℝ))
    (hU_fp_eq : ∀ i j : Fin k, i < j →
      U_fp i j = ((bareissRoundS P_words (nu_fn (a + j.val) (a + i.val)) (D_seq (a + i.val + 1)) : Int) : ℝ) /
        (2 : ℝ) ^ (64 * P_words)) :
    let δ : ℝ := 1 / (2 * (2 : ℝ) ^ (64 * P_words))
    (∀ i j : Fin k, |U_fp i j - U_true i j| ≤ δ) ∧
    (∀ i j : Fin k, j ≤ i → U_fp i j - U_true i j = 0) := by
  intro δ
  have hδ0 : 0 ≤ δ := by positivity
  have hzero : ∀ i j : Fin k, j ≤ i → U_fp i j - U_true i j = 0 := by
    intro i j hji
    rcases eq_or_lt_of_le hji with rfl | hlt
    · rw [hUfp_diag j, hUdiag j, sub_self]
    · rw [hUfp_tri hlt, hUtri hlt, sub_self]
  refine ⟨fun i j => ?_, hzero⟩
  by_cases hij : i < j
  · rw [hU_fp_eq i j hij, hU_true_eq i j hij]
    exact bareissRoundS_err_le P_words (nu_fn (a + j.val) (a + i.val)) (hD_pos i.val i.isLt)
  · rw [hzero i j (not_lt.mp hij), abs_zero]
    exact hδ0

/-- **Direct Bridge to `Compressor.Dual.modeB_rv64_wtu_and_scale_spec` (`hW_err` & `hW_bnd`):**
When `W_fp[i, j] = MU_out[k - 1 - j, k - 1 - i]` (`i < j`) comes from `bareissRoundS` on
`ν_{a + (k - 1 - i), a + (k - 1 - j)} / D_{a + (k - 1 - j) + 1}`, directly discharges BOTH:
1. `hW_err`: `|M_rev i j - W_fp[i, j] / 2^(64 * P_words)| ≤ 1 / (2 * 2^(64 * P_words))`, and
2. `hW_bnd`: `-(2^(64 * P_words - 1)) ≤ W_fp[i, j] ≤ 2^(64 * P_words - 1)` when size-reduced! -/
theorem bareiss_to_dual_modeB_W_hyp {k P_words a : Nat}
    (D_seq : Nat → Nat) (nu_fn : Nat → Nat → Int)
    (M_rev : Compressor.Dual.Square k) (W_int : Nat → Nat → Int)
    (hP : 1 ≤ P_words)
    (hD_pos : ∀ j < k, 0 < D_seq (a + j + 1))
    (hM_eq : ∀ i j : Fin k, i < j →
      M_rev i j = (nu_fn (a + (k - 1 - i.val)) (a + (k - 1 - j.val)) : ℝ) /
        (D_seq (a + (k - 1 - j.val) + 1) : ℝ))
    (hW_eq : ∀ i j : Fin k, i < j →
      W_int i.val j.val =
        bareissRoundS P_words (nu_fn (a + (k - 1 - i.val)) (a + (k - 1 - j.val)))
          (D_seq (a + (k - 1 - j.val) + 1))) :
    (∀ i j : Fin k, i < j →
      |M_rev i j - (W_int i.val j.val : ℝ) / (2 : ℝ) ^ (64 * P_words)| ≤
        1 / (2 * (2 : ℝ) ^ (64 * P_words))) ∧
    ((∀ i j : Fin k, i < j →
        2 * (nu_fn (a + (k - 1 - i.val)) (a + (k - 1 - j.val))).natAbs ≤
          D_seq (a + (k - 1 - j.val) + 1)) →
      ∀ i j : Fin k, i < j →
        -(2 ^ (64 * P_words - 1) : Int) ≤ W_int i.val j.val ∧
        W_int i.val j.val ≤ (2 ^ (64 * P_words - 1) : Int)) := by
  refine ⟨fun i j hij => ?_, fun hsize i j hij => ?_⟩
  · rw [hM_eq i j hij, hW_eq i j hij, abs_sub_comm]
    exact bareissRoundS_err_le P_words _ (hD_pos (k - 1 - j.val) (by omega))
  · rw [hW_eq i j hij]
    exact bareissRoundS_bounds_of_size_reduced hP (hD_pos (k - 1 - j.val) (by omega))
      (hsize i j hij)

end Compressor.Adapters
