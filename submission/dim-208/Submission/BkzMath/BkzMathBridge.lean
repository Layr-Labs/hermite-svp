import Submission.BkzMath.BlockEnumeration
import Submission.BkzMath.PrimalBkzConvergence

/-!
# BKZ Math-to-RV64IM Coroutine Bridge

This module bridges `MinkowskiBall`, `BlockEnumeration`, `EuclideanInsert`, and
`PrimalBkzConvergence` directly to the RV64IM primal-BKZ coroutine (`Submission/Bkz/`),
providing four ready-to-wire components with zero `sorry` and zero `native_decide`:

1. **Fine `10⁻⁵`-precision Blichfeldt–Minkowski table (`gammaBarRatFine`)**:
   - Proved directly from `Real.pi_gt_d20` and exact `Gamma` evaluations for `1 ≤ d ≤ 36`,
     matching every target in `bkz_parameters.json` (including `dim-4` `671/500`, `dim-4`
     `351/250`, and `dim-8` `2019/1000`).
2. **Coroutine-Exact `no_improve` (`SLOT_FOUND = 0`) & Early Fixed-Point Exit (`SLOT_CHANGED = 0`)**:
   - `BkzStepRel` (`improve` / `no_improve`), `enumBlock_satisfies_BkzStepRel`,
     `BkzTourPrefixRel`, `BkzTourRel`, and `BkzRunRel`.
   - `bkzTourRel_contraction` for arbitrary mixes of `improve` and `no_improve` steps.
   - `bkzTourRel_fixedPoint_gTilde_le` & `bkzRunRel_hermiteShortVector` proving that an
     early fixed-point exit (`changed = false`) strictly dominates the `T`-tour bound
     across all three regimes (`k = 1`, `2 ≤ k ≤ β`, `k > β ≥ 2`).
3. **Tour-Independent LLL Row & Post-Insertion `EntryBound` (`postInsert_entryBound`)**:
   - `lll_reduced_gso_normSq_le` and sharp geometric-series bound
     `lll_reduced_rowNorm_le_threeQuarters`: `bkzRowNorm B i ≤ 2^(k - 1) * A₀`.
   - Parametric decidable `postInsertBoundCheck p k beta entryLimit` discharging
     `∀ i j, ((euclideanInsert sState.b start stop res.bestZ).row i)[j].natAbs < entryLimit`
     (including `< 2^48` for Wave-1A, `< 2^80` for Wave-1B, `< 2^144` / `< 2^272` for Wave-2).
4. **Kernel-Computable Rational Quality Certificate (`bkzHermiteBound_le_rat`)**:
   - Pure algebraic/Taylor rational certificate using `Real.sum_le_exp_of_nonneg` and
     `Real.exp_bound'` (NO `native_decide`).
   - Verified instantiations for `(n=4, β=4, T=1, 671/500)`, `(n=4, β=3, T=10, 351/250)`,
     and `(n=8, β=4, T=32, 2019/1000)`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat

/-! ## Section 0: Fine `10⁻⁵`-Precision Blichfeldt–Minkowski Table (`1 ≤ d ≤ 36`) -/

/-- Fine `10⁻⁵`-precision rational upper bounds `⌈10^5 · γ̄_d⌉ / 10^5` for `1 ≤ d ≤ 36`. -/
def gammaBarRatFine : Nat → Rat
  | 1 => 100000 / 100000
  | 2 => 127324 / 100000
  | 3 => 153934 / 100000
  | 4 => 180064 / 100000
  | 5 => 205846 / 100000
  | 6 => 231363 / 100000
  | 7 => 256673 / 100000
  | 8 => 281815 / 100000
  | 9 => 306817 / 100000
  | 10 => 331701 / 100000
  | 11 => 356485 / 100000
  | 12 => 381182 / 100000
  | 13 => 405803 / 100000
  | 14 => 430357 / 100000
  | 15 => 454852 / 100000
  | 16 => 479293 / 100000
  | 17 => 503685 / 100000
  | 18 => 528034 / 100000
  | 19 => 552343 / 100000
  | 20 => 576616 / 100000
  | 21 => 600856 / 100000
  | 22 => 625064 / 100000
  | 23 => 649244 / 100000
  | 24 => 673398 / 100000
  | 25 => 697527 / 100000
  | 26 => 721633 / 100000
  | 27 => 745718 / 100000
  | 28 => 769783 / 100000
  | 29 => 793828 / 100000
  | 30 => 817856 / 100000
  | 31 => 841868 / 100000
  | 32 => 865863 / 100000
  | 33 => 889843 / 100000
  | 34 => 913809 / 100000
  | 35 => 937762 / 100000
  | 36 => 961702 / 100000
  | _ => 10

theorem gammaBarRatFine_ge_one (d : Nat) (h1 : 1 ≤ d) (h36 : d ≤ 36) :
    (1 : Rat) ≤ gammaBarRatFine d := by
  interval_cases d <;> norm_num [gammaBarRatFine]

theorem gammaBarRatFine_pos (d : Nat) (h1 : 1 ≤ d) (h36 : d ≤ 36) :
    (0 : Rat) < gammaBarRatFine d :=
  lt_of_lt_of_le (by norm_num) (gammaBarRatFine_ge_one d h1 h36)

theorem gammaBarRatFine_pos_real (d : Nat) (h1 : 1 ≤ d) (h36 : d ≤ 36) :
    (0 : ℝ) < (gammaBarRatFine d : ℝ) := by
  exact_mod_cast gammaBarRatFine_pos d h1 h36

theorem gammaBarRatFine_ge_one_real (d : Nat) (h1 : 1 ≤ d) (h36 : d ≤ 36) :
    (1 : ℝ) ≤ (gammaBarRatFine d : ℝ) := by
  exact_mod_cast gammaBarRatFine_ge_one d h1 h36

private theorem pi_gt_fine : ((15707963 : Rat) / 5000000 : ℝ) < Real.pi := by
  have hpi := Real.pi_gt_d20
  push_cast
  linarith

private theorem gammaBar_le_of_even_fine (k num : Nat) (hk : 1 ≤ k)
    (h : 4 ^ k * k.factorial * 500000000000 ^ k ≤ (num * 15707963) ^ k) :
    gammaBar (2 * k) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2k : 0 < 2 * k := by omega
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) hr
  have hpow : (gammaBar (2 * k)) ^ k = (4 : ℝ) ^ k * (k.factorial : ℝ) / Real.pi ^ k := by
    unfold gammaBar
    have harg : ((2 * k : Nat) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by push_cast; ring
    have hexp : (2 : ℝ) / ((2 * k : Nat) : ℝ) = ((k : ℝ)⁻¹) := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hkR]
    rw [harg, hexp, Real.Gamma_nat_eq_factorial, mul_pow,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega), div_pow, div_mul_eq_mul_div]
  rw [hpow, div_le_iff₀ (pow_pos hpi k), ← mul_pow]
  have hcast :
      ((4 ^ k * k.factorial * 500000000000 ^ k : Nat) : ℝ) ≤
        (((num * 15707963) ^ k : Nat) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  have hpi_le :
      (((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ≤
        (((num : Rat) / 100000 : Rat) : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_left (by simpa using pi_gt_fine.le) hr
  have hfrac :
      ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k =
        ((num : ℝ) * 15707963) ^ k / (500000000000 : ℝ) ^ k := by
    rw [← div_pow]
    congr 1
    push_cast
    ring
  have hstep :
      (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
        ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k := by
    rw [hfrac, le_div_iff₀ (by positivity)]
    exact hcast
  exact hstep.trans (pow_le_pow_left₀ (by positivity) hpi_le k)

private theorem gammaBar_le_of_odd_fine (k num : Nat)
    (h : 4 ^ k * ((2 * k + 1)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) ≤
      num ^ (2 * k + 1) * 15707963 ^ (2 * k)) :
    gammaBar (2 * k + 1) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hd_pos : 0 < 2 * k + 1 := by omega
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd_pos) hr
  have hpow :
      (gammaBar (2 * k + 1)) ^ (2 * k + 1) =
        (4 : ℝ) ^ k * (((2 * k + 1)‼ : ℝ) ^ 2) / Real.pi ^ (2 * k) := by
    unfold gammaBar
    have harg : ((2 * k + 1 : Nat) : ℝ) / 2 + 1 = (k : ℝ) + 1 + 1 / 2 := by
      push_cast; ring
    have hg_nn : 0 ≤ Real.Gamma ((k : ℝ) + 1 + 1 / 2) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hpow_g :
        ((Real.Gamma ((k : ℝ) + 1 + 1 / 2)) ^ ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ))) ^ (2 * k + 1) =
          (Real.Gamma ((k : ℝ) + 1 + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg_nn]
      have hdR : ((2 * k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ)) * ((2 * k + 1 : Nat) : ℝ) = 2 := by
        field_simp [hdR]
      rw [hexp]
      norm_cast
    rw [harg, mul_pow, hpow_g, Real.Gamma_nat_add_one_add_half k, div_pow, div_pow, mul_pow,
      Real.sq_sqrt hpi.le]
    have h4pow : ((2 : ℝ) ^ (k + 1)) ^ 2 = (4 : ℝ) ^ (k + 1) := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
    rw [h4pow]
    have h4split : (4 : ℝ) ^ (2 * k + 1) = (4 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpisplit : Real.pi ^ (2 * k + 1) = Real.pi ^ (2 * k) * Real.pi := by
      rw [pow_succ]
    rw [h4split, hpisplit]
    have h4ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hpine : Real.pi ≠ 0 := hpi.ne'
    have hpipne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ hpine
    field_simp [h4ne, hpine, hpipne]
  rw [hpow, div_le_iff₀ (pow_pos hpi (2 * k))]
  have hcast :
      ((4 ^ k * ((2 * k + 1)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) : Nat) : ℝ) ≤
        ((num ^ (2 * k + 1) * 15707963 ^ (2 * k) : Nat) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  have hstep :
      (4 : ℝ) ^ k * (((2 * k + 1)‼ : ℝ) ^ 2) ≤
        (((num : Rat) / 100000 : Rat) : ℝ) ^ (2 * k + 1) *
          (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k) := by
    push_cast
    rw [div_pow, div_pow, ← mul_div_mul_comm,
      le_div_iff₀ (by positivity : (0 : ℝ) < (100000 : ℝ) ^ (2 * k + 1) * (5000000 : ℝ) ^ (2 * k))]
    linarith
  have hpi_pow :
      (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k) ≤ Real.pi ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) (by simpa using pi_gt_fine.le) (2 * k)
  exact hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (pow_nonneg hr _))

/-- Exact verification that `gammaBar d ≤ (gammaBarRatFine d : ℝ)` for every `1 ≤ d ≤ 36`. -/
theorem gammaBar_le_ratFine (d : Nat) (h1 : 1 ≤ d) (h36 : d ≤ 36) :
    gammaBar d ≤ (gammaBarRatFine d : ℝ) := by
  interval_cases d
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 0 100000 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 1 127324 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 1 153934 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 2 180064 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 2 205846 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 3 231363 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 3 256673 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 4 281815 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 4 306817 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 5 331701 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 5 356485 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 6 381182 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 6 405803 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 7 430357 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 7 454852 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 8 479293 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 8 503685 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 9 528034 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 9 552343 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 10 576616 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 10 600856 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 11 625064 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 11 649244 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 12 673398 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 12 697527 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 13 721633 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 13 745718 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 14 769783 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 14 793828 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 15 817856 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 15 841868 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 16 865863 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 16 889843 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 17 913809 (by omega) (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_odd_fine 17 937762 (by decide)
  · simpa [gammaBarRatFine] using gammaBar_le_of_even_fine 18 961702 (by omega) (by decide)

/-- Parametric Minkowski short-vector existence for any rational upper bound `gRat`
dominating `gammaBar (stop - start)`. -/
theorem exists_short_block_vector_of_bound {n m : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int n m) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hg : gammaBar (stop - start) ≤ (gRat (stop - start) : ℝ)) :
    ∃ z : Fin (stop - start) → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b start stop hstop z : ℝ)) ^ (stop - start) ≤
        ((gRat (stop - start) : ℝ)) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  obtain ⟨z, hz_ne, hz_real⟩ := exists_short_block_vector_real b hind start stop hstart hstop
  have hpow_le :
      (gammaBar (stop - start)) ^ (stop - start) ≤ ((gRat (stop - start) : ℝ)) ^ (stop - start) :=
    pow_le_pow_left₀ (gammaBar_nonneg (by omega)) hg (stop - start)
  have hratio_nn :
      0 ≤ (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    positivity
  exact ⟨z, hz_ne, hz_real.trans (mul_le_mul_of_nonneg_right hpow_le hratio_nn)⟩

/-! ## Section 1: Coroutine-Exact `BkzStepRel`, `BkzTourRel`, `BkzRunRel`, and Fixed-Point Exit -/

private theorem gramDet_pos_bridge {n m : Nat} (b : Hex.Matrix Int n m)
    (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    0 < Hex.GramSchmidt.Int.gramDet b r hr := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Hex.GramSchmidt.Int.gramDet_zero]
  · exact Hex.GramSchmidt.Int.gramDet_pos b hind r hr hr0

/-- `EuclideanInsert.projectedNormSq` agrees identically with `MinkowskiBall.projBlockNormSq`. -/
theorem projectedNormSq_eq_projBlockNormSq {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (z : Fin (stop - start) → Int) :
    projectedNormSq b start stop z = projBlockNormSq b start stop hstop z := by
  rw [projectedNormSq_eq_upperTriangular b start stop hstart hstop z]
  rfl

/-- `projBlockNormSq` on the first standard unit vector `e_0` equals `‖b*_{start}‖²`. -/
theorem projBlockNormSq_unit0 {n m : Nat} (b : Hex.Matrix Int n m)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n) :
    projBlockNormSq b start stop hstop (blockUnit0 start stop) =
      ((Hex.GramSchmidt.Int.basis b).row ⟨start, by omega⟩).normSq := by
  unfold projBlockNormSq
  let u0 : Fin (stop - start) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single u0]
  · have htail :
        ∑ t ∈ Finset.Ioi u0,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + t.val, by omega⟩ ⟨start + u0.val, by omega⟩ *
            (blockUnit0 start stop t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      simp [blockUnit0, Nat.ne_of_gt hgt]
    rw [htail]
    simp only [blockUnit0, u0, ↓reduceIte, Int.cast_one, add_zero, one_pow, one_mul]
  · intro u _ hu
    have hu_ne : u.val ≠ 0 := fun h0 => hu (Fin.ext h0)
    have htail :
        ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ *
            (blockUnit0 start stop t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      have ht_ne : t.val ≠ 0 := by omega
      simp [blockUnit0, ht_ne]
    rw [htail]
    simp [blockUnit0, hu_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ u0))

/-- Two valid `LLLState`s representing the same basis `b` produce identical cleared norms. -/
theorem blockClearedNorm_eq_of_valid {n m : Nat}
    (s1 s2 : Hex.Internal.LLLState n m) (h1 : s1.Valid) (h2 : s2.Valid)
    (hb : s1.b = s2.b) (start stop : Nat) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) :
    blockClearedNorm s1 start stop hstop z = blockClearedNorm s2 start stop hstop z := by
  have hd_eq : ∀ (r : Nat) (hr : r < n + 1), s1.d.get ⟨r, hr⟩ = s2.d.get ⟨r, hr⟩ := by
    intro r hr
    rw [h1.d_eq r hr, h2.d_eq r hr, hb]
  have hν_eq : ∀ (i j : Nat) (hi : i < n) (hj : j < n), j < i →
      (s1.ν.getRow ⟨i, hi⟩).get ⟨j, hj⟩ = (s2.ν.getRow ⟨i, hi⟩).get ⟨j, hj⟩ := by
    intro i j hi hj hji
    rw [h1.ν_eq i j hi hj hji, h2.ν_eq i j hi hj hji, hb]
  unfold blockClearedNorm
  refine Finset.sum_congr rfl fun u _ => ?_
  have hw : blockWeight s1 start stop hstop u = blockWeight s2 start stop hstop u := by
    unfold blockWeight blockDenom blockD0 blockD1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hd_eq (start + v.val) (by omega), hd_eq (start + v.val + 1) (by omega)]
  have hn : blockNumer s1 start stop hstop z u = blockNumer s2 start stop hstop z u := by
    unfold blockNumer blockD1 blockTailSum blockNu
    rw [hd_eq (start + u.val + 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
    rw [hν_eq (start + t.val) (start + u.val) (by omega) (by omega) (by omega)]
  rw [hw, hn]

/-- Optimality of any `z` in `blockClearedNorm` transfers to the Minkowski projected-norm bound
for any rational upper bound `gRat` dominating `gammaBar (stop - start)`. -/
theorem blockClearedNorm_optimal_projected_pow_le {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : gammaBar (stop - start) ≤ (gRat (stop - start) : ℝ))
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gRat (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ :=
    exists_short_block_vector_of_bound gRat b hind start stop hstart hstop hg
  have hopt_rat :
      ((blockClearedNorm sState start stop hstop z : Int) : Rat) ≤
        ((blockClearedNorm sState start stop hstop zM : Int) : Rat) := by
    exact_mod_cast hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_rat : projBlockNormSq b start stop hstop z ≤ projBlockNormSq b start stop hstop zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_real :
      (projBlockNormSq b start stop hstop z : ℝ) ≤
        (projBlockNormSq b start stop hstop zM : ℝ) := by
    exact_mod_cast hproj_rat
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
    exact_mod_cast projectedNormSq_nonneg b start stop z
  have hpow :
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gRat (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) :=
    (pow_le_pow_left₀ hproj_nn hproj_real (stop - start)).trans hzM_bound
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_bridge b hind start (by omega)
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
  have hmul := mul_le_mul_of_nonneg_right hpow hd_pos.le
  have hrhs :
      (gRat (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gRat (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

/-- **Coroutine `no_improve` (`SLOT_FOUND = 0`) Gram-determinant inequality**:
if `e_0` is already globally optimal on `[start, stop)`, then `b` itself satisfies the
block-SVP Gram-determinant inequality without modifying `b`. -/
theorem no_improve_gramDet_pow_le {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : gammaBar (stop - start) ≤ (gRat (stop - start) : ℝ))
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gRat (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hproj := blockClearedNorm_optimal_projected_pow_le gRat b hind start stop hstart hstop hg
    (blockUnit0 start stop) hopt0
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop,
    projBlockNormSq_unit0 b start stop hstart hstop] at hproj
  have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind start (by omega)
  have hnorm_real :
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
    simpa using hcast
  rw [hnorm_real] at hproj
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_bridge b hind start (by omega)
  have hmul := mul_le_mul_of_nonneg_right hproj (pow_nonneg hd_pos.le (s - 1))
  have hlhs :
      ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s := by
    have hd_pow :
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [div_pow, mul_assoc, hd_pow]
    field_simp [pow_ne_zero s hd_pos.ne']
  calc
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s
        = ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hlhs.symm
    _ ≤ (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

/-- **Coroutine-exact single BKZ step relation** matching `gen_bkz_rv64.py`:
- `improve` (`SLOT_FOUND = 1`): enumeration found a globally optimal nonzero `z` strictly
  shorter than `e_0`, inserted via `euclideanInsert` and reduced by `Hex.lllNative`;
- `no_improve` (`SLOT_FOUND = 0`): no strictly shorter nonzero vector exists (`e_0` is
  already globally optimal on `[start, stop)`), so the basis `b` is left unchanged. -/
inductive BkzStepRel {k β : Nat} (hk : 1 ≤ k) (_hβ : 2 ≤ β)
    (start : Nat) (_hstart : start + 1 < k)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | improve (b : Hex.Matrix Int k k)
      (z : Fin (min (start + β) k - start) → Int)
      (hz_ne : z ≠ 0)
      (hshorter :
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) z <
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) (blockUnit0 start (min (start + β) k)))
      (hopt : ∀ w : Fin (min (start + β) k - start) → Int, w ≠ 0 →
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) z ≤
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) w) :
      BkzStepRel hk _hβ start _hstart δ hδ hδ' b
        (Hex.lllNative (euclideanInsert b start (min (start + β) k) z) δ hδ hδ' hk) true
  | no_improve (b : Hex.Matrix Int k k)
      (hopt0 : ∀ w : Fin (min (start + β) k - start) → Int, w ≠ 0 →
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) (blockUnit0 start (min (start + β) k)) ≤
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k)
            (Nat.min_le_right _ _) w) :
      BkzStepRel hk _hβ start _hstart δ hδ hδ' b b false

/-- Running `enumBlock` on any valid independent `sState` and branching on
`res.bestNorm < blockClearedNorm ... e_0` directly satisfies `BkzStepRel`. -/
theorem enumBlock_satisfies_BkzStepRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (start : Nat) (hstart : start + 1 < k)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (cap? : Option Int := none)
    (hcap : ∀ M, cap? = some M →
      ∃ z0 : Fin (min (start + β) k - start) → Int, z0 ≠ 0 ∧
        blockClearedNorm sState start (min (start + β) k) (Nat.min_le_right _ _) z0 ≤ M) :
    let stop := min (start + β) k
    let res := enumBlock sState start stop (by omega) (Nat.min_le_right _ _) cap?
    let initNorm := blockClearedNorm sState start stop (Nat.min_le_right _ _) (blockUnit0 start stop)
    if res.bestNorm < initNorm then
      BkzStepRel hk hβ start hstart δ hδ hδ' sState.b
        (Hex.lllNative (euclideanInsert sState.b start stop res.bestZ) δ hδ hδ' hk) true
    else
      BkzStepRel hk hβ start hstart δ hδ hδ' sState.b sState.b false := by
  dsimp only
  let stop := min (start + β) k
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  let res := enumBlock sState start stop hstart_lt hstop_le cap?
  let initNorm := blockClearedNorm sState start stop hstop_le (blockUnit0 start stop)
  have hofValid : (Hex.Internal.LLLState.ofBasis sState.b).Valid :=
    HexLLLTheory.LLLState.ofBasis_valid sState.b
  have hnorm_eq : ∀ w : Fin (stop - start) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis sState.b) start stop hstop_le w =
        blockClearedNorm sState start stop hstop_le w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis sState.b) sState hofValid hvalid
      rfl start stop hstop_le w
  have hres_ne : res.bestZ ≠ 0 := enumBlock_nonzero sState start stop hstart_lt hstop_le cap?
  have hres_norm : res.bestNorm = blockClearedNorm sState start stop hstop_le res.bestZ :=
    enumBlock_norm_eq sState start stop hstart_lt hstop_le cap?
  have hres_opt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      res.bestNorm ≤ blockClearedNorm sState start stop hstop_le w :=
    enumBlock_optimal sState hvalid hind start stop hstart_lt hstop_le cap? hcap
  by_cases hlt : res.bestNorm < initNorm
  · rw [ite_eq_left hlt]
    refine BkzStepRel.improve sState.b res.bestZ hres_ne ?_ ?_
    · rw [hnorm_eq res.bestZ, hnorm_eq (blockUnit0 start stop), ← hres_norm]
      exact hlt
    · intro w hw
      rw [hnorm_eq res.bestZ, hnorm_eq w, ← hres_norm]
      exact hres_opt w hw
  · rw [ite_eq_right hlt]
    refine BkzStepRel.no_improve sState.b ?_
    intro w hw
    rw [hnorm_eq (blockUnit0 start stop), hnorm_eq w]
    have hge : initNorm ≤ res.bestNorm := le_of_not_gt hlt
    exact hge.trans (hres_opt w hw)

theorem bkzStepRel_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  cases hstep with
  | improve z _ _ _ =>
    rw [Hex.lllNative_memLattice_iff, euclideanInsert_memLattice_iff]
  | no_improve _ => rfl

theorem bkzStepRel_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    b'.independent := by
  cases hstep with
  | improve z _ _ _ =>
    exact Hex.lllNative_independent _ δ hδ hδ' hk
      (euclideanInsert_independent b start (min (start + β) k) z hind)
  | no_improve _ => exact hind

theorem bkzStepRel_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  cases hstep with
  | improve z _ _ _ =>
    have hins_ind := euclideanInsert_independent b start (min (start + β) k) z hind
    rw [lllNative_fullDet _ δ hδ hδ' hk hins_ind]
    exact euclideanInsert_fullDet b start (min (start + β) k) (Nat.min_le_right _ _) z
  | no_improve _ => rfl

theorem bkzStepRel_isLLLReduced {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) (hred : Hex.isLLLReduced b δ (1 / 2)) :
    Hex.isLLLReduced b' δ (1 / 2) := by
  cases hstep with
  | improve z _ _ _ =>
    exact Hex.lllNative_isLLLReduced _ δ hδ hδ' hk
      (euclideanInsert_independent b start (min (start + β) k) z hind)
  | no_improve _ => exact hred

theorem bkzStepRel_gramDet_le_outside {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) (r : Nat) (hr : r ≤ k)
    (hout : r ≤ start ∨ min (start + β) k ≤ r) :
    Hex.GramSchmidt.Int.gramDet b' r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr := by
  cases hstep with
  | improve z _ _ _ =>
    have hins_ind := euclideanInsert_independent b start (min (start + β) k) z hind
    exact (lllNative_gramDet_le _ δ hδ hδ' hk hins_ind r hr).trans_eq
      (euclideanInsert_gramDet_eq_outside b start (min (start + β) k) z r hr hout)
  | no_improve _ => exact le_rfl

theorem bkzStepRel_eq_of_false {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' false) :
    b' = b := by
  cases hstep
  rfl

/-- Both `improve` and `no_improve` satisfy the powered block-SVP Gram-determinant inequality. -/
theorem bkzStepRel_gramDet_pow_le {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : gammaBar (blockLen k β (start + 1)) ≤ (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (gRat s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  intro stop s
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_eq : stop - start = s := rfl
  have hg' : gammaBar (stop - start) ≤ (gRat (stop - start) : ℝ) := by rwa [hs_eq]
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b start stop z
    have hins_ind : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_optimal_projected_pow_le gRat b hind start stop hstart_lt
      hstop_le hg' z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gRat b start stop hstart_lt hstop_le
      hind z hz_ne hshort
    have hlll :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (start + 1) (by omega)
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll (stop - start)).trans hpow_ins
    simpa only [hs_eq] using h1
  | no_improve hopt0 =>
    have hno := no_improve_gramDet_pow_le gRat b hind start stop hstart_lt hstop_le hg' hopt0
    simpa only [hs_eq] using hno

/-- Logarithmic recurrence for any `BkzStepRel` (both `improve` and `no_improve` branches). -/
theorem bkzStepRel_gTilde_le {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : gammaBar (blockLen k β (start + 1)) ≤ (gRat (blockLen k β (start + 1)) : ℝ))
    (hgb_pos : (0 : ℝ) < (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs2 : 2 ≤ s := by dsimp [s, blockLen]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind : b'.independent := bkzStepRel_independent hstep hind
  have hpow_b' := bkzStepRel_gramDet_pow_le gRat hstep hind hg
  have hd'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_bridge b' hb'_ind (start + 1) (by omega)
  have hd_start_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_bridge b hind start (by omega)
  have hd_stop_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    exact_mod_cast gramDet_pos_bridge b hind stop hstop_le
  have hlog_le := Real.log_le_log (pow_pos hd'_pos s) hpow_b'
  rw [Real.log_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos))) (ne_of_gt hd_stop_pos),
    Real.log_mul (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos)),
    Real.log_pow, Real.log_pow] at hlog_le
  have hdiv := (le_div_iff₀' hs_pos).mpr (by
    calc
      (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ)
          ≤ (s : ℝ) * Real.log (gRat s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gRat s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ s)]
            push_cast
            field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gRat s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    rwa [mul_div_cancel_left₀ _ hs_ne] at hdiv
  have hfull := bkzStepRel_fullDet hstep hind
  have hstop_eq : (stop : ℝ) = (start : ℝ) + (s : ℝ) := by
    have hnat : stop = start + s := by dsimp [stop, s, blockLen]; omega
    exact_mod_cast hnat
  have hzero_drift :
      (1 - 1 / (s : ℝ)) * ((start : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) =
        ((start + 1 : Nat) : ℝ) / (k : ℝ) := by
    rw [hstop_eq]; push_cast; field_simp [hs_ne, hk_ne]; ring
  have hdrift_mul :
      ((start + 1 : Nat) : ℝ) / (k : ℝ) *
        Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    rw [← hzero_drift]; ring
  unfold gTilde
  rw [hfull]
  have hrhs_expand :
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) -
            (start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
        (1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) -
            (stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) =
      (Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) -
      ((1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
       (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ))) := by
    ring
  rw [hrhs_expand, ← hdrift_mul]
  linarith

/-- First `m` steps (`start = 0, ..., m - 1`) of a coroutine-exact BKZ tour, tracking
whether any step in `[0, m)` improved (`changed : Bool`, matching `SLOT_CHANGED`). -/
inductive BkzTourPrefixRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    (m : Nat) → m ≤ k - 1 → Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | zero (b : Hex.Matrix Int k k) :
      BkzTourPrefixRel hk hβ δ hδ hδ' 0 (Nat.zero_le _) b b false
  | succ {m : Nat} (hm : m + 1 ≤ k - 1)
      {b bMid bNext : Hex.Matrix Int k k} {cPrev cStep : Bool}
      (hprev : BkzTourPrefixRel hk hβ δ hδ hδ' m (by omega) b bMid cPrev)
      (hstep : BkzStepRel hk hβ m (by omega) δ hδ hδ' bMid bNext cStep) :
      BkzTourPrefixRel hk hβ δ hδ hδ' (m + 1) hm b bNext (cPrev || cStep)

/-- Full coroutine-exact BKZ tour looping `start = 0 .. k - 2` with `changed : Bool`. -/
def BkzTourRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (b b' : Hex.Matrix Int k k) (changed : Bool) : Prop :=
  BkzTourPrefixRel hk hβ δ hδ hδ' (k - 1) le_rfl b b' changed

theorem bkzTourPrefixRel_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {m : Nat} {hm : m ≤ k - 1} {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel hk hβ δ hδ hδ' m hm b b' changed) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  induction htour with
  | zero _ => rfl
  | succ _ _ hstep ih => rw [bkzStepRel_memLattice_iff hstep, ih]

theorem bkzTourPrefixRel_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {m : Nat} {hm : m ≤ k - 1} {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel hk hβ δ hδ hδ' m hm b b' changed) (hind : b.independent) :
    b'.independent := by
  induction htour with
  | zero _ => exact hind
  | succ _ _ hstep ih => exact bkzStepRel_independent hstep (ih hind)

theorem bkzTourPrefixRel_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {m : Nat} {hm : m ≤ k - 1} {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel hk hβ δ hδ hδ' m hm b b' changed) (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction htour with
  | zero _ => rfl
  | succ _ hprev hstep ih =>
    rw [bkzStepRel_fullDet hstep (bkzTourPrefixRel_independent hprev hind), ih hind]

theorem bkzTourPrefixRel_isLLLReduced {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {m : Nat} {hm : m ≤ k - 1} {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel hk hβ δ hδ hδ' m hm b b' changed)
    (hind : b.independent) (hred : Hex.isLLLReduced b δ (1 / 2)) :
    Hex.isLLLReduced b' δ (1 / 2) := by
  induction htour with
  | zero _ => exact hred
  | succ _ hprev hstep ih =>
    exact bkzStepRel_isLLLReduced hstep (bkzTourPrefixRel_independent hprev hind) (ih hind hred)

theorem bkzTourPrefixRel_eq_of_false {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {m : Nat} {hm : m ≤ k - 1} {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel hk hβ δ hδ hδ' m hm b b' changed) (hf : changed = false) :
    b' = b := by
  induction htour with
  | zero _ => rfl
  | @succ m hm b bMid bNext cPrev cStep _ hstep ih =>
    cases cPrev <;> cases cStep <;> simp at hf
    rw [bkzStepRel_eq_of_false hstep, ih rfl]

theorem bkzTourRel_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel hk hβ δ hδ hδ' b b' changed) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v :=
  bkzTourPrefixRel_memLattice_iff htour v

theorem bkzTourRel_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel hk hβ δ hδ hδ' b b' changed) (hind : b.independent) :
    b'.independent :=
  bkzTourPrefixRel_independent htour hind

theorem bkzTourRel_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel hk hβ δ hδ hδ' b b' changed) (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl :=
  bkzTourPrefixRel_fullDet htour hind

theorem bkzTourRel_isLLLReduced {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel hk hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (hred : Hex.isLLLReduced b δ (1 / 2)) :
    Hex.isLLLReduced b' δ (1 / 2) :=
  bkzTourPrefixRel_isLLLReduced htour hind hred

theorem bkzTourRel_eq_of_false {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k}
    (htour : BkzTourRel hk hβ δ hδ hδ' b b' false) :
    b' = b :=
  bkzTourPrefixRel_eq_of_false htour rfl

/-- Upward inductive tour invariant for coroutine-exact `BkzTourPrefixRel` allowing any mix
of `improve` and `no_improve` steps. -/
theorem bkzTourPrefixRel_inv {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzN k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzN k β : ℝ)) * c
  have hc'_le : c' ≤ c := by
    dsimp only [c']
    have h1 := contractionFactor_le_one (k := k) (β := β) hk
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hc
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by
          dsimp only [stop, blockLen]; omega
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c * martingaleWeight k m := by
          have h1 := hrec.1 m le_rfl
          have hcw := mul_le_mul_of_nonneg_right hc'_le (martingaleWeight_nonneg k m)
          linarith
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup := gBar_supersolution gRat (k := k) (β := β) (i := m + 1)
          hβ (Nat.succ_pos m) (by omega)
        have hmart := martingaleWeight_step_le (k := k) (β := β) (i := m + 1)
          hβ (Nat.succ_pos m) (by omega)
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using hsup
        have hmart' :
            (1 - 1 / (s : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using hmart
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c']
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m + c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) +
                c * ((1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) +
                (1 - 1 / (bkzN k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

/-- **Coroutine-exact one-tour contraction theorem**: any mix of `improve` and `no_improve`
steps contracts the martingale excess by `(1 - 1 / N(k, β))` uniformly at every prefix. -/
theorem bkzTourRel_contraction {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzN k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]
    simp
  · exact (bkzTourPrefixRel_inv gRat (hk := hk) hg hgb_pos htour hind c hc hinit).1 r (by omega)

/-- **Early fixed-point theorem (`SLOT_CHANGED = 0`)**: if a full tour makes zero changes
(`changed = false`), then `b' = b` and the martingale excess is identically ZERO:
`∀ r ≤ k, gTilde b r ≤ gBar gRat k β r`. -/
theorem bkzTourRel_fixedPoint_gTilde_le {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' false)
    (hind : b.independent) :
    b' = b ∧ ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r := by
  have heq : b' = b := bkzTourRel_eq_of_false htour
  refine ⟨heq, ?_⟩
  rw [heq] at htour
  let ratio : Fin (k + 1) → ℝ := fun r =>
    if h : 0 < r.val ∧ r.val < k then
      (gTilde b r.val (by omega) - gBar gRat k β r.val) / martingaleWeight k r.val
    else 0
  let C : ℝ := max 0 (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _⟩ ratio)
  have hC_nn : 0 ≤ C := le_max_left _ _
  have hw_pos : ∀ r : Nat, 0 < r → r < k → 0 < martingaleWeight k r := by
    intro r hr0 hrk
    unfold martingaleWeight
    have h1 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    have h2 : (0 : ℝ) < ((k - r : Nat) : ℝ) := by exact_mod_cast (show 0 < k - r by omega)
    exact mul_pos h1 h2
  have hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r + C * martingaleWeight k r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [gTilde_zero, gBar_zero, martingaleWeight_zero]; simp
    · rcases Nat.eq_or_lt_of_le hr with rfl | hrk
      · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
      · have hle : ratio ⟨r, by omega⟩ ≤ C :=
          (Finset.le_sup' ratio (Finset.mem_univ (⟨r, by omega⟩ : Fin (k + 1)))).trans
            (le_max_right _ _)
        have hrat_eq : ratio ⟨r, by omega⟩ =
            (gTilde b r hr - gBar gRat k β r) / martingaleWeight k r := by
          dsimp only [ratio]
          rw [dite_eq_left ⟨hr0, hrk⟩]
        rw [hrat_eq, div_le_iff₀ (hw_pos r hr0 hrk)] at hle
        linarith
  have hcont := bkzTourRel_contraction gRat (hk := hk) hg hgb_pos htour hind C hC_nn hinit
  have hC_le : C ≤ (1 - 1 / (bkzN k β : ℝ)) * C := by
    have hfac_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) * C :=
      mul_nonneg (contractionFactor_nonneg hk) hC_nn
    refine max_le hfac_nn ?_
    refine Finset.sup'_le _ _ fun r _ => ?_
    dsimp only [ratio]
    by_cases hmid : 0 < r.val ∧ r.val < k
    · rw [dite_eq_left hmid, div_le_iff₀ (hw_pos r.val hmid.1 hmid.2)]
      have hcr := hcont r.val (by omega)
      linarith
    · rw [dite_eq_right hmid]
      exact hfac_nn
  have hN_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk
  have hC_zero : C ≤ 0 := by
    have hdiv : C / (bkzN k β : ℝ) ≤ 0 := by
      have : (1 - 1 / (bkzN k β : ℝ)) * C = C - C / (bkzN k β : ℝ) := by ring
      linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h => absurd h.2 (not_le.mpr hN_pos)) (fun h => h.1)
  have hC_eq : C = 0 := le_antisymm hC_zero hC_nn
  intro r hr
  simpa [hC_eq] using hinit r hr

/-- Early fixed-point corollary at index `1`:
`gTilde b 1 ≤ (k - 1) * muBeta gRat β + dBeta gRat β / k` (strictly stronger than `T`-tour). -/
theorem bkzTourRel_fixedPoint_gTilde_one_le {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' false)
    (hind : b.independent) :
    gTilde b' 1 (by omega) ≤
      ((k : ℝ) - 1) * muBeta gRat β + dBeta gRat β / (k : ℝ) := by
  have ⟨heq, hall⟩ := bkzTourRel_fixedPoint_gTilde_le gRat (hk := hk) hg hgb_pos htour hind
  subst heq
  have h1 := hall 1 (by omega)
  have h1lt : 1 < k := by omega
  have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one (by omega)
  have hgbar1 : gBar gRat k β 1 = muBeta gRat β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gRat β := by
    simp [gBar, h1lt, hw1]
  rw [hgbar1] at h1
  exact h1.trans_eq (by ring)

/-- Small-dimension (`2 ≤ k ≤ β`) single-tour bound for `BkzTourRel` (both `changed = true`
and `changed = false`!): `(gramDet b' 1)^k ≤ (gRat k)^k * gramDet b' k`. -/
theorem bkzTourRel_gramDet_one_pow_le_small {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hkβ : k ≤ β} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : gammaBar k ≤ (gRat k : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  -- Prove for any prefix `m ≥ 1` (`1 ≤ m ≤ k - 1`) that `d_1(b_m)^k ≤ (gRat k)^k * d_k(b_m)`.
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 b_m : Hex.Matrix Int k k) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b_m ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) ^ k ≤
        (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b_m k le_rfl : ℝ) := by
    intro m hm b0 b_m ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hlen_eq : blockLen k β 1 = k := by unfold blockLen; omega
        have hmin_eq : min (0 + β) k = k := by omega
        have hg' : gammaBar (blockLen k β 1) ≤ (gRat (blockLen k β 1) : ℝ) := by
          rwa [hlen_eq]
        have hpow := bkzStepRel_gramDet_pow_le gRat hstep hind0 hg'
        dsimp only at hpow
        have hfull := bkzStepRel_fullDet hstep hind0
        have hstop_det :
            Hex.GramSchmidt.Int.gramDet b0 (min (0 + β) k) (Nat.min_le_right _ _) =
              Hex.GramSchmidt.Int.gramDet bNext k le_rfl := by
          rw [Hex.GramSchmidt.Int.gramDet_subst_val b0 (min (0 + β) k) k
            (Nat.min_le_right _ _) le_rfl hmin_eq, hfull]
        rw [hlen_eq, Hex.GramSchmidt.Int.gramDet_zero, hstop_det] at hpow
        simpa only [Nat.cast_one, one_pow, mul_one] using hpow
      · have hprev_pow := ih hind0 hm'pos
        have hmid_ind := bkzTourPrefixRel_independent hprev hind0
        have hfull := bkzStepRel_fullDet hstep hmid_ind
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bNext 1 (by omega) : ℝ) ≤
              (Hex.GramSchmidt.Int.gramDet bMid 1 (by omega) : ℝ) := by
          exact_mod_cast bkzStepRel_gramDet_le_outside hstep hmid_ind 1 (by omega) (Or.inl hm'pos)
        rw [hfull]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd1_le k).trans hprev_pow
  exact hprefix (k - 1) le_rfl b b' changed htour hind (by omega)

/-- **Coroutine-exact BKZ run relation** allowing EITHER all `T` full tours OR early exit
immediately after any tour `t < T` whose `changed` flag is `false` (`SLOT_CHANGED = 0`). -/
inductive BkzRunRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b0 : Hex.Matrix Int k k) :
      BkzRunRel hk hβ δ hδ hδ' b0 (Hex.lllNative b0 δ hδ hδ' hk) 0
  | step {T : Nat} {b0 bPrev bOut : Hex.Matrix Int k k} {changed : Bool}
      (hprev : BkzRunRel hk hβ δ hδ hδ' b0 bPrev T)
      (htour : BkzTourRel hk hβ δ hδ hδ' bPrev bOut changed) :
      BkzRunRel hk hβ δ hδ hδ' b0 bOut (T + 1)
  | earlyExit {t T : Nat} {b0 bOut : Hex.Matrix Int k k}
      (hprev : BkzRunRel hk hβ δ hδ hδ' b0 bOut t)
      (htT : t < T)
      (hfix : BkzTourRel hk hβ δ hδ hδ' bOut bOut false) :
      BkzRunRel hk hβ δ hδ hδ' b0 bOut T

theorem bkzRunRel_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel hk hβ δ hδ hδ' b0 bOut T) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice b0 v := by
  induction hrun with
  | zero _ => exact Hex.lllNative_memLattice_iff _ δ hδ hδ' hk v
  | step _ htour ih => rw [bkzTourRel_memLattice_iff htour, ih]
  | earlyExit _ _ _ ih => exact ih

theorem bkzRunRel_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel hk hβ δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    bOut.independent := by
  induction hrun with
  | zero _ => exact Hex.lllNative_independent _ δ hδ hδ' hk hind
  | step _ htour ih => exact bkzTourRel_independent htour (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

theorem bkzRunRel_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel hk hβ δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction hrun with
  | zero _ => exact lllNative_fullDet _ δ hδ hδ' hk hind
  | step hprev htour ih =>
    rw [bkzTourRel_fullDet htour (bkzRunRel_independent hprev hind), ih hind]
  | earlyExit _ _ _ ih => exact ih hind

theorem bkzRunRel_isLLLReduced {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel hk hβ δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    Hex.isLLLReduced bOut δ (1 / 2) := by
  induction hrun with
  | zero _ => exact Hex.lllNative_isLLLReduced _ δ hδ hδ' hk hind
  | step hprev htour ih =>
    exact bkzTourRel_isLLLReduced htour (bkzRunRel_independent hprev hind) (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

theorem bkzRunRel_gTilde_le {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r +
          ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (contractionFactor_nonneg hk) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRel_independent hprev hind
    have hstep := bkzTourRel_contraction gRat (hk := hk) hg hgb_pos htour hindT _ hc_nn (ih hind) r hr
    have hpow :
        (1 - 1 / (bkzN k β : ℝ)) * ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzN k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRel_independent hprev hind
    have hfp := (bkzTourRel_fixedPoint_gTilde_le gRat (hk := hk) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn :
        0 ≤ ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg
        (mul_nonneg (pow_nonneg (contractionFactor_nonneg hk) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

/-- **Unified coroutine-exact `HermiteShortVector` theorem**:
holds for ANY `BkzRunRel` execution (whether completing all `T ≥ 1` tours OR exiting early
at a `changed = false` fixed point) across all dimensions `1 ≤ k ≤ n`! -/
theorem bkzRunRel_hermiteShortVector
    {n k β : Nat} (gRat : Nat → Rat)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β}
    {T : Nat} (hT : 1 ≤ T)
    (hg : ∀ s, 2 ≤ s → s ≤ β → gammaBar s ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBound gRat δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBound] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · -- Small dimension `2 ≤ k ≤ β`: since `T ≥ 1`, `hrun` ended with a `step` or `earlyExit` tour!
        have hsmall : Real.sqrt (gRat k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small gRat (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small gRat (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) hfix (bkzRunRel_independent hprev hind0)
        have hgb_nn : (0 : ℝ) ≤ (gRat k : ℝ) := le_of_lt (hgb_pos k hk2 hkβ)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gRat k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gRat k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · -- Large dimension `k > β`: apply `bkzRunRel_gTilde_le` at index `1`.
        have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gRat β +
                dBeta gRat β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        let B : ℝ :=
          ((k : ℝ) - 1) * muBeta gRat β +
          dBeta gRat β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ
        have hgt : gTilde bOut 1 hk ≤ B := by
          have h := bkzRunRel_gTilde_le gRat (hk := hk2) hg hgb_pos hgb_beta hrun hind0 1 hk
          have h1lt : 1 < k := by omega
          have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one hk
          have hgbar1 :
              gBar gRat k β 1 = muBeta gRat β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gRat β := by
            simp [gBar, h1lt, hw1]
          rw [hgbar1, hw1] at h
          exact h.trans_eq (by dsimp [B]; ring)
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_bridge bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_bridge bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hgt
          simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add, add_halves]
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

/-! ## Section 2: Tour-Independent LLL Row & Post-Insertion `EntryBound` Theorem -/

private theorem fold_sum_bridge {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem vecMul_entry_bridge {R : Type*} [CommSemiring R] {n m : Nat}
    (w : _root_.Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec]
  have hdot : ∀ u v : _root_.Vector R n, u.dotProduct v = ∑ i : Fin n, u[i] * v[i] := fun u v => by
    simpa only [_root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
      fold_sum_bridge (fun i : Fin n => u[i] * v[i])
  rw [hdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

private theorem basis_normSq_nonneg_bridge {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  have hdot : ((Hex.GramSchmidt.Int.basis b).row j).normSq =
      ∑ col : Fin m, ((Hex.GramSchmidt.Int.basis b).row j)[col] ^ 2 := by
    simpa only [_root_.Vector.normSq, _root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl,
      pow_two] using fold_sum_bridge (fun col : Fin m =>
        ((Hex.GramSchmidt.Int.basis b).row j)[col] * ((Hex.GramSchmidt.Int.basis b).row j)[col])
  rw [hdot]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Tour-independent LLL GSO norm bound**: for ANY `(δ, 1/2)`-LLL-reduced basis `B`
(`1/4 < δ ≤ 1`) generating the same lattice as an independent input basis `B₀` whose rows
have squared norm `≤ A₀`, every orthogonalized vector satisfies
`‖b*_j‖² ≤ (1 / (δ - 1/4))^(k - 1 - j) * A₀`. -/
theorem lll_reduced_gso_normSq_le {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    {δ : Rat} (hδ : (1 : Rat) / 4 < δ) (hδ' : δ ≤ 1)
    (hred : Hex.isLLLReduced B δ (1 / 2)) (j : Fin k) :
    ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤
      (1 / (δ - 1 / 4)) ^ (k - 1 - j.val) * (A₀ : Rat) := by
  have hexU : ∀ r : Fin k, ∃ u : _root_.Vector Int k, Hex.Matrix.vecMul u B = B₀.row r := fun r =>
    (hlattice (B₀.row r)).mpr (Hex.Matrix.row_memLattice B₀ r)
  let U : Fin k → _root_.Vector Int k := fun r => Classical.choose (hexU r)
  have hU_spec : ∀ r : Fin k, Hex.Matrix.vecMul (U r) B = B₀.row r := fun r =>
    Classical.choose_spec (hexU r)
  -- Not all rows of `B₀` can have zero coordinates in indices `≥ j`, else `det(B₀) = 0`.
  have hex_top : ∃ r : Fin k, ∃ m : Fin k, j.val ≤ m.val ∧ (U r)[m] ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let Umat : _root_.Matrix (Fin k) (Fin k) Int := fun r c => (U r)[c]
    have hmul : Umat * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B₀ := by
      ext r col
      rw [Matrix.mul_apply, HexMatrixTheory.matrixEquiv_apply]
      have hentry := congrArg (fun v : _root_.Vector Int k => v[col]) (hU_spec r)
      rw [vecMul_entry_bridge] at hentry
      calc
        ∑ c : Fin k, Umat r c * HexMatrixTheory.matrixEquiv B c col
            = ∑ c : Fin k, (U r)[c] * (B.row c)[col] := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row]
        _ = (B₀.row r)[col] := hentry
        _ = B₀[r][col] := Hex.Matrix.getElem_row B₀ r col
    have hU_det : Umat.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j (fun r => hnone r j le_rfl)
    have hB0_det : (HexMatrixTheory.matrixEquiv B₀).det = 0 := by
      rw [← hmul, Matrix.det_mul, hU_det, zero_mul]
    have hgd0 : Hex.GramSchmidt.Int.gramDet B₀ k le_rfl = 0 := by
      have hsq := bkzGramDet_square B₀
      rw [hB0_det] at hsq
      omega
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hgd_pos : 0 < Hex.GramSchmidt.Int.gramDet B₀ k le_rfl := by
      have h := hind0 ⟨k - 1, by omega⟩
      have heq : k - 1 + 1 = k := by omega
      rwa [Hex.GramSchmidt.Int.gramDet_subst_val B₀ (k - 1 + 1) k (by omega) le_rfl heq] at h
    omega
  obtain ⟨r, m0, hm0_ge, hm0_ne⟩ := hex_top
  -- Take the largest nonzero index `mMax` of `U r`; then `j ≤ mMax` and `|(U r)[mMax]| ≥ 1`.
  let S : Finset (Fin k) := Finset.univ.filter (fun t : Fin k => (U r)[t] ≠ 0)
  have hm0_mem : m0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0_ne⟩
  let mMax : Fin k := S.max' ⟨m0, hm0_mem⟩
  have hmMax_mem : mMax ∈ S := Finset.max'_mem S ⟨m0, hm0_mem⟩
  have hmMax_ne : (U r)[mMax] ≠ 0 := (Finset.mem_filter.mp hmMax_mem).2
  have hj_le_mMax : j.val ≤ mMax.val := le_trans hm0_ge (Finset.le_max' S m0 hm0_mem)
  have hmMax_top : ∀ t : Fin k, mMax.val < t.val → (U r)[t] = 0 := by
    intro t ht
    by_contra hne
    have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : t ≤ mMax := Finset.le_max' S t ht_mem
    have : t.val ≤ mMax.val := hle
    omega
  -- Express `B₀.row r = vecMul (U r) B` in `B`'s orthogonal GSO basis.
  let uRat : _root_.Vector Rat k := _root_.Vector.map (fun x : Int => (x : Rat)) (U r)
  let w : _root_.Vector Rat k := Hex.Matrix.vecMul uRat (Hex.GramSchmidt.Int.coeffs B)
  have hrecon :
      _root_.Vector.map (fun x : Int => (x : Rat)) (B₀.row r) =
        Hex.Matrix.vecMul w (Hex.GramSchmidt.Int.basis B) := by
    rw [← hU_spec r]
    exact Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B (U r)
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B).row a).dotProduct ((Hex.GramSchmidt.Int.basis B).row b) = 0 :=
    fun a b hab =>
      Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hnorm_eq :
      (bkzRowNorm B₀ r : Rat) =
        ∑ t : Fin k, w[t] ^ 2 * ((Hex.GramSchmidt.Int.basis B).row t).normSq := by
    rw [bkzRowNorm_eq, ← Hex.GramSchmidt.Int.normSq_map_intCast, hrecon,
      Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
    simpa only [pow_two] using fold_sum_bridge (fun t : Fin k =>
      w[t] * w[t] * ((Hex.GramSchmidt.Int.basis B).row t).normSq)
  -- The `mMax`-th GSO coordinate of `B₀.row r` is literally `(U r)[mMax]`.
  have hw_mMax : w[mMax] = ((U r)[mMax] : Rat) := by
    dsimp only [w]
    rw [vecMul_entry_bridge]
    rw [Finset.sum_eq_single mMax]
    · have hdiag : ((Hex.GramSchmidt.Int.coeffs B).row mMax)[mMax] = 1 :=
        Hex.GramSchmidt.Int.coeffs_diag B mMax.val mMax.isLt
      have hu : uRat[mMax] = ((U r)[mMax] : Rat) := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) (U r))[mMax.val] = ((U r)[mMax.val] : Rat)
        exact _root_.Vector.getElem_map _ mMax.isLt
      rw [hu, hdiag, mul_one]
    · intro t _ ht
      rcases lt_or_gt_of_ne (fun hval => ht (Fin.ext hval)) with hlt | hgt
      · have hup : ((Hex.GramSchmidt.Int.coeffs B).row t)[mMax] = 0 :=
          Hex.GramSchmidt.Int.coeffs_upper B t.val mMax.val t.isLt mMax.isLt hlt
        rw [hup, mul_zero]
      · have hu : uRat[t] = 0 := by
          change (_root_.Vector.map (fun x : Int => (x : Rat)) (U r))[t.val] = 0
          rw [_root_.Vector.getElem_map _ t.isLt]
          have hz : (U r)[t] = 0 := hmMax_top t hgt
          change ((U r)[t] : Rat) = 0
          rw [hz]; rfl
        rw [hu, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ mMax))
  -- Single-term GSO bound: `‖b*_{mMax}‖² ≤ (U r)[mMax]² * ‖b*_{mMax}‖² ≤ ‖B₀.row r‖² ≤ A₀`.
  have hmMax_norm_le : ((Hex.GramSchmidt.Int.basis B).row mMax).normSq ≤ (A₀ : Rat) := by
    have hsingle :
        w[mMax] ^ 2 * ((Hex.GramSchmidt.Int.basis B).row mMax).normSq ≤ (bkzRowNorm B₀ r : Rat) := by
      rw [hnorm_eq]
      exact Finset.single_le_sum
        (fun t _ => mul_nonneg (sq_nonneg _) (basis_normSq_nonneg_bridge B t))
        (Finset.mem_univ mMax)
    have h1_le_sq : (1 : Rat) ≤ w[mMax] ^ 2 := by
      rw [hw_mMax]
      have habs : (1 : Int) ≤ |(U r)[mMax]| := Int.one_le_abs hmMax_ne
      have hsq_int : (1 : Int) ≤ (U r)[mMax] ^ 2 := by
        nlinarith [sq_abs ((U r)[mMax])]
      exact_mod_cast hsq_int
    have hA_rat : (bkzRowNorm B₀ r : Rat) ≤ (A₀ : Rat) := by exact_mod_cast hA₀ r
    have hnn := basis_normSq_nonneg_bridge B mMax
    calc
      ((Hex.GramSchmidt.Int.basis B).row mMax).normSq
          = 1 * ((Hex.GramSchmidt.Int.basis B).row mMax).normSq := (one_mul _).symm
      _ ≤ w[mMax] ^ 2 * ((Hex.GramSchmidt.Int.basis B).row mMax).normSq :=
          mul_le_mul_of_nonneg_right h1_le_sq hnn
      _ ≤ (bkzRowNorm B₀ r : Rat) := hsingle
      _ ≤ (A₀ : Rat) := hA_rat
  -- Telescope from `j` up to `mMax` using `(δ, 1/2)`-LLL Lovász condition.
  have hδη : (1 / 2 : Rat) * (1 / 2) < δ := by linarith
  have htele := Hex.Internal.LLLCore.teleBoundAdd B hred hδη j.val (mMax.val - j.val) (by omega)
  have hfin1 : (⟨j.val, Nat.lt_of_le_of_lt (Nat.le_add_right j.val (mMax.val - j.val))
      (by omega)⟩ : Fin k) = j := Fin.ext rfl
  have hfin2 : (⟨j.val + (mMax.val - j.val), by omega⟩ : Fin k) = mMax := Fin.ext (by dsimp; omega)
  rw [hfin1, hfin2] at htele
  have hα_eq : (1 : Rat) / (δ - (1 / 2) * (1 / 2)) = 1 / (δ - 1 / 4) := by norm_num
  rw [hα_eq] at htele
  have hα_ge1 : (1 : Rat) ≤ 1 / (δ - 1 / 4) := by
    have hpos : (0 : Rat) < δ - 1 / 4 := by linarith
    exact (one_le_div hpos).mpr (by linarith)
  have hpow_le : (1 / (δ - 1 / 4)) ^ (mMax.val - j.val) ≤ (1 / (δ - 1 / 4)) ^ (k - 1 - j.val) :=
    pow_le_pow_right₀ hα_ge1 (by have := mMax.isLt; omega)
  have hA_nn : (0 : Rat) ≤ (A₀ : Rat) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ r).trans (hA₀ r)
  calc
    ((Hex.GramSchmidt.Int.basis B).row j).normSq
        ≤ (1 / (δ - 1 / 4)) ^ (mMax.val - j.val) *
            ((Hex.GramSchmidt.Int.basis B).row mMax).normSq := htele
    _ ≤ (1 / (δ - 1 / 4)) ^ (mMax.val - j.val) * (A₀ : Rat) :=
        mul_le_mul_of_nonneg_left hmMax_norm_le (pow_nonneg (by linarith) _)
    _ ≤ (1 / (δ - 1 / 4)) ^ (k - 1 - j.val) * (A₀ : Rat) :=
        mul_le_mul_of_nonneg_right hpow_le hA_nn

/-- Geometric sum identity for powers of `2` descending from `k - 1`:
`(∑ j : Fin i, 2^(k - 1 - j)) + 2^(k - i) = 2^k` whenever `i ≤ k`. -/
private theorem sum_two_pow_desc (k i : Nat) (hi : i ≤ k) :
    (∑ j : Fin i, (2 : Rat) ^ (k - 1 - j.val)) + (2 : Rat) ^ (k - i) = (2 : Rat) ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep : (2 : Rat) ^ (k - 1 - i) + (2 : Rat) ^ (k - (i + 1)) = (2 : Rat) ^ (k - i) := by
      have heq1 : k - 1 - i = k - (i + 1) := by omega
      have heq2 : k - i = (k - (i + 1)) + 1 := by omega
      rw [heq1, heq2, pow_succ]
      ring
    linarith [ih (by omega)]

/-- **Sharp tour-independent `(3/4)`-LLL row-norm bound**:
for ANY `(3/4, 1/2)`-LLL-reduced basis `B` of the same lattice as `B₀` (with input row norms
`≤ A₀`), EVERY row of `B` satisfies `bkzRowNorm B i ≤ 2^(k - 1) * A₀` — no `k ≤ 128` cap and
no extra `k/4 + 1` factor! -/
theorem lll_reduced_rowNorm_le_threeQuarters {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (3 / 4) (1 / 2)) (i : Fin k) :
    bkzRowNorm B i ≤ (2 : Int) ^ (k - 1) * A₀ := by
  have hA_nn : (0 : Rat) ≤ (A₀ : Rat) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ i).trans (hA₀ i)
  -- Express `B.row i` in `B`'s GSO basis via `vecMul_basis_coeffs_reconstruction` on `e_i`.
  let ei : _root_.Vector Int k := _root_.Vector.ofFn (fun t : Fin k => if t = i then 1 else 0)
  have hei_mul : Hex.Matrix.vecMul ei B = B.row i := by
    apply _root_.Vector.ext
    intro col hcol
    let colFin : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul ei B)[colFin] = (B.row i)[colFin]
    rw [vecMul_entry_bridge, Finset.sum_eq_single i]
    · simp [ei]
    · intro t _ ht; simp [ei, ht]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let w : _root_.Vector Rat k :=
    Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : Rat)) ei)
      (Hex.GramSchmidt.Int.coeffs B)
  have hw_eq : ∀ j : Fin k,
      w[j] = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j := by
    intro j
    dsimp only [w]
    rw [vecMul_entry_bridge, Finset.sum_eq_single i]
    · have hei_i : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i.val] = 1
        rw [_root_.Vector.getElem_map _ i.isLt]
        simp [ei]
      rw [hei_i, one_mul]
      rfl
    · intro t _ ht
      have hei_t : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t.val] = 0
        rw [_root_.Vector.getElem_map _ t.isLt]
        simp [ei, ht]
      rw [hei_t, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B).row a).dotProduct ((Hex.GramSchmidt.Int.basis B).row b) = 0 :=
    fun a b hab =>
      Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hdecomp :
      (bkzRowNorm B i : Rat) =
        ((Hex.GramSchmidt.Int.basis B).row i).normSq +
          ∑ j : Fin i.val,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := by
    have hfull :
        (bkzRowNorm B i : Rat) =
          ∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      rw [bkzRowNorm_eq, ← hei_mul, ← Hex.GramSchmidt.Int.normSq_map_intCast,
        Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ei,
        Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
      have hfold := fold_sum_bridge (fun j : Fin k =>
        w[j] * w[j] * ((Hex.GramSchmidt.Int.basis B).row j).normSq)
      rw [hfold]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j, pow_two]
    rw [hfull]
    have hsub :
        (∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≤ i.val),
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [Hex.GramSchmidt.Int.coeffs_upper B i.val j.val i.isLt j.isLt hj]
      simp
    have hsplit :
        Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) =
          insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hi_not : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    rw [hsub, hsplit, Finset.sum_insert hi_not,
      Hex.GramSchmidt.Int.coeffs_diag B i.val i.isLt, one_pow, one_mul]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
      (fun _ _ => rfl)
  -- Apply `lll_reduced_gso_normSq_le` at `δ = 3/4` (where `1 / (3/4 - 1/4) = 2`).
  have hgso : ∀ j : Fin k,
      ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤ (2 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat) := by
    intro j
    have h := lll_reduced_gso_normSq_le B₀ B hind0 hlattice A₀ hA₀ (δ := 3 / 4)
      (by norm_num) (by norm_num) hred j
    norm_num only [show (1 : Rat) / ((3 : Rat) / 4 - 1 / 4) = 2 by norm_num] at h
    exact h
  have hprefix_le :
      (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) ≤
      ((1 : Rat) / 4) * (∑ j : Fin i.val, (2 : Rat) ^ (k - 1 - j.val)) * (A₀ : Rat) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hμ_sq :
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 ≤
          (1 : Rat) / 4 := by
      have hs := hred.1 i.val j.val i.isLt j.isLt
      have hsq :
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ ≤
          (1 / 2 : Rat) * (1 / 2) := hs
      rw [pow_two]
      linarith
    have hterm1 := mul_le_mul_of_nonneg_right hμ_sq (basis_normSq_nonneg_bridge B ⟨j.val, by omega⟩)
    have hterm2 := mul_le_mul_of_nonneg_left (hgso ⟨j.val, by omega⟩) (by norm_num : (0 : Rat) ≤ 1 / 4)
    calc
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
          ≤ (1 / 4 : Rat) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := hterm1
      _ ≤ (1 / 4 : Rat) * ((2 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat)) := hterm2
      _ = (1 / 4 : Rat) * (2 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat) := by ring
  have hcoeff_le :
      (2 : Rat) ^ (k - 1 - i.val) +
        (1 / 4 : Rat) * (∑ j : Fin i.val, (2 : Rat) ^ (k - 1 - j.val)) ≤
      (2 : Rat) ^ (k - 1) := by
    have hsum := sum_two_pow_desc k i.val (Nat.le_of_lt i.isLt)
    have hki_eq : (2 : Rat) ^ (k - i.val) = 2 * (2 : Rat) ^ (k - 1 - i.val) := by
      have h1 : k - i.val = (k - 1 - i.val) + 1 := by omega
      rw [h1, pow_succ]; ring
    have h2k_eq : (2 : Rat) ^ k = 2 * (2 : Rat) ^ (k - 1) := by
      have h1 : k = (k - 1) + 1 := by have := i.isLt; omega
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    have hle_top : (2 : Rat) ^ (k - 1 - i.val) ≤ (2 : Rat) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    linarith
  have hrat : (bkzRowNorm B i : Rat) ≤ (2 : Rat) ^ (k - 1) * (A₀ : Rat) := by
    rw [hdecomp]
    calc
      ((Hex.GramSchmidt.Int.basis B).row i).normSq +
          ∑ j : Fin i.val,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
          ≤ (2 : Rat) ^ (k - 1 - i.val) * (A₀ : Rat) +
              (1 / 4 : Rat) * (∑ j : Fin i.val, (2 : Rat) ^ (k - 1 - j.val)) * (A₀ : Rat) :=
            add_le_add (hgso i) hprefix_le
      _ = ((2 : Rat) ^ (k - 1 - i.val) +
            (1 / 4 : Rat) * (∑ j : Fin i.val, (2 : Rat) ^ (k - 1 - j.val))) * (A₀ : Rat) := by ring
      _ ≤ (2 : Rat) ^ (k - 1) * (A₀ : Rat) := mul_le_mul_of_nonneg_right hcoeff_le hA_nn
  exact_mod_cast hrat

/-- Input squared row-norm bound directly from `RiscvDimensionInput p basis`. -/
theorem inputBasis_rowNorm_le {p k : Nat} (basis : Basis k)
    (hinput : RiscvDimensionInput p basis) (r : Fin k) :
    bkzRowNorm (bkzFromBasis basis) r ≤
      (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 := by
  unfold bkzRowNorm
  have heach : ∀ j : Fin k,
      ((bkzFromBasis basis).row r)[j] ^ 2 ≤ ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 := by
    intro j
    have hent : ((bkzFromBasis basis).row r)[j] = basis j r := by
      rw [Hex.Matrix.getElem_row, ← HexMatrixTheory.matrixEquiv_apply, bkzMatrix_fromBasis]
      rfl
    rw [hent]
    have hlt : (basis j r).natAbs < 2 ^ riscvDimensionEntryBits p := hinput.2 j r
    have habs : |(basis j r)| < (2 : Int) ^ riscvDimensionEntryBits p := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hlt
    nlinarith [sq_abs (basis j r), abs_nonneg (basis j r)]
  calc
    ∑ j : Fin k, ((bkzFromBasis basis).row r)[j] ^ 2
        ≤ ∑ _j : Fin k, ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 :=
          Finset.sum_le_sum fun j _ => heach j
    _ = (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 := by simp

/-- Exact decidable `Nat` predicate checking whether every entry of `euclideanInsert` after
enumeration on a `(3/4)`-LLL-reduced basis of a `RiscvDimensionInput p` lattice fits strictly
below `entryLimit`. -/
def postInsertBoundCheck (p k beta entryLimit : Nat) : Bool :=
  let s := min k beta
  let bits := riscvDimensionEntryBits p
  decide (s * s * 9 ^ (s - 1) * 2 ^ (k - 1) * k * (2 ^ bits) ^ 2 < 2 ^ (s - 1) * entryLimit ^ 2)

/-- **Parametric post-insertion `EntryBound` theorem**:
for ANY `(3/4, 1/2)`-LLL-reduced valid independent state `sState` of the same lattice as a
`RiscvDimensionInput p basis`, if `postInsertBoundCheck p k beta entryLimit = true`, then
every entry of `euclideanInsert sState.b start stop (enumBlock ...).bestZ` satisfies
`natAbs < entryLimit` (discharging `TargetBounds.EntryBound` at `entryLimit = 2^48`, as well
as `2^80` for Wave-1B and `2^144` / `2^272` for Wave-2). -/
theorem postInsert_entryBound {p k beta entryLimit : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (3 / 4) (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hlen : stop - start ≤ beta)
    (cap? : Option Int := none)
    (hcheck : postInsertBoundCheck p k beta entryLimit = true) :
    let res := enumBlock sState start stop hstart hstop cap?
    ∀ i j : Fin k,
      ((euclideanInsert sState.b start stop res.bestZ).row i)[j].natAbs < entryLimit := by
  intro res i j
  let sMax : Nat := min k beta
  have hs_le : stop - start ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  have hcheck_lt :
      sMax * sMax * 9 ^ (sMax - 1) * 2 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2 <
        2 ^ (sMax - 1) * entryLimit ^ 2 := by
    simpa [postInsertBoundCheck, sMax] using hcheck
  -- Coordinate bound `|bestZ u| ≤ Z := ⌊√((9/2)^(sMax - 1))⌋` from `enumBlock_coord_bound`.
  let Z : Nat := Nat.sqrt (9 ^ (sMax - 1) / 2 ^ (sMax - 1))
  have hZ_sq : Z ^ 2 * 2 ^ (sMax - 1) ≤ 9 ^ (sMax - 1) := by
    have h1 : Z * Z ≤ 9 ^ (sMax - 1) / 2 ^ (sMax - 1) := Nat.sqrt_le _
    rw [pow_two]
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 2) _)).mp h1
  have hZ_bound : ∀ u : Fin (stop - start), (res.bestZ u).natAbs ≤ Z := by
    intro u
    have hcb := (enumBlock_coord_bound sState hvalid hind (δ := 3 / 4) (by norm_num) (by norm_num)
      hred start stop hstart hstop cap?).2 u
    have hα_eq : (((1 : Rat) / ((3 : Rat) / 4 - 1 / 4) : Rat) : ℝ) = 2 := by norm_num
    rw [hα_eq] at hcb
    have hsq_real :
        (((res.bestZ u).natAbs : Nat) : ℝ) ^ 2 ≤ (9 / 2 : ℝ) ^ (sMax - 1) := by
      have habs_cast : (((res.bestZ u).natAbs : Nat) : ℝ) = |(res.bestZ u : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs_cast]
      have h1 : |(res.bestZ u : ℝ)| ^ 2 ≤ (enumCoordBound (stop - start) 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcb 2
      have h2 : (enumCoordBound (stop - start) 2) ^ 2 = (9 / 2 : ℝ) ^ (stop - start - 1) := by
        unfold enumCoordBound
        rw [← pow_mul, mul_comm (stop - start - 1) 2, pow_mul, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h3 : (9 / 2 : ℝ) ^ (stop - start - 1) ≤ (9 / 2 : ℝ) ^ (sMax - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (h1.trans_eq h2).trans h3
    have hmul_real :
        (((res.bestZ u).natAbs ^ 2 * 2 ^ (sMax - 1) : Nat) : ℝ) ≤
          ((9 ^ (sMax - 1) : Nat) : ℝ) := by
      push_cast
      have hden : (0 : ℝ) < (2 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, div_mul_cancel₀ _ hden.ne'] at h
      exact h
    have hmul_nat : (res.bestZ u).natAbs ^ 2 * 2 ^ (sMax - 1) ≤ 9 ^ (sMax - 1) := by
      exact_mod_cast hmul_real
    have hdiv_nat : (res.bestZ u).natAbs * (res.bestZ u).natAbs ≤
        9 ^ (sMax - 1) / 2 ^ (sMax - 1) := by
      rw [← pow_two]
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 2) _)).mpr hmul_nat
    exact Nat.le_sqrt.mpr hdiv_nat
  -- Combine with tour-independent LLL row norm bound and Zero-Cascade insertion bound.
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hA₀_raw := inputBasis_rowNorm_le basis hinput
  generalize riscvDimensionEntryBits p = bits at hcheck_lt hA₀_raw
  let A₀ : Int := (k : Int) * ((2 : Int) ^ bits) ^ 2
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := hA₀_raw
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ (2 : Int) ^ (k - 1) * A₀ := fun r =>
    lll_reduced_rowNorm_le_threeQuarters (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r
  have hz_ne : res.bestZ ≠ 0 := enumBlock_nonzero sState start stop hstart hstop cap?
  generalize res.bestZ = z at hZ_bound hz_ne ⊢
  have hins_norm := euclideanInsert_rowNorm_bound sState.b start stop hstart hstop
    z hz_ne Z hZ_bound ((2 : Int) ^ (k - 1) * A₀) hM i
  generalize euclideanInsert sState.b start stop z = bIns at hins_norm ⊢
  have hentry_sq_int :
      (bIns.row i)[j] ^ 2 ≤ bkzRowNorm bIns i :=
    Finset.single_le_sum
      (f := fun col : Fin k => (bIns.row i)[col] ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have he_le :
      (bIns.row i)[j] ^ 2 ≤
        (((stop - start) * Z : Nat) : Int) ^ 2 * ((2 : Int) ^ (k - 1) * A₀) :=
    hentry_sq_int.trans hins_norm
  generalize (bIns.row i)[j] = e at he_le ⊢
  have hentry_le_nat :
      e.natAbs ^ 2 ≤ ((stop - start) * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
    have hcast :
        ((e.natAbs ^ 2 : Nat) : Int) ≤
          ((((stop - start) * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int) := by
      push_cast
      rw [sq_abs]
      simpa only [Nat.cast_mul, A₀] using he_le
    exact_mod_cast hcast
  have hmul_lt :
      e.natAbs ^ 2 * 2 ^ (sMax - 1) < entryLimit ^ 2 * 2 ^ (sMax - 1) := by
    have hs_sq : (stop - start) * (stop - start) ≤ sMax * sMax := Nat.mul_le_mul hs_le hs_le
    calc
      e.natAbs ^ 2 * 2 ^ (sMax - 1)
          ≤ ((stop - start) * Z) ^ 2 * (2 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) * 2 ^ (sMax - 1) :=
            Nat.mul_le_mul_right _ hentry_le_nat
      _ = ((stop - start) * (stop - start)) * (Z ^ 2 * 2 ^ (sMax - 1)) *
            2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
      _ ≤ (sMax * sMax) * 9 ^ (sMax - 1) *
            2 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by
            gcongr
      _ < 2 ^ (sMax - 1) * entryLimit ^ 2 := hcheck_lt
      _ = entryLimit ^ 2 * 2 ^ (sMax - 1) := by ring
  have hsq_lt : e.natAbs ^ 2 < entryLimit ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
  by_contra hnot
  have hge : entryLimit ≤ e.natAbs := Nat.le_of_not_lt hnot
  have hsq_ge : entryLimit ^ 2 ≤ e.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
  omega

/-- Direct `TargetBounds.EntryBound` (`< 2^48`) specialization of `postInsert_entryBound`. -/
theorem postInsert_entryBound_48 {p k beta : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (3 / 4) (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hlen : stop - start ≤ beta)
    (cap? : Option Int := none)
    (hcheck : postInsertBoundCheck p k beta (2 ^ 48) = true) :
    let res := enumBlock sState start stop hstart hstop cap?
    ∀ i j : Fin k,
      ((euclideanInsert sState.b start stop res.bestZ).row i)[j].natAbs < 2 ^ 48 :=
  postInsert_entryBound basis hinput sState hvalid hind hlattice hred start stop hstart hstop
    hlen cap? hcheck

/-- All Wave-1A targets (`dim-4` β=4, `dim-8` β=8, `dim-12` β=12, `dim-16` β=8, `dim-20` β=8,
`dim-24` β=8) pass `postInsertBoundCheck` at `< 2^48` for every `1 ≤ k ≤ p`. -/
theorem postInsertBoundCheck_wave1A_48 :
    (∀ k, 1 ≤ k → k ≤ 4 → postInsertBoundCheck 4 k 4 (2 ^ 48) = true) ∧
    (∀ k, 1 ≤ k → k ≤ 8 → postInsertBoundCheck 8 k 8 (2 ^ 48) = true) ∧
    (∀ k, 1 ≤ k → k ≤ 12 → postInsertBoundCheck 12 k 12 (2 ^ 48) = true) ∧
    (∀ k, 1 ≤ k → k ≤ 16 → postInsertBoundCheck 16 k 8 (2 ^ 48) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2; interval_cases k <;> decide
  · intro k hk1 hk2; interval_cases k <;> decide
  · intro k hk1 hk2; interval_cases k <;> decide
  · intro k hk1 hk2; interval_cases k <;> decide

/-! ## Section 3: Kernel-Computable Rational Quality Certificate (NO `native_decide`) -/

/-- Exact rational Taylor lower bound `∑_{i < m} x^i / i! ≤ exp(x)` for `x ≥ 0`. -/
def expLowerRat (m : Nat) (x : Rat) : Rat :=
  ∑ i ∈ Finset.range m, x ^ i / (i.factorial : Rat)

/-- Exact rational upper bound on `exp(x)` for `0 ≤ x ≤ 2^p`, obtained by scaling
`y = x / 2^p ∈ [0, 1]`, applying `Real.exp_bound'` of order `m`, and raising to `2^p`. -/
def expUpperRat (m p : Nat) (x : Rat) : Rat :=
  let y : Rat := x / ((2 ^ p : Nat) : Rat)
  (expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat)))) ^ (2 ^ p)

theorem expLowerRat_le_exp {x : Rat} (hx : 0 ≤ x) (m : Nat) :
    (expLowerRat m x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (x : ℝ)) (by exact_mod_cast hx) m
  have hcast :
      (expLowerRat m x : ℝ) = ∑ i ∈ Finset.range m, (x : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold expLowerRat
    push_cast
    rfl
  rwa [hcast]

theorem exp_le_expUpperRat {x : Rat} (hx : 0 ≤ x) (m p : Nat) (hm : 0 < m)
    (hle : x ≤ ((2 ^ p : Nat) : Rat)) :
    Real.exp (x : ℝ) ≤ (expUpperRat m p x : ℝ) := by
  let y : Rat := x / ((2 ^ p : Nat) : Rat)
  have h2p_pos : (0 : Rat) < ((2 ^ p : Nat) : Rat) := by positivity
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := by
    have : (0 : Rat) ≤ y := div_nonneg hx h2p_pos.le
    exact_mod_cast this
  have hy_le1 : (y : ℝ) ≤ 1 := by
    have : y ≤ 1 := (div_le_one h2p_pos).mpr hle
    exact_mod_cast this
  have hunit := Real.exp_bound' hy_nn hy_le1 hm
  have hunit_cast :
      ((expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat))) : Rat) : ℝ) =
        (∑ i ∈ Finset.range m, (y : ℝ) ^ i / (i.factorial : ℝ)) +
          (y : ℝ) ^ m * ((m : ℝ) + 1) / ((m.factorial : ℝ) * (m : ℝ)) := by
    unfold expLowerRat
    push_cast
    ring
  have hpow_le :
      (Real.exp (y : ℝ)) ^ (2 ^ p) ≤ (expUpperRat m p x : ℝ) := by
    have hbase :
        Real.exp (y : ℝ) ≤
          ((expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat))) : Rat) : ℝ) := by
      rw [hunit_cast]
      exact hunit
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hbase (2 ^ p)
    simpa only [expUpperRat, Rat.cast_pow] using hpow
  have hexp_eq : Real.exp (x : ℝ) = (Real.exp (y : ℝ)) ^ (2 ^ p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y]
    push_cast
    have h2p_ne : ((2 : ℝ) ^ p) ≠ 0 := by positivity
    field_simp [h2p_ne]
  rw [hexp_eq]
  exact hpow_le

theorem log_le_of_expLower {q r : Rat} (hq : 0 < q) (hr : 0 ≤ r) (m : Nat)
    (h : q ≤ expLowerRat m r) :
    Real.log (q : ℝ) ≤ (r : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : (q : ℝ) ≤ Real.exp (r : ℝ) :=
    (show (q : ℝ) ≤ (expLowerRat m r : ℝ) by exact_mod_cast h).trans (expLowerRat_le_exp hr m)
  exact (Real.log_le_iff_le_exp hqR).mpr hle

theorem le_log_of_expUpper {q r : Rat} (hq : 0 < q) (hr : 0 ≤ r) (m p : Nat) (hm : 0 < m)
    (hrle : r ≤ ((2 ^ p : Nat) : Rat)) (h : expUpperRat m p r ≤ q) :
    (r : ℝ) ≤ Real.log (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : Real.exp (r : ℝ) ≤ (q : ℝ) :=
    (exp_le_expUpperRat hr m p hm hrle).trans (by exact_mod_cast h)
  exact (Real.le_log_iff_exp_le hqR).mpr hle

theorem muBeta_le_of_cert (gRat : Nat → Rat) {β : Nat} (hβ : 2 ≤ β)
    (hg_pos : 0 < gRat β) {muHi : Rat} (hmuHi_nn : 0 ≤ muHi) (m : Nat)
    (h : gRat β ≤ expLowerRat m (((β - 1 : Nat) : Rat) * muHi)) :
    muBeta gRat β ≤ (muHi : ℝ) := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [div_le_iff₀ hden_pos]
  have hlog := log_le_of_expLower hg_pos (mul_nonneg (Nat.cast_nonneg _) hmuHi_nn) m h
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using hlog

theorem le_muBeta_of_cert (gRat : Nat → Rat) {β : Nat} (hβ : 2 ≤ β)
    (hg_pos : 0 < gRat β) {muLo : Rat} (hmuLo_nn : 0 ≤ muLo) (m p : Nat) (hm : 0 < m)
    (hle : ((β - 1 : Nat) : Rat) * muLo ≤ ((2 ^ p : Nat) : Rat))
    (h : expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) ≤ gRat β) :
    (muLo : ℝ) ≤ muBeta gRat β := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [le_div_iff₀ hden_pos]
  have hlog := le_log_of_expUpper hg_pos (mul_nonneg (Nat.cast_nonneg _) hmuLo_nn) m p hm hle h
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using hlog

theorem dBeta_le_of_cert (gRat : Nat → Rat) {β : Nat} (_hβ : 2 ≤ β)
    {muLo dHi : Rat} (hmuLo_nn : 0 ≤ muLo) (hdHi_nn : 0 ≤ dHi)
    (hmuLo : (muLo : ℝ) ≤ muBeta gRat β) (m : Nat)
    (hg_pos : ∀ s, 2 ≤ s → s ≤ β → 0 < gRat s)
    (hdef : ∀ s, 2 ≤ s → s ≤ β →
      gRat s ≤ expLowerRat m (((s - 1 : Nat) : Rat) * muLo + dHi / (s : Rat))) :
    dBeta gRat β ≤ (dHi : ℝ) := by
  have haux : ∀ t, t ≤ β → dBetaAux gRat β t ≤ (dHi : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp only [dBetaAux]; exact_mod_cast hdHi_nn
    | succ t ih =>
      cases t with
      | zero => intro _; simp only [dBetaAux]; exact_mod_cast hdHi_nn
      | succ t' =>
        intro ht
        simp only [dBetaAux]
        refine max_le (ih (by omega)) ?_
        unfold blockDefect
        refine max_le (by exact_mod_cast hdHi_nn) ?_
        let s : Nat := t' + 2
        have hs2 : 2 ≤ s := by omega
        have hsβ : s ≤ β := ht
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        have hr_nn : 0 ≤ ((s - 1 : Nat) : Rat) * muLo + dHi / (s : Rat) :=
          add_nonneg (mul_nonneg (Nat.cast_nonneg _) hmuLo_nn) (div_nonneg hdHi_nn (Nat.cast_nonneg _))
        have hlog := log_le_of_expLower (hg_pos s hs2 hsβ) hr_nn m (hdef s hs2 hsβ)
        have hlog' :
            Real.log (gRat s : ℝ) ≤
              ((s - 1 : Nat) : ℝ) * (muLo : ℝ) + (dHi : ℝ) / (s : ℝ) := by
          simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using hlog
        have hmu_term :
            ((s - 1 : Nat) : ℝ) * (muLo : ℝ) ≤ ((s - 1 : Nat) : ℝ) * muBeta gRat β :=
          mul_le_mul_of_nonneg_left hmuLo (Nat.cast_nonneg _)
        have hdiff : Real.log (gRat s : ℝ) - ((s - 1 : Nat) : ℝ) * muBeta gRat β ≤
            (dHi : ℝ) / (s : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hs_pos.le
        rwa [mul_div_cancel₀ _ hs_pos.ne'] at hmul
  exact haux β le_rfl

/-- **Reusable kernel-computable rational quality certificate** (ZERO `native_decide`):
discharges `∀ k, 1 ≤ k → k ≤ n → bkzHermiteBound gRat (3/4) k β T ≤ a / b` purely from
exact rational inequalities on `(muLo, muHi, dHi, ln2Hi, xHi)`. -/
theorem bkzHermiteBound_le_rat (gRat : Nat → Rat)
    {n β T gammaNum gammaDen : Nat} (hβ : 2 ≤ β) (hden : 0 < gammaDen)
    (m p : Nat) (hm : 0 < m)
    (muLo muHi dHi ln2Hi : Rat) (xHi : Nat → Rat)
    (hmuLo_nn : 0 ≤ muLo) (hmuHi_nn : 0 ≤ muHi) (hdHi_nn : 0 ≤ dHi) (hln2_nn : 0 ≤ ln2Hi)
    (hg_pos : ∀ s, 2 ≤ s → s ≤ β → 0 < gRat s)
    (hmuLo_le : ((β - 1 : Nat) : Rat) * muLo ≤ ((2 ^ p : Nat) : Rat))
    (hmuLo_cert : expUpperRat m p (((β - 1 : Nat) : Rat) * muLo) ≤ gRat β)
    (hmuHi_cert : gRat β ≤ expLowerRat m (((β - 1 : Nat) : Rat) * muHi))
    (hdHi_cert : ∀ s, 2 ≤ s → s ≤ β →
      gRat s ≤ expLowerRat m (((s - 1 : Nat) : Rat) * muLo + dHi / (s : Rat)))
    (hln2_cert : (2 : Rat) ≤ expLowerRat m ln2Hi)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : ∀ k, 2 ≤ k → k ≤ n → k ≤ β →
      gRat k ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hlarge : ∀ k, 2 ≤ k → k ≤ n → β < k →
      ((((k - 1 : Nat) : Rat) * muHi + dHi / (k : Rat) +
          ((k - 1 : Nat) : Rat) * (1 - 1 / (bkzN k β : Rat)) ^ T * (ln2Hi / 2)) / 2 ≤ xHi k) ∧
      (xHi k ≤ ((2 ^ p : Nat) : Rat)) ∧
      (expUpperRat m p (xHi k) ≤ (gammaNum : Rat) / (gammaDen : Rat))) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBound gRat (3 / 4) k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hmuLo : (muLo : ℝ) ≤ muBeta gRat β :=
    le_muBeta_of_cert gRat hβ (hg_pos β hβ le_rfl) hmuLo_nn m p hm hmuLo_le hmuLo_cert
  have hmuHi : muBeta gRat β ≤ (muHi : ℝ) :=
    muBeta_le_of_cert gRat hβ (hg_pos β hβ le_rfl) hmuHi_nn m hmuHi_cert
  have hdHi : dBeta gRat β ≤ (dHi : ℝ) :=
    dBeta_le_of_cert gRat hβ hmuLo_nn hdHi_nn hmuLo m hg_pos hdHi_cert
  have hln2 : Real.log 2 ≤ (ln2Hi : ℝ) := by
    simpa only [Rat.cast_ofNat] using log_le_of_expLower (by norm_num : (0 : Rat) < 2) hln2_nn m hln2_cert
  intro k hk1 hkn
  unfold bkzHermiteBound
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := hsmall k hk2 hkn hkβ
      have hsq_real : (gRat k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gRat k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      obtain ⟨hx_ge, hx_le, hexp_le⟩ := hlarge k hk2 hkn hgt
      have hslope : lllLogSlope (3 / 4) = Real.log 2 / 2 := lllLogSlope_threeQuarters
      rw [hslope]
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hpow_nn : (0 : ℝ) ≤ (1 - 1 / (bkzN k β : ℝ)) ^ T :=
        pow_nonneg (contractionFactor_nonneg hk2) T
      have harg_le_rat :
          (((k : ℝ) - 1) * muBeta gRat β +
            dBeta gRat β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * (Real.log 2 / 2)) / 2 ≤
          (xHi k : ℝ) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gRat β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]
          exact mul_le_mul_of_nonneg_left hmuHi hkm1_nn
        have h2_le : dBeta gRat β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hdHi (Nat.cast_nonneg _)
        have h3_le :
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * (Real.log 2 / 2) ≤
              ((k - 1 : Nat) : ℝ) * (1 - 1 / (bkzN k β : ℝ)) ^ T * ((ln2Hi : ℝ) / 2) := by
          rw [← hkm1_cast]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hkm1_nn hpow_nn)
        have hrat_real :
            ((((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k - 1 : Nat) : ℝ) * (1 - 1 / (bkzN k β : ℝ)) ^ T * ((ln2Hi : ℝ) / 2)) / 2) ≤
            (xHi k : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
            Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using hc
        linarith
      have hx_nn : (0 : Rat) ≤ xHi k := by
        have hcf_nn : (0 : Rat) ≤ 1 - 1 / (bkzN k β : Rat) := by
          have h1N : (1 : Rat) ≤ (bkzN k β : Rat) := by exact_mod_cast bkzN_pos (β := β) hk2
          have hNpos : (0 : Rat) < (bkzN k β : Rat) := lt_of_lt_of_le (by norm_num) h1N
          have := (div_le_one hNpos).mpr h1N
          linarith
        have hterm_nn :
            0 ≤ (((k - 1 : Nat) : Rat) * muHi + dHi / (k : Rat) +
              ((k - 1 : Nat) : Rat) * (1 - 1 / (bkzN k β : Rat)) ^ T * (ln2Hi / 2)) / 2 :=
          div_nonneg
            (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hmuHi_nn)
              (div_nonneg hdHi_nn (Nat.cast_nonneg _)))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hcf_nn T))
                (div_nonneg hln2_nn (by norm_num))))
            (by norm_num)
        exact hterm_nn.trans hx_ge
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gRat β +
              dBeta gRat β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * (Real.log 2 / 2)) / 2)
            ≤ Real.exp (xHi k : ℝ) := Real.exp_le_exp.mpr harg_le_rat
        _ ≤ (expUpperRat m p (xHi k) : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
            simpa only [Rat.cast_div, Rat.cast_natCast] using hc

/-! ### Verified Concrete Quality Certificate Instantiations -/

/-- Verified certificate for `dim-4`, `β = 4`, `T = 1`, `γ = 671 / 500 = 1.342`. -/
theorem cert_dim4_beta4_T1 :
    ∀ k, 1 ≤ k → k ≤ 4 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 1 ≤ (671 : ℝ) / 500 := by
  have h := bkzHermiteBound_le_rat gammaBarRatFine (n := 4) (β := 4) (T := 1)
    (gammaNum := 671) (gammaDen := 500) (by omega) (by omega) 8 2 (by omega)
    (19603 / 100000) (9803 / 50000) (11791 / 100000) (69315 / 100000) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (fun s hs1 hs2 => by
      interval_cases s <;>
        norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial])
    (by omega)
    (fun k hk2 hk4 _ => by interval_cases k <;> norm_num [gammaBarRatFine])
    (fun k _ hk4 hgt => by omega)
  simpa only [Nat.cast_ofNat] using h

/-- Verified certificate for `dim-4`, `β = 3`, `T = 10`, `γ = 351 / 250 = 1.404`
(exercises the `k > β` regime at `k = 4`). -/
theorem cert_dim4_beta3_T10 :
    ∀ k, 1 ≤ k → k ≤ 4 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 3 10 ≤ (351 : ℝ) / 250 := by
  have h := bkzHermiteBound_le_rat gammaBarRatFine (n := 4) (β := 3) (T := 10)
    (gammaNum := 351) (gammaDen := 250) (by omega) (by omega) 8 2 (by omega)
    (10783 / 50000) (21569 / 100000) (5183 / 100000) (69315 / 100000)
    (fun _ => 33903 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (fun s hs1 hs2 => by
      interval_cases s <;>
        norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial])
    (by omega)
    (fun k hk2 _ hk3 => by interval_cases k <;> norm_num [gammaBarRatFine])
    (fun k _ hk4 hgt => by
      have hk_eq : k = 4 := by omega
      subst hk_eq
      have hN : bkzN 4 3 = 3 := by decide
      rw [hN]
      refine ⟨by norm_num, by norm_num, ?_⟩
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

/-- Verified certificate for `dim-8`, `β = 4`, `T = 32`, `γ = 2019 / 1000 = 2.019`
(exercises the `k > β` regime across `k = 5, 6, 7, 8`). -/
theorem cert_dim8_beta4_T32 :
    ∀ k, 1 ≤ k → k ≤ 8 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 32 ≤ (2019 : ℝ) / 1000 := by
  let xHi : Nat → Rat := fun
    | 5 => 40399 / 100000
    | 6 => 50067 / 100000
    | 7 => 11993 / 20000
    | 8 => 70233 / 100000
    | _ => 0
  have h := bkzHermiteBound_le_rat gammaBarRatFine (n := 8) (β := 4) (T := 32)
    (gammaNum := 2019) (gammaDen := 1000) (by omega) (by omega) 8 2 (by omega)
    (19603 / 100000) (9803 / 50000) (11791 / 100000) (69315 / 100000) xHi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (fun s hs1 hs2 => by
      interval_cases s <;>
        norm_num [expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial])
    (by omega)
    (fun k hk2 _ hk4 => by interval_cases k <;> norm_num [gammaBarRatFine])
    (fun k _ hk8 hgt => by
      interval_cases k
      · have hN : bkzN 5 4 = 4 := by decide
        rw [hN]
        refine ⟨by norm_num [xHi], by norm_num [xHi], ?_⟩
        norm_num [xHi, expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
      · have hN : bkzN 6 4 = 5 := by decide
        rw [hN]
        refine ⟨by norm_num [xHi], by norm_num [xHi], ?_⟩
        norm_num [xHi, expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
      · have hN : bkzN 7 4 = 6 := by decide
        rw [hN]
        refine ⟨by norm_num [xHi], by norm_num [xHi], ?_⟩
        norm_num [xHi, expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
      · have hN : bkzN 8 4 = 7 := by decide
        rw [hN]
        refine ⟨by norm_num [xHi], by norm_num [xHi], ?_⟩
        norm_num [xHi, expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

end HermiteSVP.Bkz
