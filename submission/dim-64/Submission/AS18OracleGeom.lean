import Submission.AS18Renyi
import Submission.GenAS18Oracle
import Submission.FPBkzBounds26

/-!
# Geometric & Parameter Bounds for the AS18 Exact-SVP Oracle (`AS18OracleGeom`)

Proves all deterministic geometric/algebraic ingredients needed for `rv64AS18Oracle_sound`:
1. `blichNum44` & `blichConst_le_44`: kernel-verified rational upper bounds on Blichfeldt's
   constant `blichConst m ≤ blichNum44 m / 10000` for ALL `2 ≤ m ≤ 44`, plus monotonicity.
2. `lll_gsSqQ_ratio`, `oracleTrim_gsSqQ_ratio`, `oracleDMax_bounds`: under `FPCholeskyInv`
   with `α = 339/250`, every trimmed block `m' = oracleTrim D pos m` (`2 ≤ m' ≤ 44`) satisfies
   `gsSqQ B (pos + v) ≤ 2^19 * gsSqQ B (pos + u)` and `D_max / gsSqQ B (pos + u) ∈ [1, 2^20]`.
3. `oracleTrim_blichfeldt_le`: trimming preserves the Blichfeldt upper bound on `[pos, pos + m)`.
4. `projSqNormQ_coord_bound`: backward-induction coordinate bound (`|c u| ≤ 2^36`, `∑ |c u| ≤ 2^38`)
   for every `c : Fin m' → ℤ` with `projSqNormQ B pos m' hstop' c ≤ 2 * gsSqQ B pos`.
5. `projBlockMat` & `exists_shortest_proj_vec`: exact upper-triangular projected-block matrix `R`
   and existence of a true shortest nonzero vector `v* : Fin m' → ℤ` in `π_{pos}(B_{[pos, pos+m')})`.
6. `exists_as18_ladder`: proves `∃ l < 4, ∃ t < 28` such that the ladder-`l`, level-`t` Gaussian
   width `s_{l,t}` satisfies `32 / (1.2 * m') * λ_1^2 ≤ s_{l,t}^2 ≤ (32 / m') * λ_1^2`.
-/

set_option maxHeartbeats 1000000

namespace HermiteSVP.AS18

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 1. Blichfeldt Constant Upper Bounds for `2 ≤ m ≤ 44`
-- =====================================================================

/-- Numerators of `blichConst m ≤ blichNum44 m / 10000` for `m = 2 .. 44`. -/
def blichNum44 : Nat → Nat
  | 2 => 12735 | 3 => 14180 | 4 => 15596 | 5 => 16990 | 6 => 18366
  | 7 => 19726 | 8 => 21073 | 9 => 22409 | 10 => 23735 | 11 => 25053
  | 12 => 26363 | 13 => 27666 | 14 => 28963 | 15 => 30255 | 16 => 31542
  | 17 => 32824 | 18 => 34102 | 19 => 35376 | 20 => 36646 | 21 => 37913
  | 22 => 39177 | 23 => 40438 | 24 => 41696 | 25 => 42952 | 26 => 44205
  | 27 => 45456 | 28 => 46705 | 29 => 47952 | 30 => 49198 | 31 => 50441
  | 32 => 51682 | 33 => 52922 | 34 => 54161 | 35 => 55398 | 36 => 56633
  | 37 => 57867 | 38 => 59100 | 39 => 60332 | 40 => 61562 | 41 => 62792
  | 42 => 64020 | 43 => 65247 | 44 => 66473
  | _ => 0

theorem blichNum44_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 44) :
    blichNum44 a ≤ blichNum44 b := by
  have hall : ∀ x ∈ Finset.Icc 2 44, ∀ y ∈ Finset.Icc 2 44, x ≤ y → blichNum44 x ≤ blichNum44 y := by
    decide
  exact hall a (Finset.mem_Icc.mpr ⟨ha, by omega⟩) b (Finset.mem_Icc.mpr ⟨by omega, hb⟩) hab

theorem one_le_blichNum44 {m : Nat} (hm2 : 2 ≤ m) (hm44 : m ≤ 44) :
    10000 ≤ blichNum44 m := by
  have h := blichNum44_mono (a := 2) (b := m) le_rfl hm2 hm44
  have h2 : blichNum44 2 = 12735 := rfl; omega

private theorem gamma_half_eq_44 (n : Nat) :
    Real.Gamma ((n : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.prod_empty, one_mul]; exact Real.Gamma_one_half_eq
  | succ k ih =>
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

private theorem blichConst_le_of_even_44 {r : Nat} (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C)
    (hineq : ((r + 1).factorial : ℝ) ≤ (3.14159 * C / 2) ^ r) :
    blichConst (2 * r) ≤ C := by
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hG : Real.Gamma (((2 * r : Nat) : ℝ) / 2 + 2) = ((r + 1).factorial : ℝ) := by
    rw [show ((2 * r : Nat) : ℝ) / 2 + 2 = ((r + 1 : Nat) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (r + 1)
  have hexp : (2 : ℝ) / ((2 * r : Nat) : ℝ) = 1 / (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']
  unfold blichConst
  rw [hG, hexp]
  have hbase : ((r + 1).factorial : ℝ) ≤ (Real.pi * C / 2) ^ r :=
    hineq.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) r)
  have hrpow : (((r + 1).factorial : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ Real.pi * C / 2 := by
    have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (r : ℝ) * (1 / (r : ℝ)) = 1 by field_simp [hr_pos.ne'], Real.rpow_one] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have heq : 2 / Real.pi * (Real.pi * C / 2) = C := by field_simp [hpi_pos.ne']
  linarith

private theorem blichConst_le_of_odd_44 {r : Nat} (C : ℝ) (hC : 0 ≤ C)
    (hineq : (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * 3.14160 ≤
      (3.14159 * C / 2) ^ (2 * r + 1)) :
    blichConst (2 * r + 1) ≤ C := by
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hm_pos : (0 : ℝ) < ((2 * r + 1 : Nat) : ℝ) := by positivity
  have hG : Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2) =
      (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    rw [show ((2 * r + 1 : Nat) : ℝ) / 2 + 2 = ((r + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
    exact gamma_half_eq_44 (r + 2)
  have hG_nn : 0 ≤ Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2) := by rw [hG]; positivity
  have hG_sq : (Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2)) ^ 2 ≤
      (Real.pi * C / 2) ^ (2 * r + 1) := by
    rw [hG, mul_pow, Real.sq_sqrt hpi_pos.le]
    have h1 : (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * Real.pi ≤
        (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * 3.14160 :=
      mul_le_mul_of_nonneg_left hpi_hi.le (sq_nonneg _)
    have h2 : (3.14159 * C / 2) ^ (2 * r + 1) ≤ (Real.pi * C / 2) ^ (2 * r + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    linarith
  unfold blichConst
  have hrpow : (Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2)) ^ ((2 : ℝ) / ((2 * r + 1 : Nat) : ℝ)) ≤
      Real.pi * C / 2 := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hG_sq (by positivity : (0 : ℝ) ≤ 1 / ((2 * r + 1 : Nat) : ℝ))
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_nn,
        show (2 : Nat) * (1 / ((2 * r + 1 : Nat) : ℝ)) = (2 : ℝ) / ((2 * r + 1 : Nat) : ℝ) by push_cast; ring] at h1
    rw [← Real.rpow_natCast _ (2 * r + 1), ← Real.rpow_mul (by positivity),
        show ((2 * r + 1 : Nat) : ℝ) * (1 / ((2 * r + 1 : Nat) : ℝ)) = 1 by field_simp [hm_pos.ne'],
        Real.rpow_one] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have heq : 2 / Real.pi * (Real.pi * C / 2) = C := by field_simp [hpi_pos.ne']
  linarith

/-- Kernel-verified Blichfeldt bound for every `2 ≤ m ≤ 44`. -/
theorem blichConst_le_44 {m : Nat} (hm2 : 2 ≤ m) (hm44 : m ≤ 44) :
    blichConst m ≤ (blichNum44 m : ℝ) / 10000 := by
  by_cases hm26 : m ≤ 26
  · have h26 := blichConst_le_26 hm2 hm26
    have hle : blichNum26 m ≤ blichNum44 m := by
      have hall : ∀ x ∈ Finset.Icc 2 26, blichNum26 x ≤ blichNum44 x := by decide
      exact hall m (Finset.mem_Icc.mpr ⟨hm2, hm26⟩)
    exact h26.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num))
  · have hcases : m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨
        m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨
        m = 42 ∨ m = 43 ∨ m = 44 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact blichConst_le_of_odd_44 (r := 13) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 14) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 14) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 15) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 15) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 16) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 16) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 17) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 17) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 18) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 18) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 19) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 19) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 20) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 20) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 21) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])
    · exact blichConst_le_of_odd_44 (r := 21) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Finset.prod_range_succ])
    · exact blichConst_le_of_even_44 (r := 22) (by omega) _ (by norm_num [blichNum44]) (by norm_num [blichNum44, Nat.factorial])

-- =====================================================================
-- 2. Trimmed Block GSO Ratios, `D_max` Bounds, & Trimmed Blichfeldt
-- =====================================================================

/-- LLL Lovász chain: `gsSqQ B a ≤ (339 / 250)^(b - a) * gsSqQ B b` for `a ≤ b < k`. -/
theorem lll_gsSqQ_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) {a b : Nat} (hab : a ≤ b) (hb : b < k) :
    gsSqQ B a (by omega) ≤ (339 / 250 : ℚ) ^ (b - a) * gsSqQ B b hb := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := inv.hlov (a + d) (by omega)
    have h1 := ih (by omega) (by omega)
    have hpow : (339 / 250 : ℚ) ^ (d + 1) = (339 / 250 : ℚ) ^ d * (339 / 250 : ℚ) := pow_succ _ d
    rw [hpow, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left hstep (by positivity))

/-- Relative comparison of `gsSqQ` from `D`: if `D a ≤ D b`, then
`gsSqQ B a ≤ (1 + 1 / 2^190) * gsSqQ B b`. -/
theorem gsSqQ_le_of_D_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {a b : Nat} (ha : a < k) (hb : b < k) (hD : D a ≤ D b) :
    gsSqQ B a ha ≤ (1 + 1 / (2 : ℚ) ^ 190) * gsSqQ B b hb := by
  obtain ⟨ha_lo, _, _⟩ := fp_D_pos_576 hk inv ha
  obtain ⟨_, hb_hi, _⟩ := fp_D_pos_576 hk inv hb
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDq : (D a : ℚ) / (2 : ℚ) ^ FP_P ≤ (D b : ℚ) / (2 : ℚ) ^ FP_P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hD) hP_pos.le
  have h1 : (1 - 1 / (2 : ℚ) ^ 192) * gsSqQ B a ha ≤ (1 + 1 / (2 : ℚ) ^ 192) * gsSqQ B b hb := by
    linarith
  have hgs_b : 0 < gsSqQ B b hb := (bStar_props B inv.hdet b hb).2.1
  have hrat : (1 + 1 / (2 : ℚ) ^ 192) ≤ (1 - 1 / (2 : ℚ) ^ 192) * (1 + 1 / (2 : ℚ) ^ 190) := by
    have h2 : (2 : ℚ) ^ 192 = 4 * (2 : ℚ) ^ 190 := by
      rw [show (192 : Nat) = 2 + 190 by rfl, pow_add]; norm_num
    have hpos : (0 : ℚ) < (2 : ℚ) ^ 190 := by positivity
    have hge4 : (4 : ℚ) ≤ (2 : ℚ) ^ 190 :=
      (by norm_num : (4 : ℚ) = (2 : ℚ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by decide))
    rw [h2]; field_simp [hpos.ne']; nlinarith
  have hmul : (1 - 1 / (2 : ℚ) ^ 192) * gsSqQ B a ha ≤
      (1 - 1 / (2 : ℚ) ^ 192) * ((1 + 1 / (2 : ℚ) ^ 190) * gsSqQ B b hb) := by
    have := mul_le_mul_of_nonneg_right hrat hgs_b.le
    linarith
  have hpos1 : (0 : ℚ) < 1 - 1 / (2 : ℚ) ^ 192 := by
    have : (1 : ℚ) / (2 : ℚ) ^ 192 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ 192 := pow_le_pow_right₀ (by norm_num) (by decide)
        linarith)
    linarith
  exact le_of_mul_le_mul_left hmul hpos1

/-- **Trimmed Block GSO Ratio Bound**:
For `m' = oracleTrim D pos m` (`2 ≤ m'`, `m ≤ 44`, `pos + m ≤ k ≤ 64`),
every pair `u, v < m'` satisfies `gsSqQ B (pos + v) ≤ 2^19 * gsSqQ B (pos + u)`. -/
theorem oracleTrim_gsSqQ_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hm'2 : 2 ≤ oracleTrim D pos m) :
    let m' := oracleTrim D pos m
    ∀ u v (hu : u < m') (hv : v < m'),
      gsSqQ B (pos + v) (by have := oracleTrim_le D pos m; omega) ≤
        (2 : ℚ) ^ 19 * gsSqQ B (pos + u) (by have := oracleTrim_le D pos m; omega) := by
  intro m' u v hu hv
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hm'44 : m' ≤ 44 := by unfold AS18_BETA at hm; omega
  have hgs_u : 0 < gsSqQ B (pos + u) (by omega) := (bStar_props B inv.hdet (pos + u) (by omega)).2.1
  have hpow43 : (339 / 250 : ℚ) ^ 43 ≤ (2 : ℚ) ^ 19 := by norm_num
  have hpow42 : (339 / 250 : ℚ) ^ 42 * (1 + 1 / (2 : ℚ) ^ 190) ≤ (2 : ℚ) ^ 19 := by
    have h1 : (1 + 1 / (2 : ℚ) ^ 190) ≤ 101 / 100 := by
      have : (1 : ℚ) / (2 : ℚ) ^ 190 ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by
          have : (100 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
          exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide)))
      linarith
    have h2 : (339 / 250 : ℚ) ^ 42 * (101 / 100) ≤ (2 : ℚ) ^ 19 := by norm_num
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  by_cases hvu : v ≤ u
  · have h1 := lll_gsSqQ_ratio inv (a := pos + v) (b := pos + u) (by omega) (by omega)
    have hsub : pos + u - (pos + v) ≤ 43 := by omega
    have hpow : (339 / 250 : ℚ) ^ (pos + u - (pos + v)) ≤ (339 / 250 : ℚ) ^ 43 :=
      pow_le_pow_right₀ (by norm_num) hsub
    exact h1.trans (mul_le_mul_of_nonneg_right (hpow.trans hpow43) hgs_u.le)
  · -- v > u: chain (pos + v) -> (pos + m' - 1) -> pos -> (pos + u)
    have h1 := lll_gsSqQ_ratio inv (a := pos + v) (b := pos + (m' - 1)) (by omega) (by omega)
    have h2 := gsSqQ_le_of_D_le hk inv (a := pos + (m' - 1)) (b := pos) (by omega) (by omega)
      (oracleTrim_last_le D pos m hm'2)
    have h3 := lll_gsSqQ_ratio inv (a := pos) (b := pos + u) (by omega) (by omega)
    have hexp : pos + (m' - 1) - (pos + v) + (pos + u - pos) ≤ 42 := by omega
    have hpow : (339 / 250 : ℚ) ^ (pos + (m' - 1) - (pos + v)) * (339 / 250 : ℚ) ^ (pos + u - pos) ≤
        (339 / 250 : ℚ) ^ 42 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
    have hchain : gsSqQ B (pos + v) (by omega) ≤
        ((339 / 250 : ℚ) ^ (pos + (m' - 1) - (pos + v)) * (339 / 250 : ℚ) ^ (pos + u - pos) *
          (1 + 1 / (2 : ℚ) ^ 190)) * gsSqQ B (pos + u) (by omega) := by
      have h23 : gsSqQ B (pos + (m' - 1)) (by omega) ≤
          (1 + 1 / (2 : ℚ) ^ 190) * ((339 / 250 : ℚ) ^ (pos + u - pos) * gsSqQ B (pos + u) (by omega)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h123 := h1.trans (mul_le_mul_of_nonneg_left h23 (by positivity))
      linarith
    have hcoeff : (339 / 250 : ℚ) ^ (pos + (m' - 1) - (pos + v)) * (339 / 250 : ℚ) ^ (pos + u - pos) *
        (1 + 1 / (2 : ℚ) ^ 190) ≤ (2 : ℚ) ^ 19 :=
      (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hpow42
    exact hchain.trans (mul_le_mul_of_nonneg_right hcoeff hgs_u.le)

/-- `oracleDMax` bounds: for every `u < m'`,
`(1 - 1/2^192) * gsSqQ B (pos + u) ≤ dmax / 2^384 ≤ (2^19 * (1 + 1/2^192)) * gsSqQ B (pos + u)`. -/
theorem oracleDMax_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hm'2 : 2 ≤ oracleTrim D pos m) :
    let m' := oracleTrim D pos m
    let dmax := oracleDMax D pos m'
    0 < dmax ∧
    (∀ u (hu : u < m'),
      (1 - 1 / (2 : ℚ) ^ 192) * gsSqQ B (pos + u) (by have := oracleTrim_le D pos m; omega) ≤
        (dmax : ℚ) / (2 : ℚ) ^ FP_P ∧
      (dmax : ℚ) / (2 : ℚ) ^ FP_P ≤
        (2 : ℚ) ^ 19 * (1 + 1 / (2 : ℚ) ^ 192) * gsSqQ B (pos + u) (by have := oracleTrim_le D pos m; omega)) := by
  intro m' dmax
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  obtain ⟨v, hv, hdmax_eq⟩ := oracleDMax_mem D pos m' (by omega)
  obtain ⟨hv_lo, hv_hi, hv_pos⟩ := fp_D_pos_576 hk inv (by omega : pos + v < k)
  refine ⟨by dsimp only [dmax]; rw [hdmax_eq]; exact hv_pos, fun u hu => ?_⟩
  obtain ⟨hu_lo, _, _⟩ := fp_D_pos_576 hk inv (by omega : pos + u < k)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hge : (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P ≤ (dmax : ℚ) / (2 : ℚ) ^ FP_P :=
    div_le_div_of_nonneg_right (by exact_mod_cast oracleDMax_ge D pos m' u hu) hP_pos.le
  have hrat := oracleTrim_gsSqQ_ratio hk inv hm hstop hm'2 u v hu hv
  refine ⟨hu_lo.trans hge, ?_⟩
  dsimp only [dmax]; rw [hdmax_eq]
  calc (D (pos + v) : ℚ) / (2 : ℚ) ^ FP_P
      ≤ (1 + 1 / (2 : ℚ) ^ 192) * gsSqQ B (pos + v) (by omega) := hv_hi
    _ ≤ (1 + 1 / (2 : ℚ) ^ 192) * ((2 : ℚ) ^ 19 * gsSqQ B (pos + u) (by omega)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = (2 : ℚ) ^ 19 * (1 + 1 / (2 : ℚ) ^ 192) * gsSqQ B (pos + u) (by omega) := by ring

private lemma two_pow_pos_R (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n

private lemma prod_le_prod_nn_g {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **Trimmed Blichfeldt Bound**:
For `m' = oracleTrim D pos m` (`2 ≤ m ≤ 44`), since every dropped trailing coordinate `j ∈ [m', m)`
satisfies `D pos < D (pos + j)` (hence `gsSqQ pos ≤ (1 + 2^-190) * gsSqQ (pos + j)`):
- if `m' = 1`: `gsSqQ B pos ≤ (1 + 2^-190) * (blichNum44 m / 10000) * (∏_{u<m} gsSqQ B (pos+u))^(1/m)`.
- if `2 ≤ m'`: `min (gsSqQ B pos) (blichConst m' * (∏_{u<m'} gsSqQ)^(1/m')) ≤
    (1 + 2^-190) * (blichNum44 m / 10000) * (∏_{u<m} gsSqQ B (pos+u))^(1/m)`. -/
private theorem oracleTrim_blichfeldt_le_gen {E : Nat} (hE : E = 190) {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm2 : 2 ≤ m) (hm44 : m ≤ 44) (hstop : pos + m ≤ k) :
    let m' := oracleTrim D pos m
    let gm := (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
    (m' = 1 → (gsSqQ B pos (by omega) : ℝ) ≤
      (1 + 1 / (2 : ℝ) ^ E) * ((blichNum44 m : ℝ) / 10000) * gm) ∧
    (2 ≤ m' → min (gsSqQ B pos (by omega) : ℝ)
        (blichConst m' * (∏ u : Fin m', (gsSqQ B (pos + u.val) (by have := oracleTrim_le D pos m; omega) : ℝ)) ^
          ((1 : ℝ) / (m' : ℝ))) ≤
      (1 + 1 / (2 : ℝ) ^ E) * ((blichNum44 m : ℝ) / 10000) * gm) := by
  intro m' gm
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hgs_pos : ∀ u (hu : u < m), (0 : ℝ) < (gsSqQ B (pos + u) (by omega) : ℝ) := fun u hu => by
    exact_mod_cast (bStar_props B inv.hdet (pos + u) (by omega)).2.1
  have htail_ge : ∀ j (hj1 : m' ≤ j) (hj2 : j < m),
      (gsSqQ B pos (by omega) : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ E) * (gsSqQ B (pos + j) (by omega) : ℝ) := by
    intro j hj1 hj2
    have hDlt := oracleTrim_gt D pos m j hj1 hj2
    have hq := gsSqQ_le_of_D_le hk inv (a := pos) (b := pos + j) (by omega) (by omega) hDlt.le
    have hr : (gsSqQ B pos (by omega) : ℝ) ≤ ((1 + 1 / (2 : ℚ) ^ 190) * gsSqQ B (pos + j) (by omega) : ℚ) := by
      exact_mod_cast hq
    push_cast at hr; rwa [← hE] at hr
  have hC_ge1 : (1 : ℝ) ≤ (blichNum44 m : ℝ) / 10000 := by
    have h1 := one_le_blichNum44 hm2 hm44
    have h2 : (10000 : ℝ) ≤ (blichNum44 m : ℝ) := by exact_mod_cast h1
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hprod_pos : 0 < ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) :=
    Finset.prod_pos fun u _ => hgs_pos u.val u.isLt
  have hgm_pos : 0 < gm := Real.rpow_pos_of_pos hprod_pos _
  -- Split product `∏_{u < m} gs_u = (∏_{u < m'} gs_u) * (∏_{m' ≤ j < m} gs_j)`
  have hprod_split : (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) =
      (∏ u : Fin m', (gsSqQ B (pos + u.val) (by omega) : ℝ)) *
      (∏ j : Fin (m - m'), (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ)) := by
    have h1 : ∀ (a b : Nat) (hab : pos + (a + b) ≤ k),
        (∏ u : Fin (a + b), (gsSqQ B (pos + u.val) (by omega) : ℝ)) =
        (∏ u : Fin a, (gsSqQ B (pos + u.val) (by omega) : ℝ)) *
        (∏ j : Fin b, (gsSqQ B (pos + (a + j.val)) (by omega) : ℝ)) := by
      intro a b hab
      rw [Fin.prod_univ_add]
      congr 1
    have h2 : ∀ (n : Nat) (hn : pos + n ≤ k) (heq : m' + (m - m') = n),
        (∏ u : Fin n, (gsSqQ B (pos + u.val) (by omega) : ℝ)) =
        (∏ u : Fin m', (gsSqQ B (pos + u.val) (by omega) : ℝ)) *
        (∏ j : Fin (m - m'), (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ)) := by
      intro n hn heq; subst heq; exact h1 m' (m - m') hn
    exact h2 m hstop (by omega)
  constructor
  · intro hm1
    -- Every `u < m` satisfies `gsSqQ pos ≤ (1 + 2^-190) * gsSqQ (pos + u)`
    set eps : ℝ := 1 + 1 / (2 : ℝ) ^ E
    have heps_ge1 : (1 : ℝ) ≤ eps := by
      dsimp only [eps]
      have h0 : (0 : ℝ) < 1 / (2 : ℝ) ^ E := one_div_pos.mpr (two_pow_pos_R E)
      linarith
    have heps_nn : 0 ≤ eps := by linarith
    have hgs0_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by
      have := hgs_pos 0 (by omega); simpa using this
    have hall : ∀ u : Fin m, (gsSqQ B pos (by omega) : ℝ) ≤
        eps * (gsSqQ B (pos + u.val) (by omega) : ℝ) := fun u => by
      by_cases hu0 : u.val = 0
      · simp only [hu0, add_zero]
        nlinarith
      · exact htail_ge u.val (by omega) u.isLt
    have hpow_le : (gsSqQ B pos (by omega) : ℝ) ^ m ≤
        eps ^ m * ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
      calc (gsSqQ B pos (by omega) : ℝ) ^ m
          = ∏ _u : Fin m, (gsSqQ B pos (by omega) : ℝ) := by simp
        _ ≤ ∏ u : Fin m, (eps * (gsSqQ B (pos + u.val) (by omega) : ℝ)) :=
            prod_le_prod_nn_g _ _ _ (fun _ _ => hgs0_pos.le) (fun u _ => hall u)
        _ = eps ^ m * ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := Real.rpow_le_rpow (pow_nonneg hgs0_pos.le m) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hgs0_pos.le,
        show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one,
        Real.mul_rpow (pow_nonneg heps_nn m) hprod_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul heps_nn,
        show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one] at h1
    calc (gsSqQ B pos (by omega) : ℝ)
        ≤ eps * gm := h1
      _ = eps * 1 * gm := by ring
      _ ≤ eps * ((blichNum44 m : ℝ) / 10000) * gm := by nlinarith
  · intro hm'2
    set g0 : ℝ := (gsSqQ B pos (by omega) : ℝ)
    set P' : ℝ := ∏ u : Fin m', (gsSqQ B (pos + u.val) (by omega) : ℝ)
    set C : ℝ := (blichNum44 m : ℝ) / 10000
    set eps : ℝ := 1 + 1 / (2 : ℝ) ^ E
    have hP'_pos : 0 < P' := Finset.prod_pos fun u _ => hgs_pos u.val (by omega)
    have hbl_le : blichConst m' ≤ C := by
      have h1 := blichConst_le_44 hm'2 (hm'_le.trans hm44)
      have h2 := blichNum44_mono hm'2 hm'_le hm44
      exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num))
    have hmin_le : min g0 (blichConst m' * P' ^ ((1 : ℝ) / (m' : ℝ))) ≤
        min g0 (C * P' ^ ((1 : ℝ) / (m' : ℝ))) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right hbl_le (Real.rpow_pos_of_pos hP'_pos _).le)
    -- Case split: `g0 ≤ eps * C * gm` OR `eps * C * gm < g0`!
    by_cases hcase : g0 ≤ eps * C * gm
    · exact hmin_le.trans ((min_le_left _ _).trans hcase)
    · push Not at hcase
      -- Then for every tail `j ∈ [m', m)`: `C * gm < g0 / eps ≤ gsSqQ (pos + j)`!
      -- Hence `gm^m = P' * ∏_{j} gs_j ≥ P' * (C * gm)^(m - m')`, wait:
      -- actually `g0 ≤ eps * gs_j` so `∏_{j} gs_j ≥ (g0 / eps)^(m - m') > (C * gm)^(m - m')`!
      -- Therefore `P' < gm^m / (C * gm)^(m - m') = gm^{m'} / C^{m - m'} ≤ gm^{m'}`,
      -- wait: `C ≥ 1` so `C^{m - m'} ≥ 1`, hence `P'^{1/m'} ≤ gm`, hence `C * P'^{1/m'} ≤ C * gm ≤ eps * C * gm`!!
      have htail_prod : (C * gm) ^ (m - m') ≤
          ∏ j : Fin (m - m'), (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ) := by
        have hpt : ∀ j : Fin (m - m'), C * gm ≤ (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ) := fun j => by
          have hj : g0 ≤ eps * (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ) :=
            htail_ge (m' + j.val) (by omega) (by omega)
          have heps_pos : 0 < eps := by
            dsimp only [eps]
            have h0 : (0 : ℝ) < 1 / (2 : ℝ) ^ E := one_div_pos.mpr (two_pow_pos_R E)
            linarith
          nlinarith
        calc (C * gm) ^ (m - m') = ∏ _j : Fin (m - m'), (C * gm) := by simp
          _ ≤ ∏ j : Fin (m - m'), (gsSqQ B (pos + (m' + j.val)) (by omega) : ℝ) :=
              prod_le_prod_nn_g _ _ _ (fun _ _ => by positivity) (fun j _ => hpt j)
      have hgm_pow : gm ^ m = ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
        dsimp only [gm]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
            show (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 by field_simp [hm_pos.ne'], Real.rpow_one]
      have hP'_le : P' ≤ gm ^ m' := by
        have hCpow : (1 : ℝ) ≤ C ^ (m - m') := one_le_pow₀ hC_ge1
        have h1 : P' * (C * gm) ^ (m - m') ≤ gm ^ m := by
          rw [hgm_pow, hprod_split]
          exact mul_le_mul_of_nonneg_left htail_prod hP'_pos.le
        have h2 : P' * gm ^ (m - m') ≤ P' * (C * gm) ^ (m - m') := by
          rw [mul_pow]
          have : gm ^ (m - m') ≤ C ^ (m - m') * gm ^ (m - m') := by
            have := mul_le_mul_of_nonneg_right hCpow (pow_nonneg hgm_pos.le (m - m'))
            linarith
          exact mul_le_mul_of_nonneg_left this hP'_pos.le
        have h3 : P' * gm ^ (m - m') ≤ gm ^ m' * gm ^ (m - m') := by
          rw [← pow_add, show m' + (m - m') = m by omega]; exact h2.trans h1
        exact le_of_mul_le_mul_right h3 (pow_pos hgm_pos (m - m'))
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hP'_rpow : P' ^ ((1 : ℝ) / (m' : ℝ)) ≤ gm := by
        have h1 := Real.rpow_le_rpow hP'_pos.le hP'_le (by positivity : (0 : ℝ) ≤ 1 / (m' : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hgm_pos.le,
            show (m' : ℝ) * (1 / (m' : ℝ)) = 1 by field_simp [hm'_pos.ne'], Real.rpow_one] at h1
        exact h1
      have hC_rpow : C * P' ^ ((1 : ℝ) / (m' : ℝ)) ≤ eps * C * gm := by
        have h1 : C * P' ^ ((1 : ℝ) / (m' : ℝ)) ≤ C * gm :=
          mul_le_mul_of_nonneg_left hP'_rpow (by linarith)
        have h2 : (1 : ℝ) ≤ eps := by
          dsimp only [eps]
          have h0 : (0 : ℝ) < 1 / (2 : ℝ) ^ E := one_div_pos.mpr (two_pow_pos_R E)
          linarith
        have h3 : C * gm ≤ eps * (C * gm) := by nlinarith [mul_pos (by linarith : 0 < C) hgm_pos]
        linarith
      exact hmin_le.trans ((min_le_right _ _).trans hC_rpow)

theorem oracleTrim_blichfeldt_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm2 : 2 ≤ m) (hm44 : m ≤ 44) (hstop : pos + m ≤ k) :
    let m' := oracleTrim D pos m
    let gm := (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
    (m' = 1 → (gsSqQ B pos (by omega) : ℝ) ≤
      (1 + 1 / (2 : ℝ) ^ 190) * ((blichNum44 m : ℝ) / 10000) * gm) ∧
    (2 ≤ m' → min (gsSqQ B pos (by omega) : ℝ)
        (blichConst m' * (∏ u : Fin m', (gsSqQ B (pos + u.val) (by have := oracleTrim_le D pos m; omega) : ℝ)) ^
          ((1 : ℝ) / (m' : ℝ))) ≤
      (1 + 1 / (2 : ℝ) ^ 190) * ((blichNum44 m : ℝ) / 10000) * gm) :=
  oracleTrim_blichfeldt_le_gen rfl hk inv hm2 hm44 hstop

-- =====================================================================
-- 3. Backward-Induction Coordinate Bound (`|c u| ≤ 2^36`, `∑ |c u| ≤ 2^38`)
-- =====================================================================

/-- Backward-induction coordinate bound for any vector `c : Fin m' → ℤ` in a trimmed block
with `projSqNormQ B pos m' hstop' c ≤ 2 * gsSqQ B pos`:
`∀ u, |c u| ≤ 2^36` and `∑ u, (c u).natAbs ≤ 2^38`. -/
theorem projSqNormQ_coord_bound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hm'2 : 2 ≤ oracleTrim D pos m)
    (c : Fin (oracleTrim D pos m) → Int)
    (hnorm : projSqNormQ B pos (oracleTrim D pos m) (by have := oracleTrim_le D pos m; omega) c ≤
      2 * gsSqQ B pos (by have := oracleTrim_le D pos m; omega)) :
    (∀ u : Fin (oracleTrim D pos m), |c u| ≤ (2 : Int) ^ 36) ∧
    (∑ u : Fin (oracleTrim D pos m), (c u).natAbs) ≤ 2 ^ 38 := by
  let m' := oracleTrim D pos m
  have hm'_le : m' ≤ m := oracleTrim_le D pos m
  have hm'44 : m' ≤ 44 := by unfold AS18_BETA at hm; omega
  -- Step 1: for each `u < m'`, `|c u + ∑_{j > u} c j * gsMuQ (pos+j) (pos+u)| ≤ 1024`
  have hstep : ∀ u : Fin m',
      |(c u : ℚ)| ≤ 1024 + (501 / 1000 : ℚ) *
        ∑ j : Fin m', if u.val < j.val then |(c j : ℚ)| else 0 := by
    intro u
    have hterm : ((c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
          (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0) ^ 2 *
          gsSqQ B (pos + u.val) (by omega) ≤ 2 * gsSqQ B pos (by omega) := by
      have hsingle : ((c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
            (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0) ^ 2 *
            gsSqQ B (pos + u.val) (by omega) ≤
          projSqNormQ B pos m' (by omega) c := by
        unfold projSqNormQ
        exact Finset.single_le_sum (fun w _ => mul_nonneg (sq_nonneg _)
          (bStar_props B inv.hdet (pos + w.val) (by omega)).2.1.le) (Finset.mem_univ u)
      exact hsingle.trans hnorm
    have hgs_u : 0 < gsSqQ B (pos + u.val) (by omega) := (bStar_props B inv.hdet (pos + u.val) (by omega)).2.1
    have hrat := oracleTrim_gsSqQ_ratio hk inv hm hstop hm'2 u.val 0 u.isLt (by omega)
    simp only [add_zero] at hrat
    have hsq_le : ((c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
          (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0) ^ 2 ≤
        (1024 : ℚ) ^ 2 := by
      have h1 : 2 * gsSqQ B pos (by omega) ≤ (1024 : ℚ) ^ 2 * gsSqQ B (pos + u.val) (by omega) := by
        have h20 : 2 * (2 : ℚ) ^ 19 = (1024 : ℚ) ^ 2 := by norm_num
        nlinarith
      exact le_of_mul_le_mul_right (hterm.trans h1) hgs_u
    have habs_comb : |(c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
          (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0| ≤ 1024 := by
      have : |(c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
            (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0| ^ 2 ≤ (1024 : ℚ) ^ 2 := by
        rw [sq_abs]; exact hsq_le
      nlinarith [abs_nonneg ((c u : ℚ) + ∑ j : Fin m', if u.val < j.val then
          (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0)]
    have hsum_abs : |∑ j : Fin m', if u.val < j.val then
          (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0| ≤
        (501 / 1000 : ℚ) * ∑ j : Fin m', if u.val < j.val then |(c j : ℚ)| else 0 := by
      calc |∑ j : Fin m', if u.val < j.val then
              (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0|
          ≤ ∑ j : Fin m', |if u.val < j.val then
              (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m', (501 / 1000 : ℚ) * (if u.val < j.val then |(c j : ℚ)| else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hlt
            · rw [abs_mul]
              have hmu := inv.hmu (pos + j.val) (pos + u.val) (by omega) (by omega)
              have := mul_le_mul_of_nonneg_left hmu (abs_nonneg (c j : ℚ))
              linarith
            · simp
        _ = (501 / 1000 : ℚ) * ∑ j : Fin m', if u.val < j.val then |(c j : ℚ)| else 0 :=
            (Finset.mul_sum _ _ _).symm
    have htri := abs_sub_abs_le_abs_add (c u : ℚ)
      (∑ j : Fin m', if u.val < j.val then
        (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0)
    linarith
  -- Step 2: backward induction on suffix sums `S r = ∑_{j ≥ m' - r} |c j|`
  have hsuf : ∀ r ≤ m',
      (∑ j : Fin m', if m' - r ≤ j.val then |(c j : ℚ)| else 0) ≤
        2048 * ((1501 / 1000 : ℚ) ^ r - 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : ∀ j : Fin m', ¬ (m' - 0 ≤ j.val) := fun j => by have := j.isLt; omega
      simp only [h0, ↓reduceIte, Finset.sum_const_zero, pow_zero, sub_self, mul_zero, le_rfl]
    | succ r ih =>
      intro hr
      let u0 : Fin m' := ⟨m' - (r + 1), by omega⟩
      have hsplit : (∑ j : Fin m', if m' - (r + 1) ≤ j.val then |(c j : ℚ)| else 0) =
          |(c u0 : ℚ)| + ∑ j : Fin m', if u0.val < j.val then |(c j : ℚ)| else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        have hself : (if m' - (r + 1) ≤ u0.val then |(c u0 : ℚ)| else 0) = |(c u0 : ℚ)| := by
          simp [u0]
        rw [hself]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        have hself2 : (if u0.val < u0.val then |(c u0 : ℚ)| else 0) = 0 := by simp
        rw [hself2, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ m' - (r + 1) := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hlt : u0.val < j.val
        · rw [if_pos (by simp [u0] at hlt; omega), if_pos hlt]
        · rw [if_neg (by simp [u0] at hlt; omega), if_neg hlt]
      have htail_eq : (∑ j : Fin m', if u0.val < j.val then |(c j : ℚ)| else 0) =
          ∑ j : Fin m', if m' - r ≤ j.val then |(c j : ℚ)| else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : u0.val < j.val ↔ m' - r ≤ j.val := by simp [u0]; omega
        simp [hiff]
      have hu0 := hstep u0
      have hih := ih (by omega)
      rw [hsplit, htail_eq]
      rw [htail_eq] at hu0
      have hpow_step : 2048 * ((1501 / 1000 : ℚ) ^ (r + 1) - 1) =
          (1501 / 1000 : ℚ) * (2048 * ((1501 / 1000 : ℚ) ^ r - 1)) + 1026048 / 1000 := by
        rw [pow_succ]; ring
      linarith
  have htot : (∑ j : Fin m', |(c j : ℚ)|) ≤ 2048 * ((1501 / 1000 : ℚ) ^ m' - 1) := by
    have h1 := hsuf m' le_rfl
    have h2 : (∑ j : Fin m', if m' - m' ≤ j.val then |(c j : ℚ)| else 0) = ∑ j : Fin m', |(c j : ℚ)| := by
      refine Finset.sum_congr rfl fun j _ => by simp
    rwa [h2] at h1
  have hnum44 : 2048 * ((1501 / 1000 : ℚ) ^ 44 - 1) ≤ (2 : ℚ) ^ 38 := by norm_num
  have hnum43 : 1024 + (501 / 1000 : ℚ) * (2048 * ((1501 / 1000 : ℚ) ^ 43 - 1)) ≤ (2 : ℚ) ^ 36 := by
    norm_num
  have hpow_le44 : (1501 / 1000 : ℚ) ^ m' ≤ (1501 / 1000 : ℚ) ^ 44 :=
    pow_le_pow_right₀ (by norm_num) hm'44
  constructor
  · intro u
    have hu := hstep u
    have htail_le : (∑ j : Fin m', if u.val < j.val then |(c j : ℚ)| else 0) ≤
        2048 * ((1501 / 1000 : ℚ) ^ (m' - 1 - u.val) - 1) := by
      have h1 := hsuf (m' - 1 - u.val) (by omega)
      have h2 : (∑ j : Fin m', if u.val < j.val then |(c j : ℚ)| else 0) =
          ∑ j : Fin m', if m' - (m' - 1 - u.val) ≤ j.val then |(c j : ℚ)| else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : u.val < j.val ↔ m' - (m' - 1 - u.val) ≤ j.val := by omega
        simp [this]
      rwa [h2]
    have hpow43 : (1501 / 1000 : ℚ) ^ (m' - 1 - u.val) ≤ (1501 / 1000 : ℚ) ^ 43 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : |(c u : ℚ)| ≤ (2 : ℚ) ^ 36 := by linarith
    have hq' : ((|c u| : Int) : ℚ) ≤ (((2 : Int) ^ 36 : Int) : ℚ) := by push_cast; exact hq
    exact (Int.cast_le (R := ℚ)).mp hq'
  · have hq : (∑ u : Fin m', ((c u).natAbs : ℚ)) ≤ (2 : ℚ) ^ 38 := by
      have heq : (∑ u : Fin m', ((c u).natAbs : ℚ)) = ∑ u : Fin m', |(c u : ℚ)| := by
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Int.cast_abs, ← Int.cast_natCast (R := ℚ), Int.natCast_natAbs]
      rw [heq]; linarith
    have hq' : (((∑ u : Fin m', (c u).natAbs : Nat) : ℚ)) ≤ (((2 ^ 38 : Nat) : ℚ)) := by
      push_cast; exact hq
    exact (Nat.cast_le (α := ℚ)).mp hq'

-- =====================================================================
-- 4. Projected-Block Matrix `projBlockMat`, Shortest Vector `v*`, & Ladder
-- =====================================================================

/-- Upper-triangular projected-block basis matrix `R : Matrix (Fin m') (Fin m') ℝ`
on `[pos, pos + m')`, satisfying `vecNormSqR R c = (projSqNormQ B pos m' hstop' c : ℝ)`. -/
noncomputable def projBlockMat {k : Nat} (B : Fin k → Fin k → Int)
    (pos m' : Nat) (hstop' : pos + m' ≤ k) : Matrix (Fin m') (Fin m') ℝ :=
  Matrix.of fun u j =>
    if u.val = j.val then Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ)
    else if u.val < j.val then
      (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) *
        Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ)
    else 0

theorem projBlockMat_det_ne_zero {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {pos m' : Nat} (hstop' : pos + m' ≤ k) :
    (projBlockMat B pos m' hstop').det ≠ 0 := by
  have hb := bStar_props B hdet
  have htri : (projBlockMat B pos m' hstop').BlockTriangular id := by
    intro u j huj; simp only [id_eq] at huj
    have hne : u.val ≠ j.val := fun h => absurd (Fin.ext h) (ne_of_gt huj)
    have hnl : ¬ u.val < j.val := not_lt.mpr (le_of_lt huj)
    simp only [projBlockMat, Matrix.of_apply, if_neg hne, if_neg hnl]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine (Finset.prod_pos fun u _ => ?_).ne'
  simp only [projBlockMat, Matrix.of_apply, ↓reduceIte]
  exact Real.sqrt_pos.mpr (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1)

theorem vecNormSqR_projBlockMat_eq {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {pos m' : Nat} (hstop' : pos + m' ≤ k)
    (c : Fin m' → Int) :
    vecNormSqR (projBlockMat B pos m' hstop') c = (projSqNormQ B pos m' hstop' c : ℝ) := by
  have hb := bStar_props B hdet
  unfold vecNormSqR projSqNormQ
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  have hrow : (∑ j : Fin m', projBlockMat B pos m' hstop' u j * (c j : ℝ)) =
      ((c u : ℝ) + ∑ j : Fin m', if u.val < j.val then
        (c j : ℝ) * (gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) : ℝ) else 0) *
      Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
    simp only [projBlockMat, Matrix.of_apply]
    rw [add_mul, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hself : (if u.val = u.val then Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ) else
        if u.val < u.val then (gsMuQ B (pos + u.val) (pos + u.val) (by omega) (by omega) : ℝ) *
          Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ) else 0) * (c u : ℝ) =
        (c u : ℝ) * Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ) := by simp [mul_comm]
    rw [hself]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hz : (if u.val < u.val then (c u : ℝ) * (gsMuQ B (pos + u.val) (pos + u.val) (by omega) (by omega) : ℝ)
        else 0) * Real.sqrt (gsSqQ B (pos + u.val) (by omega) : ℝ) = 0 := by simp
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : u.val ≠ j.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    by_cases hlt : u.val < j.val <;> simp [hne, hlt] <;> ring
  rw [hrow, mul_pow, Real.sq_sqrt (by exact_mod_cast (hb (pos + u.val) (by omega)).2.1.le)]
  congr 3
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Existence of a true shortest nonzero vector `v* : Fin m' → ℤ` in the trimmed projected block,
achieving both `∀ c ≠ 0, vecNormSqR R v* ≤ vecNormSqR R c` and the Blichfeldt upper bound,
with lower bound `vecNormSqR R v* ≥ (gsSqQ B pos) / 2^19`. -/
theorem exists_shortest_proj_vec {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 64) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm : m ≤ AS18_BETA) (hstop : pos + m ≤ k)
    (hm'2 : 2 ≤ oracleTrim D pos m) :
    let m' := oracleTrim D pos m
    let hstop' : pos + m' ≤ k := by have := oracleTrim_le D pos m; omega
    let R := projBlockMat B pos m' hstop'
    ∃ v : Fin m' → Int, v ≠ 0 ∧
      (∀ c : Fin m' → Int, c ≠ 0 → vecNormSqR R v ≤ vecNormSqR R c) ∧
      vecNormSqR R v ≤ (gsSqQ B pos (by omega) : ℝ) ∧
      vecNormSqR R v ≤ blichConst m' *
        (∏ u : Fin m', (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m' : ℝ)) ∧
      (gsSqQ B pos (by omega) : ℝ) / (2 : ℝ) ^ 19 ≤ vecNormSqR R v ∧
      (∀ u : Fin m', |v u| ≤ (2 : Int) ^ 36) := by
  classical
  intro m' hstop' R
  let e0 : Fin m' → Int := fun u => if u.val = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [e0] at this
  have he0_norm : projSqNormQ B pos m' hstop' e0 = gsSqQ B pos (by omega) := by
    unfold projSqNormQ
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [e0, ↓reduceIte, Int.cast_one, add_zero]
      have h0 : (∑ j : Fin m', if (0 : Nat) < j.val then
          ((if j.val = 0 then (1 : Int) else 0 : Int) : ℚ) *
            gsMuQ B (pos + j.val) pos (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by split_ifs with h1 h2 <;> [omega; simp; rfl]
      rw [h0, add_zero, one_pow, one_mul]
    · intro u _ hne
      have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
      have h0 : (∑ j : Fin m', if u.val < j.val then
          ((if j.val = 0 then (1 : Int) else 0 : Int) : ℚ) *
            gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by split_ifs with h1 h2 <;> [omega; simp; rfl]
      dsimp only [e0]
      rw [if_neg hu0, Int.cast_zero, zero_add, h0, sq, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Finite box of all `c : Fin m' → Int` with `|c u| ≤ 2^36`
  let box : Finset (Fin m' → Int) :=
    (Fintype.piFinset fun _ : Fin m' => Finset.Icc (-(2 : Int) ^ 36) ((2 : Int) ^ 36)).filter
      (fun c => c ≠ 0 ∧ projSqNormQ B pos m' hstop' c ≤ gsSqQ B pos (by omega))
  have he0_mem : e0 ∈ box := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun u => Finset.mem_Icc.mpr ?_, he0_ne, he0_norm.le⟩
    dsimp only [e0]; split_ifs <;> norm_num
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image box (fun c => projSqNormQ B pos m' hstop' c) ⟨e0, he0_mem⟩
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hv_mem
  obtain ⟨hv_box, hv_ne, hv_le_gs⟩ := hv_mem
  have hv_all : ∀ c : Fin m' → Int, c ≠ 0 → projSqNormQ B pos m' hstop' v ≤ projSqNormQ B pos m' hstop' c := by
    intro c hc_ne
    by_cases hle : projSqNormQ B pos m' hstop' c ≤ gsSqQ B pos (by omega)
    · have hc_cb := (projSqNormQ_coord_bound hk inv hm hstop hm'2 c (by
        have hpos := (bStar_props B inv.hdet pos (by omega)).2.1; linarith)).1
      have hc_mem : c ∈ box := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun u => Finset.mem_Icc.mpr (abs_le.mp (hc_cb u)), hc_ne, hle⟩
      exact hv_min c hc_mem
    · linarith
  obtain ⟨cbl, hcbl_ne, hcbl_le⟩ := exists_short_proj_blichfeldt B inv.hdet (by omega : 1 ≤ m') hstop'
  -- Lower bound `gsSqQ pos / 2^19 ≤ projSqNormQ v`: pick largest nonzero coordinate `u*` of `v`!
  have hv_lb : (gsSqQ B pos (by omega) : ℝ) / (2 : ℝ) ^ 19 ≤ vecNormSqR R v := by
    have hex : ∃ u : Fin m', v u ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    let S : Finset (Fin m') := Finset.univ.filter (fun u => v u ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨u, hu⟩ := hex; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    let uMax : Fin m' := S.max' hSne
    have huMax_ne : v uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have huMax_gt : ∀ j : Fin m', uMax.val < j.val → v j = 0 := fun j hj => by
      by_contra hne
      have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact absurd hle (not_le_of_gt hj)
    have hterm_ge : gsSqQ B (pos + uMax.val) (by omega) ≤ projSqNormQ B pos m' hstop' v := by
      have hsingle : ((v uMax : ℚ) + ∑ j : Fin m', if uMax.val < j.val then
            (v j : ℚ) * gsMuQ B (pos + j.val) (pos + uMax.val) (by omega) (by omega) else 0) ^ 2 *
            gsSqQ B (pos + uMax.val) (by omega) ≤ projSqNormQ B pos m' hstop' v := by
        unfold projSqNormQ
        exact Finset.single_le_sum (fun w _ => mul_nonneg (sq_nonneg _)
          (bStar_props B inv.hdet (pos + w.val) (by omega)).2.1.le) (Finset.mem_univ uMax)
      have htail0 : (∑ j : Fin m', if uMax.val < j.val then
          (v j : ℚ) * gsMuQ B (pos + j.val) (pos + uMax.val) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          split_ifs with hlt
          · rw [huMax_gt j hlt]; simp
          · rfl
      rw [htail0, add_zero] at hsingle
      have hv1 : (1 : ℚ) ≤ (v uMax : ℚ) ^ 2 := by
        have h1 : (1 : Int) ≤ v uMax * v uMax := by
          rcases lt_or_gt_of_ne huMax_ne with hlt | hgt <;> nlinarith
        have h1q : (1 : ℚ) ≤ (v uMax : ℚ) * (v uMax : ℚ) := by exact_mod_cast h1
        rwa [sq]
      have hgs_u := (bStar_props B inv.hdet (pos + uMax.val) (by omega)).2.1
      nlinarith
    have hrat := oracleTrim_gsSqQ_ratio hk inv hm hstop hm'2 uMax.val 0 uMax.isLt (by omega)
    simp only [add_zero] at hrat
    have hq : gsSqQ B pos (by omega) / (2 : ℚ) ^ 19 ≤ projSqNormQ B pos m' hstop' v := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 19)]
      nlinarith
    rw [vecNormSqR_projBlockMat_eq B inv.hdet]
    exact_mod_cast hq
  refine ⟨v, hv_ne, fun c hc => ?_, ?_, ?_, hv_lb, fun u => abs_le.mpr (Finset.mem_Icc.mp (hv_box u))⟩
  · rw [vecNormSqR_projBlockMat_eq B inv.hdet, vecNormSqR_projBlockMat_eq B inv.hdet]
    exact_mod_cast hv_all c hc
  · rw [vecNormSqR_projBlockMat_eq B inv.hdet]
    exact_mod_cast hv_le_gs
  · rw [vecNormSqR_projBlockMat_eq B inv.hdet]
    have h1 : (projSqNormQ B pos m' hstop' v : ℝ) ≤ (projSqNormQ B pos m' hstop' cbl : ℝ) := by
      exact_mod_cast hv_all cbl hcbl_ne
    exact h1.trans hcbl_le

/-- **Ladder Existence (`∃ l < 4, ∃ t < 28`)**:
For any `dmax ∈ (0, 2^550]`, `λ_1^2 ∈ [dmax / (2^384 * 2^20), 2 * dmax / 2^384]` and `2 ≤ m' ≤ 44`,
there exist `l < 4` and `t < 28` such that the Gaussian width `s_{l, t}` defined by
`pi_l = Nat.iterate oracleScalePi l (oracleInitPi dmax)` and `s_l = √(π * 2^192 / pi_l)`
satisfies:
`(32 / ((6 / 5 : ℝ) * (m' : ℝ))) * lam1_sq ≤ (s_l / (Real.sqrt 2) ^ t) ^ 2 ∧
 (s_l / (Real.sqrt 2) ^ t) ^ 2 ≤ (32 / (m' : ℝ)) * lam1_sq`! -/
private theorem exists_as18_ladder_gen {P192 P384 P512 P550 : Nat} (h192 : P192 = 192) (h384 : P384 = FP_P) (h512 : P512 = 512) (h550 : P550 = 550) {dmax : Int} {m' : Nat} {lam1_sq : ℝ}
    (hdmax_pos : 0 < dmax) (hdmax_ub : (dmax : ℝ) ≤ (2 : ℝ) ^ P550)
    (hm'2 : 2 ≤ m') (hm'44 : m' ≤ 44)
    (hlam_lo : ((dmax : ℝ) / (2 : ℝ) ^ P384) / (2 : ℝ) ^ 20 ≤ lam1_sq)
    (hlam_hi : lam1_sq ≤ 2 * ((dmax : ℝ) / (2 : ℝ) ^ P384)) :
    let pi0 := oracleInitPi dmax
    ∃ l < AS18_ORACLE_LADDERS, ∃ t < AS18_T,
      let pi_l := Nat.iterate oracleScalePi l pi0
      0 < pi_l ∧
      let s_l := Real.sqrt (Real.pi * (2 : ℝ) ^ P192 / (pi_l : ℝ))
      (32 / ((6 / 5 : ℝ) * (m' : ℝ))) * lam1_sq ≤ (s_l / (Real.sqrt 2) ^ t) ^ 2 ∧
      (s_l / (Real.sqrt 2) ^ t) ^ 2 ≤ (32 / (m' : ℝ)) * lam1_sq := by
  intro pi0
  have hd_pos : (0 : ℝ) < (dmax : ℝ) := by exact_mod_cast hdmax_pos
  have hd_toNat : (dmax.toNat : ℝ) = (dmax : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdmax_pos.le
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hW64_val : (AS18_PI81_W64 : ℝ) = 715458711908851584 := by
    unfold AS18_PI81_W64 AS18_PI81_HI AS18_PI81_LO; norm_num
  have hW64_lo : (2 : ℝ) ^ 59 ≤ (AS18_PI81_W64 : ℝ) := by rw [hW64_val]; norm_num
  have hW64_pi_lo : Real.pi / 81 * (2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19) ≤ (AS18_PI81_W64 : ℝ) := by
    rw [hW64_val]
    have hpi_hi2 : Real.pi ≤ (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
    have hnum : (3.141593 : ℝ) / 81 * ((2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) ≤ 715458711908851584 := by norm_num
    have h1 : Real.pi / 81 * ((2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) ≤
        (3.141593 : ℝ) / 81 * ((2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi_hi2 (by norm_num)) (by norm_num)
    rw [mul_assoc]; exact h1.trans hnum
  have hW64_pi_hi : (AS18_PI81_W64 : ℝ) ≤ Real.pi / 80 * (2 : ℝ) ^ 64 := by
    rw [hW64_val]
    have hnum : (715458711908851584 : ℝ) ≤ (3.14159 : ℝ) / 80 * (2 : ℝ) ^ 64 := by norm_num
    have h1 : (3.14159 : ℝ) / 80 * (2 : ℝ) ^ 64 ≤ Real.pi / 80 * (2 : ℝ) ^ 64 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi_lo.le (by norm_num)) (by norm_num)
    exact hnum.trans h1
  -- Bound `pi0 = floor(AS18_PI81_W64 * 2^512 / dmax.toNat)`
  have hpi0_div_le : (pi0 : ℝ) ≤ (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) := by
    rw [le_div_iff₀ hd_pos, ← hd_toNat]
    have h1 : pi0 * dmax.toNat ≤ AS18_PI81_W64 * 2 ^ P512 := by rw [h512]; exact Nat.div_mul_le_self _ _
    have h2 : ((pi0 * dmax.toNat : Nat) : ℝ) ≤ ((AS18_PI81_W64 * 2 ^ P512 : Nat) : ℝ) := Nat.cast_le.mpr h1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
  have hpi0_div_ge : (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) - 1 ≤ (pi0 : ℝ) := by
    have hlt : AS18_PI81_W64 * 2 ^ P512 < (pi0 + 1) * dmax.toNat := by
      have hd_nat : 0 < dmax.toNat := by omega
      have hdiv := Nat.div_add_mod (AS18_PI81_W64 * 2 ^ P512) dmax.toNat
      have hpi0_eq : pi0 = (AS18_PI81_W64 * 2 ^ P512) / dmax.toNat := by rw [h512]; rfl
      have hmod := Nat.mod_lt (AS18_PI81_W64 * 2 ^ P512) hd_nat
      rw [← hpi0_eq, Nat.mul_comm dmax.toNat pi0] at hdiv
      have hmul : (pi0 + 1) * dmax.toNat = pi0 * dmax.toNat + dmax.toNat := by ring
      omega
    have h2 : ((AS18_PI81_W64 * 2 ^ P512 : Nat) : ℝ) ≤ (((pi0 + 1) * dmax.toNat : Nat) : ℝ) :=
      Nat.cast_le.mpr hlt.le
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hd_toNat] at h2
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith
  have hpi0_ge_21 : (2 : ℝ) ^ 20 ≤ (pi0 : ℝ) := by
    have hrat : (2 : ℝ) ^ 21 ≤ (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hpow : (2 : ℝ) ^ 21 * (2 : ℝ) ^ P550 = (2 : ℝ) ^ 59 * (2 : ℝ) ^ P512 := by
        rw [← pow_add, ← pow_add, show 21 + P550 = 59 + P512 by omega]
      have h1 : (2 : ℝ) ^ 21 * (dmax : ℝ) ≤ (2 : ℝ) ^ 21 * (2 : ℝ) ^ P550 :=
        mul_le_mul_of_nonneg_left hdmax_ub (by norm_num)
      have h2 : (2 : ℝ) ^ 59 * (2 : ℝ) ^ P512 ≤ (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 :=
        mul_le_mul_of_nonneg_right hW64_lo (two_pow_pos_R P512).le
      exact (h1.trans_eq hpow).trans h2
    have h20 : (2 : ℝ) ^ 20 + 1 ≤ (2 : ℝ) ^ 21 := by norm_num
    linarith
  -- Relative bounds on `s_0^2 = π * 2^192 / pi0` vs `81 * (dmax / 2^384)`
  set dQ : ℝ := (dmax : ℝ) / (2 : ℝ) ^ P384
  have hdQ_pos : 0 < dQ := div_pos hd_pos (by positivity)
  have hpi0_pos_R : (0 : ℝ) < (pi0 : ℝ) := lt_of_lt_of_le (by positivity) hpi0_ge_21
  have hpi0_pos : 0 < pi0 := by exact_mod_cast hpi0_pos_R
  have hpow576 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ P512 = (2 : ℝ) ^ P192 * (2 : ℝ) ^ P384 := by
    rw [← pow_add, ← pow_add, show 64 + P512 = P192 + P384 by unfold FP_P at h384; omega]
  have hpi0_upper : (pi0 : ℝ) ≤ (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by
    have h1 : (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) ≤
        (Real.pi / 80 * (2 : ℝ) ^ 64) * (2 : ℝ) ^ P512 / (dmax : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW64_pi_hi (two_pow_pos_R P512).le) hd_pos.le
    have heq : (Real.pi / 80 * (2 : ℝ) ^ 64) * (2 : ℝ) ^ P512 / (dmax : ℝ) =
        (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by
      dsimp only [dQ]
      rw [mul_assoc (Real.pi / 80), hpow576]
      have hP : (2 : ℝ) ^ P384 ≠ 0 := (two_pow_pos_R P384).ne'
      field_simp [hd_pos.ne', hP]
    linarith
  have hpi0_lower : (Real.pi * (2 : ℝ) ^ P192) / (81 * dQ) * (1 - 1 / (2 : ℝ) ^ 18) ≤ (pi0 : ℝ) := by
    set M := (Real.pi * (2 : ℝ) ^ P192) / (81 * dQ)
    have hP512 : (0 : ℝ) < (2 : ℝ) ^ P512 := two_pow_pos_R P512
    have h1 : (Real.pi / 81 * (2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) * (2 : ℝ) ^ P512 / (dmax : ℝ) ≤
        (AS18_PI81_W64 : ℝ) * (2 : ℝ) ^ P512 / (dmax : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW64_pi_lo hP512.le) hd_pos.le
    have heq : (Real.pi / 81 * (2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) * (2 : ℝ) ^ P512 / (dmax : ℝ) =
        M * (1 - 1 / (2 : ℝ) ^ 19) := by
      dsimp only [M, dQ]
      have hP : (2 : ℝ) ^ P384 ≠ 0 := (two_pow_pos_R P384).ne'
      calc (Real.pi / 81 * (2 : ℝ) ^ 64 * (1 - 1 / (2 : ℝ) ^ 19)) * (2 : ℝ) ^ P512 / (dmax : ℝ)
          = (Real.pi / 81 * ((2 : ℝ) ^ 64 * (2 : ℝ) ^ P512)) * (1 - 1 / (2 : ℝ) ^ 19) / (dmax : ℝ) := by ring
        _ = (Real.pi / 81 * ((2 : ℝ) ^ P192 * (2 : ℝ) ^ P384)) * (1 - 1 / (2 : ℝ) ^ 19) / (dmax : ℝ) := by rw [hpow576]
        _ = Real.pi * (2 : ℝ) ^ P192 / (81 * ((dmax : ℝ) / (2 : ℝ) ^ P384)) * (1 - 1 / (2 : ℝ) ^ 19) := by
            field_simp [hd_pos.ne', hP]
    rw [heq] at h1
    have hM_ge : (2 : ℝ) ^ 19 ≤ M := by
      have h80 : M * (81 / 80) = (Real.pi * (2 : ℝ) ^ P192) / (80 * dQ) := by dsimp only [M]; ring
      have hle : (2 : ℝ) ^ 20 ≤ M * (81 / 80) := by rw [h80]; exact hpi0_ge_21.trans hpi0_upper
      have h20 : (2 : ℝ) ^ 19 * (81 / 80) ≤ (2 : ℝ) ^ 20 := by norm_num
      linarith
    have hM19 : (1 : ℝ) ≤ M * (1 / (2 : ℝ) ^ 19) := by linarith
    have hsub : M * (1 - 1 / (2 : ℝ) ^ 19) - M * (1 - 1 / (2 : ℝ) ^ 18) = M * (1 / (2 : ℝ) ^ 19) := by ring
    linarith
  clear hW64_val hW64_lo hW64_pi_lo hW64_pi_hi hpi0_div_le hpi0_div_ge hpow576
  -- Now track `pi_l = Nat.iterate oracleScalePi l pi0` for `l ∈ 0..3`:
  -- Step ratio of `oracleScalePi`: `pi * (4871/4096) - 1 ≤ oracleScalePi pi ≤ pi * (4871/4096)`
  have hscale : ∀ p : Nat, (2 : ℝ) ^ 20 ≤ (p : ℝ) →
      (p : ℝ) * (4871 / 4096 : ℝ) * (1 - 1 / (2 : ℝ) ^ 20) ≤ (oracleScalePi p : ℝ) ∧
      (oracleScalePi p : ℝ) ≤ (p : ℝ) * (4871 / 4096 : ℝ) := by
    intro p hp
    unfold oracleScalePi
    have hhi : ((p * 4871 / 4096 : Nat) : ℝ) ≤ (p : ℝ) * (4871 / 4096 : ℝ) := by
      have h1 : (p * 4871 / 4096) * 4096 ≤ p * 4871 := Nat.div_mul_le_self _ _
      have h2 : (((p * 4871 / 4096) * 4096 : Nat) : ℝ) ≤ ((p * 4871 : Nat) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2; linarith
    have hlo : (p : ℝ) * (4871 / 4096 : ℝ) - 1 ≤ ((p * 4871 / 4096 : Nat) : ℝ) := by
      have h1 : p * 4871 < (p * 4871 / 4096 + 1) * 4096 := by
        have := Nat.div_add_mod (p * 4871) 4096
        have := Nat.mod_lt (p * 4871) (by decide : 0 < 4096)
        omega
      have h2 : ((p * 4871 : Nat) : ℝ) ≤ (((p * 4871 / 4096 + 1) * 4096 : Nat) : ℝ) := Nat.cast_le.mpr h1.le
      push_cast at h2; linarith
    refine ⟨?_, hhi⟩
    have h1 : (2 : ℝ) ^ 20 ≤ (p : ℝ) * (4871 / 4096 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ (p : ℝ) * (4871 / 4096 : ℝ) * (1 / (2 : ℝ) ^ 20) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 20)
      linarith
    linarith
  -- Define `val (k : Nat) = pi_(k % 4) * 2^(k / 4)` for `k = 0 .. 111` (28 * 4 = 112 steps!).
  -- Note `(s_l / √2^t)^2 = π * 2^192 / (pi_l * 2^t)`.
  -- We want `target := (π * 2^192) / ((32 / m') * lam1_sq)` to lie in `[pi_l * 2^t, (6/5) * pi_l * 2^t]`!
  let val : Nat → ℝ := fun k => ((Nat.iterate oracleScalePi (k % 4) pi0 : Nat) : ℝ) * (2 : ℝ) ^ (k / 4)
  have hsc_step : ∀ p : Nat, (2 : ℝ) ^ 20 ≤ (p : ℝ) → (118 / 100 : ℝ) * (p : ℝ) ≤ (oracleScalePi p : ℝ) := by
    intro p hp
    have h1 := (hscale p hp).1
    have hnum : (118 / 100 : ℝ) ≤ (4871 / 4096 : ℝ) * (1 - 1 / (2 : ℝ) ^ 20) := by norm_num
    have h2 : (118 / 100 : ℝ) * (p : ℝ) ≤ (4871 / 4096 : ℝ) * (1 - 1 / (2 : ℝ) ^ 20) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith
  have hpi1_ge : (118 / 100 : ℝ) * (pi0 : ℝ) ≤ (oracleScalePi pi0 : ℝ) := hsc_step pi0 hpi0_ge_21
  have hpi1_20 : (2 : ℝ) ^ 20 ≤ (oracleScalePi pi0 : ℝ) := by linarith
  have hpi2_ge : (118 / 100 : ℝ) * (oracleScalePi pi0 : ℝ) ≤ (oracleScalePi (oracleScalePi pi0) : ℝ) :=
    hsc_step _ hpi1_20
  have hpi2_20 : (2 : ℝ) ^ 20 ≤ (oracleScalePi (oracleScalePi pi0) : ℝ) := by linarith
  have hpi3_ge : (118 / 100 : ℝ) * (oracleScalePi (oracleScalePi pi0) : ℝ) ≤
      (oracleScalePi (oracleScalePi (oracleScalePi pi0)) : ℝ) := hsc_step _ hpi2_20
  have hpi3_20 : (2 : ℝ) ^ 20 ≤ (oracleScalePi (oracleScalePi (oracleScalePi pi0)) : ℝ) := by linarith
  have hpi3_53 : (164 / 100 : ℝ) * (pi0 : ℝ) ≤ ((Nat.iterate oracleScalePi 3 pi0 : Nat) : ℝ) := by
    change (164 / 100 : ℝ) * (pi0 : ℝ) ≤ (oracleScalePi (oracleScalePi (oracleScalePi pi0)) : ℝ)
    linarith
  -- Wait: 1.18^3 = 1.643032, and we need (5/3 = 1.6667) -> use 1189/1000 = 1.189 (1.189^3 = 1.6809 > 5/3)!
  have hsc_step2 : ∀ p : Nat, (2 : ℝ) ^ 20 ≤ (p : ℝ) → (1189 / 1000 : ℝ) * (p : ℝ) ≤ (oracleScalePi p : ℝ) := by
    intro p hp
    have h1 := (hscale p hp).1
    have hnum : (1189 / 1000 : ℝ) ≤ (4871 / 4096 : ℝ) * (1 - 1 / (2 : ℝ) ^ 20) := by norm_num
    have h2 : (1189 / 1000 : ℝ) * (p : ℝ) ≤ (4871 / 4096 : ℝ) * (1 - 1 / (2 : ℝ) ^ 20) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith
  have hpi3_exact : (5 / 3 : ℝ) * (pi0 : ℝ) ≤ ((Nat.iterate oracleScalePi 3 pi0 : Nat) : ℝ) := by
    change (5 / 3 : ℝ) * (pi0 : ℝ) ≤ (oracleScalePi (oracleScalePi (oracleScalePi pi0)) : ℝ)
    have a1 := hsc_step2 pi0 hpi0_ge_21
    have a2 := hsc_step2 _ hpi1_20
    have a3 := hsc_step2 _ hpi2_20
    linarith
  have hpi_ge20 : ∀ l < 4, (2 : ℝ) ^ 20 ≤ ((Nat.iterate oracleScalePi l pi0 : Nat) : ℝ) := by
    intro l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hpi0_ge_21
    · exact hpi1_20
    · exact hpi2_20
    · exact hpi3_20
  have hstep_ratio : ∀ k < 111, val (k + 1) ≤ (6 / 5 : ℝ) * val k := by
    intro k hk
    dsimp only [val]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hd : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 1 := by omega
      rw [hd, hm, h0, Function.iterate_zero, id_eq, Function.iterate_one]
      have hs := (hscale pi0 hpi0_ge_21).2
      have hle : (oracleScalePi pi0 : ℝ) ≤ (6 / 5 : ℝ) * (pi0 : ℝ) := by linarith
      have hm2 := mul_le_mul_of_nonneg_right hle (pow_pos (by norm_num : (0 : ℝ) < 2) (k / 4)).le
      linarith
    · have hd : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 2 := by omega
      rw [hd, hm, h1, Function.iterate_succ_apply']
      have hs := (hscale _ (hpi_ge20 1 (by omega))).2
      have hle : (oracleScalePi (Nat.iterate oracleScalePi 1 pi0) : ℝ) ≤
          (6 / 5 : ℝ) * ((Nat.iterate oracleScalePi 1 pi0 : Nat) : ℝ) := by linarith
      have hm2 := mul_le_mul_of_nonneg_right hle (pow_pos (by norm_num : (0 : ℝ) < 2) (k / 4)).le
      linarith
    · have hd : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 3 := by omega
      rw [hd, hm, h2, Function.iterate_succ_apply']
      have hs := (hscale _ (hpi_ge20 2 (by omega))).2
      have hle : (oracleScalePi (Nat.iterate oracleScalePi 2 pi0) : ℝ) ≤
          (6 / 5 : ℝ) * ((Nat.iterate oracleScalePi 2 pi0 : Nat) : ℝ) := by linarith
      have hm2 := mul_le_mul_of_nonneg_right hle (pow_pos (by norm_num : (0 : ℝ) < 2) (k / 4)).le
      linarith
    · have hd : (k + 1) / 4 = k / 4 + 1 := by omega
      have hm : (k + 1) % 4 = 0 := by omega
      rw [hd, hm, h3, Function.iterate_zero, id_eq, pow_succ]
      -- `2 * pi0 ≤ (6/5) * pi_3` since `pi_3 ≥ pi0 * (4871/4096)^3 * (1 - 2^-20)^3 > 1.68 * pi0`
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k / 4) := pow_pos (by norm_num) (k / 4)
      have h1 : (pi0 : ℝ) * 2 ≤ (6 / 5 : ℝ) * ((Nat.iterate oracleScalePi 3 pi0 : Nat) : ℝ) := by linarith [hpi3_exact]
      have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
      linarith
  -- Target `T := Real.pi * 2^192 / ((32 / m') * lam1_sq)` satisfies `val 0 ≤ T ≤ val 111`!
  have hlam_pos : 0 < lam1_sq := lt_of_lt_of_le (by positivity) hlam_lo
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  set T : ℝ := Real.pi * (2 : ℝ) ^ P192 / ((32 / (m' : ℝ)) * lam1_sq)
  have hval0_le_T : val 0 ≤ T := by
    dsimp only [val, T]
    simp only [Nat.zero_mod, Nat.zero_div, Function.iterate_zero, id_eq, pow_zero, mul_one]
    have hden : (32 / (m' : ℝ)) * lam1_sq ≤ 80 * dQ := by
      have hm2 : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'2
      have h1 : (32 / (m' : ℝ)) ≤ 16 := by rw [div_le_iff₀ hm'_pos]; linarith
      have h2 : (32 / (m' : ℝ)) * lam1_sq ≤ 16 * (2 * dQ) :=
        mul_le_mul h1 hlam_hi hlam_pos.le (by norm_num)
      linarith
    exact hpi0_upper.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hT_le_val111 : T ≤ val 111 := by
    dsimp only [val, T]
    have h111m : 111 % 4 = 3 := by decide
    have h111d : 111 / 4 = 27 := by decide
    rw [h111m, h111d]
    -- `T ≤ (Real.pi * 2^192) / ((32 / 44) * dQ / 2^20) = (Real.pi * 2^192 / (81 * dQ)) * (81 * 44 / 32 * 2^20)`
    -- while `val 111 ≥ (Real.pi * 2^192 / (81 * dQ)) * (1 - 2^-19) * (5/3) * 2^27`!
    have hpi3 := hpi3_exact
    have hden : (32 / (44 : ℝ)) * (dQ / (2 : ℝ) ^ 20) ≤ (32 / (m' : ℝ)) * lam1_sq := by
      have hm44 : (m' : ℝ) ≤ 44 := by exact_mod_cast hm'44
      have h1 : (32 / (44 : ℝ)) ≤ 32 / (m' : ℝ) := div_le_div_of_nonneg_left (by norm_num) hm'_pos hm44
      exact mul_le_mul h1 hlam_lo (by positivity) (by positivity)
    have hT_ub : Real.pi * (2 : ℝ) ^ P192 / ((32 / (m' : ℝ)) * lam1_sq) ≤
        Real.pi * (2 : ℝ) ^ P192 / ((32 / (44 : ℝ)) * (dQ / (2 : ℝ) ^ 20)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hcmp : Real.pi * (2 : ℝ) ^ P192 / ((32 / (44 : ℝ)) * (dQ / (2 : ℝ) ^ 20)) ≤
        (Real.pi * (2 : ℝ) ^ P192 / (81 * dQ)) * (1 - 1 / (2 : ℝ) ^ 18) * (5 / 3) * (2 : ℝ) ^ 27 := by
      have hnum : (81 * 44 / 32 : ℝ) * (2 : ℝ) ^ 20 ≤ (1 - 1 / (2 : ℝ) ^ 18) * (5 / 3) * (2 : ℝ) ^ 27 := by
        norm_num
      have heq : Real.pi * (2 : ℝ) ^ P192 / ((32 / (44 : ℝ)) * (dQ / (2 : ℝ) ^ 20)) =
          (Real.pi * (2 : ℝ) ^ P192 / (81 * dQ)) * ((81 * 44 / 32 : ℝ) * (2 : ℝ) ^ 20) := by
        field_simp [hdQ_pos.ne']
      have hnum' : (81 * 44 / 32 : ℝ) * (2 : ℝ) ^ 20 ≤ (1 - 1 / (2 : ℝ) ^ 18) * ((5 / 3) * (2 : ℝ) ^ 27) := by norm_num
      rw [heq, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnum' (by positivity)
    have hval111_lb : (Real.pi * (2 : ℝ) ^ P192 / (81 * dQ)) * (1 - 1 / (2 : ℝ) ^ 18) * (5 / 3) * (2 : ℝ) ^ 27 ≤
        ((Nat.iterate oracleScalePi 3 pi0 : Nat) : ℝ) * (2 : ℝ) ^ 27 := by
      have h1 : (Real.pi * (2 : ℝ) ^ P192 / (81 * dQ)) * (1 - 1 / (2 : ℝ) ^ 18) * (5 / 3) ≤
          ((Nat.iterate oracleScalePi 3 pi0 : Nat) : ℝ) := by linarith [hpi0_lower, hpi3]
      exact mul_le_mul_of_nonneg_right h1 (pow_pos (by norm_num) 27).le
    exact hT_ub.trans (hcmp.trans hval111_lb)
  -- Pick the smallest `k ≤ 111` with `T ≤ val k`!
  classical
  let S : Finset Nat := (Finset.range 112).filter (fun k => T ≤ val k)
  have h111S : 111 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), hT_le_val111⟩
  let k := S.min' ⟨111, h111S⟩
  have hk_mem := Finset.min'_mem S ⟨111, h111S⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  have hk_le : k ≤ 111 := by omega
  have hT_le_valk : T ≤ val k := hk_mem.2
  have hvalk_le_65T : val k ≤ (6 / 5 : ℝ) * T := by
    by_cases hk0 : k = 0
    · rw [hk0]
      have hT_pos : 0 ≤ T := by dsimp only [T]; positivity
      linarith [hval0_le_T]
    · have hk_prev_lt : k - 1 < 112 := by omega
      have hnot : ¬ (T ≤ val (k - 1)) := by
        intro hle
        have hmem : k - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_prev_lt, hle⟩
        have hmin := Finset.min'_le S (k - 1) hmem
        omega
      push Not at hnot
      have hstep := hstep_ratio (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hstep
      linarith
  -- Now set `l = k % 4`, `t = k / 4`!
  have hpi_pos : (0 : ℝ) < ((Nat.iterate oracleScalePi (k % 4) pi0 : Nat) : ℝ) :=
    lt_of_lt_of_le (by positivity) (hpi_ge20 (k % 4) (by omega))
  have hvalk_pos : 0 < val k := by dsimp only [val]; positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hsq : (Real.sqrt (Real.pi * (2 : ℝ) ^ P192 / ((Nat.iterate oracleScalePi (k % 4) pi0 : Nat) : ℝ)) /
      (Real.sqrt 2) ^ (k / 4)) ^ 2 = Real.pi * (2 : ℝ) ^ P192 / val k := by
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k / 4) 2, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_div]
  refine ⟨k % 4, by unfold AS18_ORACLE_LADDERS; omega, k / 4, by unfold AS18_T; omega, ?_, ?_, ?_⟩
  · exact_mod_cast hpi_pos
  · rw [hsq]
    have h2 : (32 / ((6 / 5 : ℝ) * (m' : ℝ))) * lam1_sq = Real.pi * (2 : ℝ) ^ P192 / ((6 / 5 : ℝ) * T) := by
      dsimp only [T]; field_simp [hm'_pos.ne', hlam_pos.ne']
    rw [h2]
    exact div_le_div_of_nonneg_left (by positivity) hvalk_pos hvalk_le_65T
  · rw [hsq]
    have h2 : (32 / (m' : ℝ)) * lam1_sq = Real.pi * (2 : ℝ) ^ P192 / T := by
      dsimp only [T]; field_simp [hm'_pos.ne', hlam_pos.ne']
    rw [h2]
    exact div_le_div_of_nonneg_left (by positivity) hT_pos hT_le_valk



theorem exists_as18_ladder {dmax : Int} {m' : Nat} {lam1_sq : ℝ}
    (hdmax_pos : 0 < dmax) (hdmax_ub : (dmax : ℝ) ≤ (2 : ℝ) ^ 550)
    (hm'2 : 2 ≤ m') (hm'44 : m' ≤ 44)
    (hlam_lo : ((dmax : ℝ) / (2 : ℝ) ^ FP_P) / (2 : ℝ) ^ 20 ≤ lam1_sq)
    (hlam_hi : lam1_sq ≤ 2 * ((dmax : ℝ) / (2 : ℝ) ^ FP_P)) :
    let pi0 := oracleInitPi dmax
    ∃ l < AS18_ORACLE_LADDERS, ∃ t < AS18_T,
      let pi_l := Nat.iterate oracleScalePi l pi0
      0 < pi_l ∧
      let s_l := Real.sqrt (Real.pi * (2 : ℝ) ^ 192 / (pi_l : ℝ))
      (32 / ((6 / 5 : ℝ) * (m' : ℝ))) * lam1_sq ≤ (s_l / (Real.sqrt 2) ^ t) ^ 2 ∧
      (s_l / (Real.sqrt 2) ^ t) ^ 2 ≤ (32 / (m' : ℝ)) * lam1_sq :=
  exists_as18_ladder_gen rfl rfl rfl rfl hdmax_pos hdmax_ub hm'2 hm'44 hlam_lo hlam_hi

end HermiteSVP.AS18
