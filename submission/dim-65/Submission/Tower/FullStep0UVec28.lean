import Submission.Tower.FullStep0S8Dual
import Submission.Step0.Step0UVec28

/-!
# Verified `UVec-DBKZ(28, tours)` Bridge (`FullStep0UVec28`)

Connects `fpUVec28PrimalCode` (`29 ≤ n ≤ 65`, `tours ≤ 65`) directly to `UVecDim65Cert.evalPrunedDBKZ`,
exporting `step0_uvec28Primal_spec` in `≤ cyUVec28 n tours` cycles with `DMUPrefixEq` and uniform
GSO upper/lower bounds (`gsSqQ_last_le_max_gsSqQ_of_sameRowBlock`, `eLast0 = 107`, `L_pos ≥ 2^{-57}`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Uniform `gsSqQ` Upper Bound via `SameRowBlock` & Siegel Powers
-- =====================================================================

/-- For ANY `B` with `SameRowBlock a n B0 B` (`1 ≤ n`), the last GSO norm `gsSqQ B (a + n - 1)` is
bounded by `gsSqQ B0 (a + r)` for some `r < n` (taking the MINIMUM `r < n` whose row has nonzero
component along `bStar B (a + n - 1)`, all earlier `bStar B0 u` are orthogonal to `bStar B (a + n - 1)`!). -/
theorem gsSqQ_last_le_max_gsSqQ_of_sameRowBlock {k a n : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hn1 : 1 ≤ n) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B) :
    ∃ r : Nat, ∃ _ : r < n, gsSqQ B (a + n - 1) (by omega) ≤ gsSqQ B0 (a + r) (by omega) := by
  have hsym := step0_sameRowBlock_symm hdet0 han hblk
  have hrow : ∀ t : Fin n, ∃ c : Fin k → Int, (∀ j : Fin k, a + n ≤ j.val → c j = 0) ∧
      ∀ col : Fin k, B0 ⟨a + t.val, by omega⟩ col = ∑ j : Fin k, c j * B j col := fun t =>
    hsym.spanBlock ⟨a + t.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  choose C hC0 hC using hrow
  let S : Finset (Fin n) := Finset.univ.filter fun t => C t ⟨a + n - 1, by omega⟩ ≠ 0
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hall0 : ∀ t : Fin n, C t ⟨a + n - 1, by omega⟩ = 0 := fun t => by
      by_contra hnz
      have : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩
      rw [hEmp] at this; exact Finset.notMem_empty t this
    have hdot_B0 : ∀ u (hu : u < a + n), gsDot (fun col => (B0 ⟨u, by omega⟩ col : ℚ))
        (bStar B (a + n - 1) (by omega)) = 0 := fun u hu => by
      by_cases hua : u < a
      · have hfix : B0 ⟨u, by omega⟩ = B ⟨u, by omega⟩ := (hblk.fixLeft ⟨u, by omega⟩ hua).symm
        change gsDot (fun col => (B0 ⟨u, by omega⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
        rw [hfix]; exact gsDot_row_bStar_of_lt hdet (by omega) (by omega)
      · set t : Fin n := ⟨u - a, by omega⟩
        have hueq : (⟨u, by omega⟩ : Fin k) = ⟨a + t.val, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        unfold gsDot
        have h1 : ∀ col, (B0 ⟨u, by omega⟩ col : ℚ) = ∑ j : Fin k, (C t j : ℚ) * (B j col : ℚ) := fun col => by
          rw [hueq, hC t col]; simp only [Int.cast_sum, Int.cast_mul]
        simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        by_cases hj : j.val < a + n - 1
        · change (C t j : ℚ) * gsDot (fun col => (B ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
          rw [gsDot_row_bStar_of_lt hdet hj (by omega), mul_zero]
        · by_cases hje : j.val = a + n - 1
          · have hjeq : j = ⟨a + n - 1, by omega⟩ := Fin.ext hje
            rw [hjeq, hall0 t, Int.cast_zero, zero_mul]
          · rw [hC0 t j (by omega), Int.cast_zero, zero_mul]
    obtain ⟨d, hd0, hd⟩ := hblk.spanBlock ⟨a + n - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hself0 : gsDot (fun col => (B ⟨a + n - 1, by omega⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0 := by
      unfold gsDot
      have h1 : ∀ col, (B ⟨a + n - 1, by omega⟩ col : ℚ) = ∑ j : Fin k, (d j : ℚ) * (B0 j col : ℚ) := fun col => by
        rw [hd col]; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      by_cases hj : j.val < a + n
      · change (d j : ℚ) * gsDot (fun col => (B0 ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
        rw [hdot_B0 j.val hj, mul_zero]
      · rw [hd0 j (by omega), Int.cast_zero, zero_mul]
    exact absurd ((gsDot_row_bStar_self hdet (by omega)).symm.trans hself0)
      (bStar_props B hdet (a + n - 1) (by omega)).2.1.ne'
  obtain ⟨r, hrS, hrMin⟩ := S.exists_min_image Fin.val hSne
  have hr_nz : C r ⟨a + n - 1, by omega⟩ ≠ 0 := (Finset.mem_filter.mp hrS).2
  have hlt_zero : ∀ u (hu : u < a + r.val), gsDot (fun col => (B0 ⟨u, by omega⟩ col : ℚ))
      (bStar B (a + n - 1) (by omega)) = 0 := fun u hu => by
    by_cases hua : u < a
    · have hfix : B0 ⟨u, by omega⟩ = B ⟨u, by omega⟩ := (hblk.fixLeft ⟨u, by omega⟩ hua).symm
      change gsDot (fun col => (B0 ⟨u, by omega⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
      rw [hfix]; exact gsDot_row_bStar_of_lt hdet (by omega) (by omega)
    · set t : Fin n := ⟨u - a, by omega⟩
      have ht_z : C t ⟨a + n - 1, by omega⟩ = 0 := by
        by_contra hnz
        have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnz⟩
        have := hrMin t htS; dsimp only [t] at this; omega
      have hueq : (⟨u, by omega⟩ : Fin k) = ⟨a + t.val, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
      unfold gsDot
      have h1 : ∀ col, (B0 ⟨u, by omega⟩ col : ℚ) = ∑ j : Fin k, (C t j : ℚ) * (B j col : ℚ) := fun col => by
        rw [hueq, hC t col]; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      by_cases hj : j.val < a + n - 1
      · change (C t j : ℚ) * gsDot (fun col => (B ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
        rw [gsDot_row_bStar_of_lt hdet hj (by omega), mul_zero]
      · by_cases hje : j.val = a + n - 1
        · have hjeq : j = ⟨a + n - 1, by omega⟩ := Fin.ext hje
          rw [hjeq, ht_z, Int.cast_zero, zero_mul]
        · rw [hC0 t j (by omega), Int.cast_zero, zero_mul]
  have hbStar0_orth : ∀ u (hu : u < a + r.val), gsDot (bStar B0 u (by omega))
      (bStar B (a + n - 1) (by omega)) = 0 := by
    intro u; induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hu
      unfold gsDot
      have h1 : ∀ col, bStar B0 u (by omega) col = (B0 ⟨u, by omega⟩ col : ℚ) -
          ∑ v : Fin u, gsMuQ B0 u v.val (by omega) (by omega) * bStar B0 v.val (by omega) col := fun col => by
        rw [bStar]; rfl
      simp_rw [h1, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
      have hz : ∑ v : Fin u, ∑ col : Fin k,
          gsMuQ B0 u v.val (by omega) (by omega) * bStar B0 v.val (by omega) col *
            bStar B (a + n - 1) (by omega) col = 0 :=
        Finset.sum_eq_zero fun v _ => by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          change gsMuQ B0 u v.val (by omega) (by omega) * gsDot (bStar B0 v.val (by omega)) (bStar B (a + n - 1) (by omega)) = 0
          rw [ihu v.val v.isLt (by omega), mul_zero]
      rw [hz, sub_zero]; exact hlt_zero u hu
  have hway1 : gsDot (fun col => (B0 ⟨a + r.val, by omega⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) =
      (C r ⟨a + n - 1, by omega⟩ : ℚ) * gsSqQ B (a + n - 1) (by omega) := by
    unfold gsDot
    have h1 : ∀ col, (B0 ⟨a + r.val, by omega⟩ col : ℚ) = ∑ j : Fin k, (C r j : ℚ) * (B j col : ℚ) := fun col => by
      rw [hC r col]; simp only [Int.cast_sum, Int.cast_mul]
    simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (⟨a + n - 1, by omega⟩ : Fin k)]
    · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      exact gsDot_row_bStar_self hdet (by omega)
    · intro j _ hne
      simp_rw [mul_assoc, ← Finset.mul_sum]
      by_cases hj : j.val < a + n - 1
      · change (C r j : ℚ) * gsDot (fun col => (B ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) = 0
        rw [gsDot_row_bStar_of_lt hdet hj (by omega), mul_zero]
      · have hgt : a + n ≤ j.val := by have : j.val ≠ a + n - 1 := fun h => hne (Fin.ext h); omega
        rw [hC0 r j hgt, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hway2 : gsDot (fun col => (B0 ⟨a + r.val, by omega⟩ col : ℚ)) (bStar B (a + n - 1) (by omega)) =
      gsDot (bStar B0 (a + r.val) (by omega)) (bStar B (a + n - 1) (by omega)) := by
    unfold gsDot
    have h1 : ∀ col, (B0 ⟨a + r.val, by omega⟩ col : ℚ) = bStar B0 (a + r.val) (by omega) col +
        ∑ u : Fin (a + r.val), gsMuQ B0 (a + r.val) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col :=
      row_eq_bStar_add_sum B0 (by omega)
    simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
    have hz : ∑ u : Fin (a + r.val), ∑ col : Fin k,
        gsMuQ B0 (a + r.val) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col *
          bStar B (a + n - 1) (by omega) col = 0 :=
      Finset.sum_eq_zero fun u _ => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        change gsMuQ B0 (a + r.val) u.val (by omega) (by omega) * gsDot (bStar B0 u.val (by omega)) (bStar B (a + n - 1) (by omega)) = 0
        rw [hbStar0_orth u.val u.isLt, mul_zero]
    rw [hz, add_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (bStar B0 (a + r.val) (by omega)) (bStar B (a + n - 1) (by omega))
  have hsq0 : ∑ col : Fin k, bStar B0 (a + r.val) (by omega) col ^ 2 = gsSqQ B0 (a + r.val) (by omega) := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
  have hsqB : ∑ col : Fin k, bStar B (a + n - 1) (by omega) col ^ 2 = gsSqQ B (a + n - 1) (by omega) := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
  rw [hsq0, hsqB] at hcs
  have hc1 : (1 : ℚ) ≤ (C r ⟨a + n - 1, by omega⟩ : ℚ) ^ 2 := by
    have : (1 : Int) ≤ C r ⟨a + n - 1, by omega⟩ ^ 2 := by
      have := Int.one_le_abs hr_nz; nlinarith only [this, sq_abs (C r ⟨a + n - 1, by omega⟩)]
    exact_mod_cast this
  have hgp := (bStar_props B hdet (a + n - 1) (by omega)).2.1
  have hd_sq : gsSqQ B (a + n - 1) (by omega) ^ 2 ≤ gsSqQ B0 (a + r.val) (by omega) * gsSqQ B (a + n - 1) (by omega) := by
    have h1 : gsSqQ B (a + n - 1) (by omega) ^ 2 ≤ ((C r ⟨a + n - 1, by omega⟩ : ℚ) * gsSqQ B (a + n - 1) (by omega)) ^ 2 := by
      rw [mul_pow]; nlinarith only [hc1, sq_nonneg (gsSqQ B (a + n - 1) (by omega))]
    exact h1.trans (by rw [← hway1, hway2]; exact hcs)
  rw [sq] at hd_sq
  exact ⟨r.val, r.isLt, le_of_mul_le_mul_right hd_sq hgp⟩

theorem step0_siegel_pow_36_le : (136 / 100 : ℚ) ^ 36 ≤ (2 : ℚ) ^ 16 := by
  have hnat : 136 ^ 36 ≤ 2 ^ 16 * 100 ^ 36 := by decide
  have hq : (136 : ℚ) ^ 36 ≤ (2 : ℚ) ^ 16 * (100 : ℚ) ^ 36 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 36)]

theorem step0_siegel_pow_37_le : (136 / 100 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 17 := by
  have hnat : 136 ^ 37 ≤ 2 ^ 17 * 100 ^ 37 := by decide
  have hq : (136 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 17 * (100 : ℚ) ^ 37 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 37)]

theorem step0_siegel_pow_63_le : (136 / 100 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 28 := by
  have hnat : 136 ^ 63 ≤ 2 ^ 28 * 100 ^ 63 := by decide
  have hq : (136 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 28 * (100 : ℚ) ^ 63 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 63)]

theorem step0_siegel_pow_64_le : (136 / 100 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 29 := by
  have hnat : 136 ^ 64 ≤ 2 ^ 29 * 100 ^ 64 := by decide
  have hq : (136 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 29 * (100 : ℚ) ^ 64 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 64)]

/-- On any `0.99-LLL` block `[pos, pos + q)` (`1 ≤ q ≤ 28`), every nonzero projected combination in
`InBlockSpan B pos (pos + q)` has squared norm `≥ gsSqQ B pos / 2^12`. -/
theorem step0_inBlockSpan_ge_of_lll28 {k pos q : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (hpq : pos + q ≤ k)
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (pos + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (pos + r + 1) (by omega))
    {v : Fin k → Int} (hv : InBlockSpan B pos (pos + q) v) :
    gsSqQ B pos (by omega) / (2 : ℚ) ^ 12 ≤ gsSqProjQ B pos (by omega) v := by
  obtain ⟨c, hc0, ⟨j0, hj0_lo, _, hcj0⟩, hsum⟩ := hv
  obtain ⟨umax, hum1, hum2, hum3⟩ := exists_max_nz_ge ⟨j0, hj0_lo, hcj0⟩
  have hum_lt : umax.val < pos + q := by
    by_contra hge; exact hum2 (hc0 umax (by omega))
  have hproj := gsSqProjQ_ge_gsSqQ_max hdet (by omega) hsum hum1 hum2 hum3
  have hsieg := step0_siegel_ratio_le (B := B) (a := pos) (b := pos + q) hpq
    (fun i hi hai => by
      have := hlov (i - pos) (by omega)
      simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
    le_rfl hum1 hum_lt
  have h12 : (136 / 100 : ℚ) ^ (umax.val - pos) ≤ (2 : ℚ) ^ 12 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : umax.val - pos ≤ 27)).trans step0_siegel_pow_27_le
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 12)]
  calc gsSqQ B pos (by omega)
      ≤ (136 / 100 : ℚ) ^ (umax.val - pos) * gsSqQ B umax.val umax.isLt := hsieg
    _ ≤ (2 : ℚ) ^ 12 * gsSqQ B umax.val umax.isLt :=
        mul_le_mul_of_nonneg_right h12 (bStar_props B hdet umax.val umax.isLt).2.1.le
    _ ≤ (2 : ℚ) ^ 12 * gsSqProjQ B pos (by omega) v := mul_le_mul_of_nonneg_left hproj (by positivity)
    _ = gsSqProjQ B pos (by omega) v * (2 : ℚ) ^ 12 := mul_comm _ _

-- =====================================================================
-- Section 2: `Option Nat` Window Pruning (`eraseOpen28` / `eraseLast28`)
-- =====================================================================

/-- Erases `(0, 28)` while keeping `0` and `≥ 28` unchanged (absorbs the extra `d = n - 28` dual step). -/
def eraseOpen28 (U : List (Option Nat)) : List (Option Nat) :=
  writeWindowOpt 28 0 0 (getOpt U 0) 0 U

/-- Erases `(n - 28, n)` while keeping `≤ n - 28` and `≥ n` unchanged (absorbs the extra `i = n - 28` primal step). -/
def eraseLast28 (n : Nat) (U : List (Option Nat)) : List (Option Nat) :=
  writeWindowOpt 28 (n - 28) (n - 28) (getOpt U (n - 28)) 0 U

private theorem getOpt_eraseOpen28_0 {U : List (Option Nat)} (hlen : 0 < U.length) :
    getOpt (eraseOpen28 U) 0 = getOpt U 0 :=
  getOpt_writeWindowOpt_pos hlen

private theorem getOpt_eraseOpen28_28 (U : List (Option Nat)) :
    getOpt (eraseOpen28 U) 28 = getOpt U 28 :=
  getOpt_writeWindowOpt_outside (by decide) (Or.inr (by decide))

private theorem getOpt_eraseLast28_lo {n : Nat} {U : List (Option Nat)} (hlen : n - 28 < U.length) :
    getOpt (eraseLast28 n U) (n - 28) = getOpt U (n - 28) :=
  getOpt_writeWindowOpt_pos hlen

private theorem getOpt_eraseLast28_hi {n : Nat} (hn28 : 28 ≤ n) (U : List (Option Nat)) :
    getOpt (eraseLast28 n U) n = getOpt U n :=
  getOpt_writeWindowOpt_outside (by omega) (Or.inr (by omega))

private theorem stepPrimalOpt_eraseOpen28 {n logH : Nat} {U : List (Option Nat)}
    (hn28 : 28 ≤ n) (hlen : U.length = n + 1) :
    stepPrimalOpt 28 logH 0 (eraseOpen28 U) = stepPrimalOpt 28 logH 0 U := by
  unfold stepPrimalOpt
  rw [getOpt_eraseOpen28_0 (by omega), getOpt_eraseOpen28_28]
  apply List.ext_getElem?
  intro i
  rw [writeWindowOpt_getElem?, writeWindowOpt_getElem?, eraseOpen28, writeWindowOpt_getElem?]
  cases h : U[i]? with
  | none => rfl
  | some u =>
    simp only [Nat.zero_add]
    by_cases hi1 : i = 1
    · subst hi1; simp only [↓reduceIte]
    · by_cases hi_in : 0 < i ∧ i < 28
      · simp only [hi1, ↓reduceIte, hi_in, and_self]
      · simp only [hi1, ↓reduceIte, hi_in]
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte, getOpt, h]; cases u <;> rfl
        · simp only [hi0, ↓reduceIte, hi_in]

private theorem stepDualOpt_eraseLast28 {n logH : Nat} {U : List (Option Nat)}
    (hn28 : 28 ≤ n) (hlen : U.length = n + 1) :
    stepDualOpt 28 logH (n - 28) (eraseLast28 n U) = stepDualOpt 28 logH (n - 28) U := by
  unfold stepDualOpt
  have hadd : n - 28 + 28 = n := by omega
  rw [getOpt_eraseLast28_lo (by omega), hadd, getOpt_eraseLast28_hi hn28]
  apply List.ext_getElem?
  intro i
  rw [writeWindowOpt_getElem?, writeWindowOpt_getElem?, eraseLast28, writeWindowOpt_getElem?]
  cases h : U[i]? with
  | none => rfl
  | some u =>
    simp only [Nat.zero_add, hadd]
    by_cases hip : i = n - 1
    · subst hip; simp only [↓reduceIte]
    · by_cases hi_in : n - 28 < i ∧ i < n
      · simp only [hip, ↓reduceIte, hi_in, and_self]
      · simp only [hip, ↓reduceIte, hi_in]
        by_cases hi_lo : i = n - 28
        · subst hi_lo; simp only [↓reduceIte, getOpt, h]; cases u <;> rfl
        · simp only [hi_lo, ↓reduceIte, hi_in]

private theorem subHalfDev_eq_of_sameRowBlock_sub {k a n off w m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (han : a + n ≤ k) (how : off + w ≤ n) (hm : m ≤ n)
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock (a + off) w B1 B2) (hout : m ≤ off ∨ off + w ≤ m) :
    subHalfDev B2 a n m = subHalfDev B1 a n m := by
  have hsum_eq : ∀ t ≤ n, (t ≤ off ∨ off + w ≤ t) →
      ∑ i ∈ Finset.range t, Real.log (gsSq (rowToCol B2) (a + i)) =
        ∑ i ∈ Finset.range t, Real.log (gsSq (rowToCol B1) (a + i)) := fun t ht hto => by
    have hpos : ∀ (B : Fin k → Fin k → Int), (Matrix.of B).det ≠ 0 →
        ∀ i ∈ Finset.range t, gsSq (rowToCol B) (a + i) ≠ 0 := fun B hdetB i hi => by
      have hi' := Finset.mem_range.mp hi
      rw [gsSq_rowToCol_eq_gsSqQ B hdetB (by omega)]
      exact_mod_cast (bStar_props B hdetB (a + i) (by omega)).2.1.ne'
    rw [← Real.log_prod (hpos B2 hdet2), ← Real.log_prod (hpos B1 hdet1)]
    congr 1
    rcases hto with hle | hge
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [gsSq_rowToCol_eq_gsSqQ B2 hdet2 (by omega), gsSq_rowToCol_eq_gsSqQ B1 hdet1 (by omega),
          step0_gsSq_eq_outside_block hdet1 hdet2 hblk (by omega) (by omega) (Or.inl (by omega))]
    · have hsplit : ∀ (B : Fin k → Fin k → Int),
          ∏ i ∈ Finset.range t, gsSq (rowToCol B) (a + i) =
            (∏ i ∈ Finset.range off, gsSq (rowToCol B) (a + i)) *
            (∏ i ∈ Finset.range w, gsSq (rowToCol B) (a + off + i)) *
            (∏ i ∈ Finset.range (t - (off + w)), gsSq (rowToCol B) (a + (off + w) + i)) := fun B => by
        conv_lhs => rw [show t = (off + w) + (t - (off + w)) by omega, Finset.prod_range_add, Finset.prod_range_add]
        simp_rw [Nat.add_assoc]
      rw [hsplit B2, hsplit B1]
      have h1 : ∏ i ∈ Finset.range off, gsSq (rowToCol B2) (a + i) =
          ∏ i ∈ Finset.range off, gsSq (rowToCol B1) (a + i) :=
        Finset.prod_congr rfl fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [gsSq_rowToCol_eq_gsSqQ B2 hdet2 (by omega), gsSq_rowToCol_eq_gsSqQ B1 hdet1 (by omega),
              step0_gsSq_eq_outside_block hdet1 hdet2 hblk (by omega) (by omega) (Or.inl (by omega))]
      have h2 : ∏ i ∈ Finset.range w, gsSq (rowToCol B2) (a + off + i) =
          ∏ i ∈ Finset.range w, gsSq (rowToCol B1) (a + off + i) :=
        step0_gsSq_prod_congr_block hdet1 hdet2 hblk (by omega)
      have h3 : ∏ i ∈ Finset.range (t - (off + w)), gsSq (rowToCol B2) (a + (off + w) + i) =
          ∏ i ∈ Finset.range (t - (off + w)), gsSq (rowToCol B1) (a + (off + w) + i) :=
        Finset.prod_congr rfl fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [gsSq_rowToCol_eq_gsSqQ B2 hdet2 (by omega), gsSq_rowToCol_eq_gsSqQ B1 hdet1 (by omega),
              step0_gsSq_eq_outside_block hdet1 hdet2 hblk (by omega) (by omega) (Or.inr (by omega))]
      rw [h1, h2, h3]
  unfold subHalfDev
  rw [hsum_eq m hm hout, hsum_eq n le_rfl (Or.inr how)]

private theorem uvecOptValid_eraseOpen28_of_block {k a n : Nat} {B1 B2 : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hn28 : 28 ≤ n) (han : a + n ≤ k)
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock a 28 B1 B2)
    (hU : UVecOptValid n (subHalfDev B1 a n) U) :
    UVecOptValid n (subHalfDev B2 a n) (eraseOpen28 U) := by
  refine ⟨by unfold eraseOpen28; rw [writeWindowOpt_length, hU.1], fun m hm v hv => ?_⟩
  unfold eraseOpen28 at hv
  have hblk0 : SameRowBlock (a + 0) 28 B1 B2 := hblk
  by_cases hm0 : m = 0
  · subst hm0
    rw [getOpt_writeWindowOpt_pos (by rw [hU.1]; omega)] at hv
    rw [subHalfDev_eq_of_sameRowBlock_sub han (by omega) hm hdet1 hdet2 hblk0 (Or.inl le_rfl)]
    exact hU.2 0 hm v hv
  · by_cases hm_in : 0 < m ∧ m < 28
    · rw [getOpt_writeWindowOpt_erased hm0 hm_in.1 hm_in.2] at hv; cases hv
    · have hout : m ≤ 0 ∨ 0 + 28 ≤ m := by omega
      rw [getOpt_writeWindowOpt_outside hm0 hout] at hv
      rw [subHalfDev_eq_of_sameRowBlock_sub han (by omega) hm hdet1 hdet2 hblk0 hout]
      exact hU.2 m hm v hv

private theorem uvecOptValid_eraseLast28_of_block {k a n : Nat} {B1 B2 : Fin k → Fin k → Int}
    {U : List (Option Nat)} (hn28 : 28 ≤ n) (han : a + n ≤ k)
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock (a + (n - 28)) 28 B1 B2)
    (hU : UVecOptValid n (subHalfDev B1 a n) U) :
    UVecOptValid n (subHalfDev B2 a n) (eraseLast28 n U) := by
  refine ⟨by unfold eraseLast28; rw [writeWindowOpt_length, hU.1], fun m hm v hv => ?_⟩
  unfold eraseLast28 at hv
  by_cases hmlo : m = n - 28
  · subst hmlo
    rw [getOpt_writeWindowOpt_pos (by rw [hU.1]; omega)] at hv
    rw [subHalfDev_eq_of_sameRowBlock_sub han (by omega) hm hdet1 hdet2 hblk (Or.inl le_rfl)]
    exact hU.2 (n - 28) hm v hv
  · by_cases hm_in : n - 28 < m ∧ m < n
    · rw [getOpt_writeWindowOpt_erased hmlo hm_in.1 (by omega)] at hv; cases hv
    · have hout : m ≤ n - 28 ∨ n - 28 + 28 ≤ m := by omega
      rw [getOpt_writeWindowOpt_outside hmlo hout] at hv
      rw [subHalfDev_eq_of_sameRowBlock_sub han (by omega) hm hdet1 hdet2 hblk hout]
      exact hU.2 m hm v hv

-- =====================================================================
-- Section 3: Main Verified `fpUVec28PrimalCode` Specification
-- =====================================================================

/-- Invariant after `fpLLLRange(a, a+n)` inside `fpUVec28Primal`: carries full `0.99-LLL` Cholesky on
`[0, a+n)`, `SameRowBlock a n`, `DMUPrefixEq sb a s0`, and `UVecOptValid n (subHalfDev B a n) U`. -/
private def UVec28LLLInv (sb k a n : Nat) (han : a + n ≤ k) (B_init : Fin k → Fin k → Int)
    (G : Nat → ℚ) (U : List (Option Nat)) (s_ref s : State) : Prop :=
  let B := stateToMat sb k B_init s
  SameRowBlock a n B_init B ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
  (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
  (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  (∀ r (hr : r + 1 < n), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
  FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
    (fun i => getS s (dEntryAddr sb i) 14) (a + n) 384 0 (136 / 100) G ∧
  UVecOptValid n (subHalfDev B a n) U ∧
  DMUPrefixEq sb a s_ref s

private theorem uvec28LLLInv_mem {sb k a n : Nat} {han : a + n ≤ k} {B_init : Fin k → Fin k → Int}
    {G : Nat → ℚ} {U : List (Option Nat)} {s_ref s1 s2 : State}
    (hmem : s1.mem = s2.mem) (h : UVec28LLLInv sb k a n han B_init G U s_ref s1) :
    UVec28LLLInv sb k a n han B_init G U s_ref s2 := by
  have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
    dsimp only [stateToMat]; split_ifs
    · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    · rfl
  have hM : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
    funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
    funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only [UVec28LLLInv]; rw [hB, hM, hD]
  exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
    h4, h5, h6, h7, h8, h9, dmuPrefixEq_of_mem hmem h10⟩

/-- Intermediate invariant between `fpS8Primal28(a + i, 28)` and `fpSizeRedRng(a + i, a + i + 1)`. -/
private def UVec28AfterPrim (sb k a n i : Nat) (han : a + n ≤ k)
    (B_init : Fin k → Fin k → Int) (G : Nat → ℚ) (U : List (Option Nat)) (s_ref s : State) : Prop :=
  let B := stateToMat sb k B_init s
  SameRowBlock a n B_init B ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
  (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
  (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  FPCholeskyInvTight B (fun r j => getS s (muTriAddr sb r j) 7)
    (fun r => getS s (dEntryAddr sb r) 14) (a + i) 384 0 (136 / 100)
    (fun r => if r < a + i then G r else (2 : ℚ) ^ 12 * G a) ∧
  (0 < a + i → ∀ (hai : a + i < k), gsSqQ B (a + i - 1) (by omega) * G (a + i - 1) ≤
    (136 / 100 : ℚ) * gsSqQ B (a + i) hai * ((2 : ℚ) ^ 12 * G a)) ∧
  UVecOptValid n (subHalfDev B a n) U ∧
  DMUPrefixEq sb a s_ref s

private theorem uvec28AfterPrim_mem {sb k a n i : Nat} {han : a + n ≤ k}
    {B_init : Fin k → Fin k → Int} {G : Nat → ℚ} {U : List (Option Nat)} {s_ref s1 s2 : State}
    (hmem : s1.mem = s2.mem) (h : UVec28AfterPrim sb k a n i han B_init G U s_ref s1) :
    UVec28AfterPrim sb k a n i han B_init G U s_ref s2 := by
  have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
    dsimp only [stateToMat]; split_ifs
    · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    · rfl
  have hM : (fun r j => getS s2 (muTriAddr sb r j) 7) = fun r j => getS s1 (muTriAddr sb r j) 7 :=
    funext fun r => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD : (fun r => getS s2 (dEntryAddr sb r) 14) = fun r => getS s1 (dEntryAddr sb r) 14 :=
    funext fun r => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only [UVec28AfterPrim]; rw [hB, hM, hD]
  exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
    h4, h5, h6, h7, h8, h9, dmuPrefixEq_of_mem hmem h10⟩

private theorem uvec16Inv_of_stk584_memExcept {sb k a n : Nat} {han : a + n ≤ k}
    {B_init : Fin k → Fin k → Int} {G : Nat → ℚ} {U : List (Option Nat)} {isRev : Bool}
    {s_ref s0 s1 : State} (hsb : sb + REGION_AB_BYTES < 2 ^ 63) (hk65 : k ≤ 65)
    (hme : MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 584)))
    (hI : uvec16Inv sb k a n han B_init G U isRev s_ref s0) :
    uvec16Inv sb k a n han B_init G U isRev s_ref s1 := by
  have hdmu_s : DMUPrefixEq sb a s0 s1 := dmuPrefixEq_of_stk (by omega) (by omega) (by decide : 584 ≤ 2048) hme
  unfold REGION_AB_BYTES at hsb
  have hB : stateToMat sb k B_init s1 = stateToMat sb k B_init s0 := by
    funext r c; dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
    have hmul : r.val * k + c.val < 65 * 65 := by
      have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
      unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  dsimp only [uvec16Inv]; rw [hB]
  exact ⟨h1, h2, fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by
        have h' : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h'; omega
      exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega)
        (by unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans (h3 r hr c hc),
    h4, h5, h6,
    step0_chol_prefix_congr h7 h7.hdet (fun _ _ _ => rfl) hdmu_s.1 hdmu_s.2,
    h8, dmuPrefixEq_trans h9 hdmu_s⟩

/-- **Verified Specification of `fpUVec28PrimalCode` (`29 ≤ n ≤ 65`, `tours ≤ 65`):**
Runs `UVec-DBKZ(28, tours)` on sub-block `[a, a + n)` in `≤ cyUVec28 n tours` cycles, preserving
`DMUPrefixEq sb a s0 sf` and certifying `evalPrunedDBKZ 28 tours LOG_A_136_UB LOG_H28_UB n`! -/
theorem step0_uvec28Primal_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a n tours ret : Nat} {T : S8UVec28Bases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpUVec28PrimalCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 86 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn29 : 29 ≤ n) (han : a + n ≤ k) (htours : tours ≤ 65)
    (hGk_le : G k ≤ (2 : ℚ) ^ 28) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 29 ≤ L_lo_sq)
    (hgs_last0 : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ 78)
    (hgs_out0 : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ 107)
    (hB_mem0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hchol0 : FPCholeskyInvTight B_init (fun i j => getS s0 (muTriAddr sb i j) 7)
      (fun i => getS s0 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 tours) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf (cyUVec28 n tours) (cyUVec28 n tours) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 584) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a n B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
      DMUPrefixEq sb a s0 sf ∧
      (∀ v : Nat, evalPrunedDBKZ 28 tours LOG_A_136_UB LOG_H28_UB n = some v →
        subHalfDev Bf a n 1 ≤ (v : ℝ) / (SCALE : ℝ)) := by
  let Uany : List (Option Nat) := List.replicate (n + 1) none
  have hUany_ok : ∀ B : Fin k → Fin k → Int, UVecOptValid n (subHalfDev B a n) Uany := fun _ =>
    ⟨by dsimp only [Uany]; exact List.length_replicate, fun m hm v hv => by
      have : getOpt Uany m = none := by unfold getOpt Uany; rw [List.getElem?_replicate, ite_eq_left (by omega)]
      rw [this] at hv; cases hv⟩
  -- Profile sequences mirroring `evalPrunedDBKZ 28 tours LOG_A_136_UB LOG_H28_UB n`:
  let UTourRaw : Nat → List (Option Nat) := fun t =>
    (List.range t).foldl (fun acc _ => runPrunedTourPrimal 28 LOG_H28_UB n acc) (initLLL LOG_A_136_UB n)
  let UTour : Nat → List (Option Nat) := fun t => if t = 0 then UTourRaw 0 else eraseOpen28 (UTourRaw t)
  let UFwd : Nat → Nat → List (Option Nat) := fun t i =>
    if i = 0 then UTour t
    else if i ≤ n - 28 then (List.range i).foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) (UTourRaw t)
    else eraseLast28 n ((List.range (n - 28)).foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) (UTourRaw t))
  let UBwd : Nat → Nat → List (Option Nat) := fun t d =>
    let U1 := (List.range (n - 28)).foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) (UTourRaw t)
    if d = 0 then eraseLast28 n U1
    else if d ≤ n - 28 then (List.range d).foldl (fun acc j => stepDualOpt 28 LOG_H28_UB (n - 28 - j) acc) U1
    else eraseOpen28 ((List.range (n - 28)).foldl (fun acc j => stepDualOpt 28 LOG_H28_UB (n - 28 - j) acc) U1)
  have hUTourRaw_len : ∀ t, (UTourRaw t).length = n + 1 := by
    intro t; induction t with
    | zero => dsimp only [UTourRaw, List.range_zero, List.foldl_nil, initLLL]; rw [List.length_map, List.length_range]
    | succ t ih =>
      dsimp only [UTourRaw] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfold_p : ∀ (l : List Nat) (U : List (Option Nat)), (l.foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) U).length = U.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ihx => intro U; rw [List.foldl_cons, ihx, stepPrimalOpt, writeWindowOpt_length]
      have hfold_d : ∀ (l : List Nat) (U : List (Option Nat)), (l.foldl (fun acc j => stepDualOpt 28 LOG_H28_UB (n - 28 - j) acc) U).length = U.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ihx => intro U; rw [List.foldl_cons, ihx, stepDualOpt, writeWindowOpt_length]
      have htour_len : ∀ U : List (Option Nat), (runPrunedTourPrimal 28 LOG_H28_UB n U).length = U.length := fun U => by
        unfold runPrunedTourPrimal; rw [hfold_d, hfold_p]
      rw [htour_len, ih]
  have hUFwd_step : ∀ t i, i < n - 28 → UFwd t (i + 1) = stepPrimalOpt 28 LOG_H28_UB i (UFwd t i) := fun t i hi => by
    dsimp only [UFwd]
    rw [if_neg (by omega), if_pos (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl, List.range_one, List.foldl_cons, List.foldl_nil]
      dsimp only [UTour]; split_ifs with ht0
      · rw [ht0]
      · exact (stepPrimalOpt_eraseOpen28 (by omega) (hUTourRaw_len t)).symm
    · rw [if_neg hi0, if_pos (by omega), List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hUBwd_step : ∀ t d, d < n - 28 → UBwd t (d + 1) = stepDualOpt 28 LOG_H28_UB (n - 28 - d) (UBwd t d) := fun t d hd => by
    dsimp only [UBwd]
    rw [if_neg (by omega), if_pos (by omega)]
    have hU1_len : ((List.range (n - 28)).foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) (UTourRaw t)).length = n + 1 := by
      have hfp : ∀ (l : List Nat) (U : List (Option Nat)), (l.foldl (fun acc j => stepPrimalOpt 28 LOG_H28_UB j acc) U).length = U.length := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ihx => intro U; rw [List.foldl_cons, ihx, stepPrimalOpt, writeWindowOpt_length]
      rw [hfp, hUTourRaw_len t]
    by_cases hd0 : d = 0
    · subst hd0
      rw [if_pos rfl, List.range_one, List.foldl_cons, List.foldl_nil, Nat.sub_zero]
      exact (stepDualOpt_eraseLast28 (by omega) hU1_len).symm
    · rw [if_neg hd0, if_pos (by omega), List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hG73 : G k ≤ (2 : ℚ) ^ 73 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 28 ≤ 73))
  have hH28_pos : (0 : ℝ) < Real.sqrt ((448924 : ℝ) / 100000) := Real.sqrt_pos.mpr (by norm_num)
  have hH28_sq : Real.sqrt ((448924 : ℝ) / 100000) ^ 2 = (448924 : ℝ) / 100000 := Real.sq_sqrt (by norm_num)
  -- Helper 1: LLL(a, a+n) step preserving any U (and updating to initLLL if desired)
  have hmk_lll : ∀ U : List (Option Nat),
      CallStep regions image sb T.U.M.bLLL 512 (10 ^ 18)
        (uvec16Inv sb k a n han B_init G U false s0)
        (UVec28LLLInv sb k a n han B_init G U s0)
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
          s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) := fun U =>
    ⟨fun _ _ hmem hI => uvec28LLLInv_mem hmem hI,
     fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ hI => by
      obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol1, hU1, hdmu1⟩ := hI
      set B1 := stateToMat sb k B_init s1
      have hLm : 0 < a → ∀ v, InBlockSpan B1 a (a + n) v → L_lo_sq ≤ gsSqProjQ B1 a (by omega) v := fun ha v hv => by
        rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) fun i hi hia => hblk1.fixLeft ⟨i, hi⟩ hia]
        exact hL_min ha v (inBlockSpan_of_sameRowBlock hchol0.hdet hchol1.hdet han le_rfl hblk1 hv)
      have hLg : 0 < a → gsSqQ B1 (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a := fun ha => by
        rw [step0_gsSq_congr_prefix hchol0.hdet hchol1.hdet (by omega) fun i hi hia => hblk1.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
        exact hL_gap ha
      have hprev : 0 < a → gsSqQ B1 (a - 1) (by omega) ≤ (2 : ℚ) ^ 211 := fun ha => by
        rw [step0_gsSq_congr_prefix hchol0.hdet hchol1.hdet (by omega) fun i hi hia => hblk1.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
        exact (hgs_out0 (a - 1) (by omega) (Or.inl (by omega))).trans (pow_le_pow_right₀ (by norm_num) (by decide : 107 ≤ 211))
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hBf_def, hblk_s, hdet_s, hBm_f, hgs_f, hrow_f, hB156_f, hlov_f, hchol_f, _, hbD_f, hdmu_s⟩ :=
        step0_lll_block_bD_spec hT.hU.hM mem hk1 hk65 (by omega : 1 ≤ n) han hG73 hG_const hLm hprev hLg
          hBm1 hgs1 hrow1 hB156_1 hchol1 (by decide : 72 ≤ 512) hrt hpc1 hra1 hx10' hx11' hx12' hx13' hx14' hx15'
      have hBf_eq : stateToMat sb k B_init sf = Bf := by
        rw [hBf_def]; funext r c; dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
      have hbD_eq := step0_bD_congr_block hchol1.hdet hchol_f.hdet hblk_s han
      have hUf : UVecOptValid n (subHalfDev Bf a n) U :=
        ⟨hU1.1, fun m hm u hu => (subHalfDev_le_of_bD_le (by omega) han hchol1.hdet hchol_f.hdet hbD_eq.1 hbD_eq.2 hbD_f m hm).trans (hU1.2 m hm u hu)⟩
      refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
      dsimp only [UVec28LLLInv]; rw [hBf_eq]
      exact ⟨step0_sameRowBlock_trans hblk1 hblk_s, hdet_s.trans hdet1, hBm_f, hgs_f, hrow_f, hB156_f,
        hlov_f, hchol_f, hUf, dmuPrefixEq_trans hdmu1 hdmu_s⟩⟩
  -- Helper 2: derive sub-block `[a + i, a + i + 28)` preconditions from `UVec28LLLInv`
  have hsub_pre : ∀ i (hi : i ≤ n - 28) (U : List (Option Nat)) (s1 : State),
      UVec28LLLInv sb k a n han B_init G U s0 s1 →
      let B1 := stateToMat sb k B_init s1
      let pos := a + i
      let G_sub : Nat → ℚ := fun r => if r < pos then G r else (2 : ℚ) ^ 12 * G a
      let L_sub : ℚ := gsSqQ B1 pos (by omega) / (2 : ℚ) ^ 12
      G_sub k ≤ (2 : ℚ) ^ 40 ∧
      (∀ r, pos ≤ r → G_sub r = G_sub pos) ∧
      (0 < pos → ∀ v, InBlockSpan B1 pos (pos + 28) v → L_sub ≤ gsSqProjQ B1 pos (by omega) v) ∧
      (0 < pos → gsSqQ B1 (pos - 1) (by omega) * G_sub (pos - 1) ≤ (136 / 100 : ℚ) * L_sub * G_sub pos) ∧
      (0 < pos → (1 : ℚ) / (2 : ℚ) ^ 60 ≤ L_sub) ∧
      (∀ B', (Matrix.of B').det ≠ 0 → SameRowBlock pos 28 B1 B' → gsSqQ B' (pos + 28 - 1) (by omega) ≤ (2 : ℚ) ^ 107) ∧
      (∀ l (hl : l < k), (l < pos ∨ pos + 28 ≤ l) → gsSqQ B1 l hl ≤ (2 : ℚ) ^ (107 + 12)) ∧
      FPCholeskyInvTight B1 (fun r j => getS s1 (muTriAddr sb r j) 7)
        (fun r => getS s1 (dEntryAddr sb r) 14) pos 384 0 (136 / 100) G_sub := by
    intro i hi U s1 hI
    obtain ⟨hblk1, _, _, _, _, _, hlov1, hchol1, _, _⟩ := hI
    set B1 := stateToMat sb k B_init s1
    set pos := a + i
    let G_sub : Nat → ℚ := fun r => if r < pos then G r else (2 : ℚ) ^ 12 * G a
    let L_sub : ℚ := gsSqQ B1 pos (by omega) / (2 : ℚ) ^ 12
    have hGa_pos : 0 < G a := by linarith only [hchol0.hG_ge1 a]
    have hGs_k : G_sub k ≤ (2 : ℚ) ^ 40 := by
      dsimp only [G_sub]; rw [if_neg (by omega), ← hG_const k (by omega)]
      calc (2 : ℚ) ^ 12 * G k ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
        _ = (2 : ℚ) ^ 40 := by rw [← pow_add]
    have hGs_ge1 : ∀ r, 1 ≤ G_sub r := fun r => by
      dsimp only [G_sub]; split_ifs
      · exact hchol1.hG_ge1 r
      · calc (1 : ℚ) ≤ G a := hchol1.hG_ge1 a
          _ ≤ (2 : ℚ) ^ 12 * G a := le_mul_of_one_le_left hGa_pos.le (one_le_pow₀ (by norm_num))
    have hGs_le : ∀ r ≤ k, G_sub r ≤ G_sub k := fun r hr => by
      have hGk_eq : G_sub k = (2 : ℚ) ^ 12 * G a := by dsimp only [G_sub]; rw [if_neg (by omega)]
      rw [hGk_eq]; dsimp only [G_sub]; split_ifs with hlt
      · calc G r ≤ G k := hchol1.hG_le r hr
          _ = G a := hG_const k (by omega)
          _ ≤ (2 : ℚ) ^ 12 * G a := le_mul_of_one_le_left hGa_pos.le (one_le_pow₀ (by norm_num))
      · exact le_rfl
    have hchol_p := step0_chol_truncate (by omega : pos ≤ a + n) hchol1
    have hchol_sub : FPCholeskyInvTight B1 (fun r j => getS s1 (muTriAddr sb r j) 7)
        (fun r => getS s1 (dEntryAddr sb r) 14) pos 384 0 (136 / 100) G_sub :=
      { hi := by omega, hdet := hchol_p.hdet, halpha_ge := hchol_p.halpha_ge, halpha_le := hchol_p.halpha_le,
        hG_ge1 := hGs_ge1, hG_le := hGs_le,
        hG_big := fpCholeskyInvTight_hG_big_80 hk65 (hGs_k.trans (pow_le_pow_right₀ (by norm_num) (by decide : 40 ≤ 80))),
        hlow0 := fun h0 => by dsimp only [G_sub]; rw [if_pos h0]; exact hchol_p.hlow0 h0,
        hD0_exact := hchol_p.hD0_exact, hmu := hchol_p.hmu,
        hlov := fun r hr => by dsimp only [G_sub]; rw [if_pos (by omega), if_pos hr]; exact hchol_p.hlov r hr,
        hD_err := fun r hr => by dsimp only [G_sub]; rw [if_pos hr]; exact hchol_p.hD_err r hr,
        hMU_err := fun r j hr hj => by dsimp only [G_sub]; rw [if_pos (by omega)]; exact hchol_p.hMU_err r j hr hj,
        hMU0_err := hchol_p.hMU0_err }
    have hgs_in107 : ∀ l (hl : l < k), a ≤ l → l < a + n → gsSqQ B1 l hl ≤ (2 : ℚ) ^ 107 := fun l hl h1 h2 => by
      have hsieg := step0_siegel_ratio_le (B := B1) (a := a) (b := a + n) han
        (fun j hj haj => by
          have := hlov1 (j - a) (by omega)
          simpa only [show a + (j - a) = j by omega, show j + 1 = a + (j - a) + 1 by omega] using this)
        h1 (by omega : l ≤ a + n - 1) (by omega)
      have hlast := hgs_last0 B1 hchol1.hdet hblk1
      have hpow : (136 / 100 : ℚ) ^ (a + n - 1 - l) ≤ (2 : ℚ) ^ 29 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + n - 1 - l ≤ 64)).trans step0_siegel_pow_64_le
      calc gsSqQ B1 l hl
          ≤ (136 / 100 : ℚ) ^ (a + n - 1 - l) * gsSqQ B1 (a + n - 1) (by omega) := hsieg
        _ ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 78 :=
            mul_le_mul hpow hlast (bStar_props B1 hchol1.hdet _ _).2.1.le (by positivity)
        _ = (2 : ℚ) ^ 107 := by rw [← pow_add]
    have hL_lb_sub : 0 < pos → (1 : ℚ) / (2 : ℚ) ^ 60 ≤ L_sub := fun hpos => by
      have hpos_ge45 : (1 : ℚ) / (2 : ℚ) ^ 45 ≤ gsSqQ B1 pos (by omega) := by
        have hsieg := step0_siegel_ratio_le (B := B1) (a := a) (b := a + n) han
          (fun j hj haj => by
            have := hlov1 (j - a) (by omega)
            simpa only [show a + (j - a) = j by omega, show j + 1 = a + (j - a) + 1 by omega] using this)
          le_rfl (by omega : a ≤ pos) (by omega)
        have hsub_eq : pos - a = i := by omega
        rw [hsub_eq] at hsieg
        by_cases ha0 : a = 0
        · have ha_ge1 : (1 : ℚ) ≤ gsSqQ B1 a (by omega) := by
            subst ha0; exact step0_gsSq_ge_one_zero hchol1.hdet hk1
          have hi37 : (136 / 100 : ℚ) ^ i ≤ (2 : ℚ) ^ 17 :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : i ≤ 37)).trans step0_siegel_pow_37_le
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 45)]
          calc (1 : ℚ) ≤ gsSqQ B1 a (by omega) := ha_ge1
            _ ≤ (136 / 100 : ℚ) ^ i * gsSqQ B1 pos (by omega) := hsieg
            _ ≤ (2 : ℚ) ^ 17 * gsSqQ B1 pos (by omega) :=
                mul_le_mul_of_nonneg_right hi37 (bStar_props B1 hchol1.hdet pos (by omega)).2.1.le
            _ ≤ (2 : ℚ) ^ 45 * gsSqQ B1 pos (by omega) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 17 ≤ 45))
                  (bStar_props B1 hchol1.hdet pos (by omega)).2.1.le
            _ = gsSqQ B1 pos (by omega) * (2 : ℚ) ^ 45 := mul_comm _ _
        · have ha_ge29 : (1 : ℚ) / (2 : ℚ) ^ 29 ≤ gsSqQ B1 a (by omega) :=
            (hL_lb (by omega)).trans (gsSqQ_ge_of_inBlockSpan hchol0.hdet hchol1.hdet (by omega) han hblk1 (hL_min (by omega)))
          have hi36 : (136 / 100 : ℚ) ^ i ≤ (2 : ℚ) ^ 16 :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : i ≤ 36)).trans step0_siegel_pow_36_le
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 29)] at ha_ge29
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 45)]
          calc (1 : ℚ) ≤ gsSqQ B1 a (by omega) * (2 : ℚ) ^ 29 := ha_ge29
            _ ≤ ((136 / 100 : ℚ) ^ i * gsSqQ B1 pos (by omega)) * (2 : ℚ) ^ 29 :=
                mul_le_mul_of_nonneg_right hsieg (by positivity)
            _ ≤ ((2 : ℚ) ^ 16 * gsSqQ B1 pos (by omega)) * (2 : ℚ) ^ 29 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi36 (bStar_props B1 hchol1.hdet _ _).2.1.le) (by positivity)
            _ = gsSqQ B1 pos (by omega) * ((2 : ℚ) ^ 16 * (2 : ℚ) ^ 29) := by ring
            _ = gsSqQ B1 pos (by omega) * (2 : ℚ) ^ 45 := by rw [← pow_add]
      dsimp only [L_sub]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 45)] at hpos_ge45
      calc (1 : ℚ) * (2 : ℚ) ^ 12 ≤ (gsSqQ B1 pos (by omega) * (2 : ℚ) ^ 45) * (2 : ℚ) ^ 12 :=
            mul_le_mul_of_nonneg_right hpos_ge45 (by positivity)
        _ = gsSqQ B1 pos (by omega) * (2 : ℚ) ^ 57 := by rw [mul_assoc, ← pow_add]
        _ ≤ gsSqQ B1 pos (by omega) * (2 : ℚ) ^ 60 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide : 57 ≤ 60))
              (bStar_props B1 hchol1.hdet _ _).2.1.le
    refine ⟨hGs_k, fun r hr => by dsimp only [G_sub]; rw [if_neg (by omega), if_neg (by omega)],
      fun _ v hv => step0_inBlockSpan_ge_of_lll28 hchol1.hdet (by decide) le_rfl (by omega)
        (fun r hr => by have := hlov1 (i + r) (by omega); simpa only [pos, Nat.add_assoc] using this) hv,
      fun hpos => ?_, hL_lb_sub, ?_, ?_, hchol_sub⟩
    · dsimp only [G_sub, L_sub]
      rw [if_pos (by omega), if_neg (by omega)]
      have hlov_pm := hchol1.hlov (pos - 1) (by omega); simp only [gsSqS_zero] at hlov_pm
      have hgs_eq : gsSqQ B1 (pos - 1 + 1) (by omega) = gsSqQ B1 pos (by omega) := by congr 1; omega
      have hG_eq : G (pos - 1 + 1) = G pos := by congr 1; omega
      rw [hgs_eq, hG_eq, hG_const pos (by omega)] at hlov_pm
      calc gsSqQ B1 (pos - 1) (by omega) * G (pos - 1)
          ≤ (136 / 100 : ℚ) * gsSqQ B1 pos (by omega) * G a := hlov_pm
        _ = (136 / 100 : ℚ) * (gsSqQ B1 pos (by omega) / (2 : ℚ) ^ 12) * ((2 : ℚ) ^ 12 * G a) := by ring
    · intro B' hdet' hblk'
      obtain ⟨r, hr, hle⟩ := gsSqQ_last_le_max_gsSqQ_of_sameRowBlock hchol1.hdet hdet' (by decide : 1 ≤ 28) (by omega) hblk'
      exact hle.trans (hgs_in107 (pos + r) (by omega) (by omega) (by omega))
    · intro l hl _
      by_cases hin : a ≤ l ∧ l < a + n
      · exact (hgs_in107 l hl hin.1 hin.2).trans (pow_le_pow_right₀ (by norm_num) (by decide : 107 ≤ 107 + 12))
      · rw [step0_gsSq_eq_outside_block hchol0.hdet hchol1.hdet hblk1 han hl (by omega)]
        exact (hgs_out0 l hl (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide : 107 ≤ 107 + 12))
  -- Helper 3: `fpS8Primal28(a + i, 28)` step (`UVec28LLLInv U → UVec28AfterPrim i U'`)
  have hmk_p28 : ∀ i (hi : i ≤ n - 28) (U : List (Option Nat)),
      CallStep regions image sb T.bS8Prim28 512 CY_S8_28_TIGHT
        (UVec28LLLInv sb k a n han B_init G U s0)
        (UVec28AfterPrim sb k a n i han B_init G
          (if i < n - 28 then stepPrimalOpt 28 LOG_H28_UB i U else eraseLast28 n U) s0)
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + i) ∧ s.getReg .x13 = 28#64) := fun i hi U =>
    ⟨fun _ _ hmem hI => uvec28AfterPrim_mem hmem hI,
     fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hI => by
      obtain ⟨hGs_k, hGs_const, hLm_sub, hLg_sub, hLlb_sub, hgl_sub, hgo_sub, hchol_sub⟩ := hsub_pre i hi U s1 hI
      obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, _, hchol1, hU1, hdmu1⟩ := hI
      set B1 := stateToMat sb k B_init s1
      set pos := a + i
      let G_sub : Nat → ℚ := fun r => if r < pos then G r else (2 : ℚ) ^ 12 * G a
      let L_sub : ℚ := gsSqQ B1 pos (by omega) / (2 : ℚ) ^ 12
      have hLlb63 : 0 < pos → (1 : ℚ) / (2 : ℚ) ^ 63 ≤ L_sub := fun hpos =>
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 63))).trans (hLlb_sub hpos)
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, hdet_s, hBm_f, hgs_f, hrow_f, hB156_f, hchol_f, hbstep, hdmu_s⟩ :=
        step0_s8Primal28_spec hT.hS8Prim28 hT.hU (by have := hT.hbS8Prim; omega) mem hk1 hk65
          (by decide : 2 ≤ 28) le_rfl (by omega : pos + 28 ≤ k) le_rfl hGs_k hGs_const
          hLm_sub hLg_sub hLlb63 hgl_sub hgo_sub hBm1 hgs1 hrow1 hB156_1 hchol_sub hH28_pos
          (fun B hdetB => by
            obtain ⟨y, hynz, hy1, hy2⟩ := exists_short_primal_ce28 (R := B) (a := pos) (by omega) hdetB
            exact ⟨y, hynz, hy1, by rw [hH28_sq]; exact hy2⟩)
          hrt hpc1 hra1 hx10' hx11' hx12' (by simpa only [show BitVec.ofNat 64 28 = 28#64 by decide] using hx13')
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_f r.val r.isLt c.val c.isLt
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_s; exact hchol1.hdet (abs_eq_zero.mp hdet_s.symm)
      have hlov_gap : 0 < pos → gsSqQ Bf (pos - 1) (by omega) * G (pos - 1) ≤
          (136 / 100 : ℚ) * gsSqQ Bf pos (by omega) * ((2 : ℚ) ^ 12 * G a) := fun hpos => by
        have hgs_p : L_sub ≤ gsSqQ Bf pos (by omega) :=
          gsSqQ_ge_of_inBlockSpan hchol1.hdet hdet_fnz (by decide : 1 ≤ 28) (by omega) hblk_s (hLm_sub hpos)
        have hprev_eq : gsSqQ Bf (pos - 1) (by omega) = gsSqQ B1 (pos - 1) (by omega) :=
          step0_gsSq_congr_prefix hchol1.hdet hdet_fnz (by omega) fun r hr hrp => hblk_s.fixLeft ⟨r, hr⟩ (by dsimp only; omega)
        have hlg := hLg_sub hpos
        dsimp only [G_sub] at hlg; rw [if_pos (by omega), if_neg (by omega)] at hlg
        rw [hprev_eq]
        exact hlg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_p (by norm_num))
          (mul_nonneg (by positivity) (by linarith only [hchol0.hG_ge1 a])))
      have hUf : UVecOptValid n (subHalfDev Bf a n)
          (if i < n - 28 then stepPrimalOpt 28 LOG_H28_UB i U else eraseLast28 n U) := by
        split_ifs with hilt
        · have hda := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
          have hdan := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
          exact uvecOptValid_sub_primal (by decide) (by omega) han hchol1.hdet hdet_fnz
            step0_log_h28_eff_le hda hdan hU1 hbstep
        · have hieq : i = n - 28 := by omega
          subst hieq
          exact uvecOptValid_eraseLast28_of_block (by omega) han hchol1.hdet hdet_fnz hblk_s hU1
      refine ⟨sf, by simpa only [show ¬(28 : Nat) ≤ 16 by decide, ↓reduceIte] using rf, hpcf,
        fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 504 ≤ 512) hm')),
        hcsf, ?_⟩
      dsimp only [UVec28AfterPrim]; rw [hBf_eq]
      exact ⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s),
        hdet_s.trans hdet1, hBm_f, hgs_f, hrow_f, hB156_f, hchol_f, fun hpos _ => hlov_gap hpos, hUf,
        dmuPrefixEq_trans hdmu1 (dmuPrefixEq_mono (by omega : a ≤ pos) hdmu_s)⟩⟩
  -- Helper 4: `fpSizeRedRng(a + i, a + i + 1)` step (`UVec28AfterPrim i U → uvec16Inv U`)
  have hmk_sr : ∀ i (hi : i ≤ n - 28) (U : List (Option Nat)),
      CallStep regions image sb T.U.M.bSizeRedRng 512 (10 ^ 18)
        (UVec28AfterPrim sb k a n i han B_init G U s0)
        (uvec16Inv sb k a n han B_init G U false s0)
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + i) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + i + 1)) := fun i hi U =>
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI,
     fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hI => by
      obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_sub, hlov_gap, hU1, hdmu1⟩ := hI
      set B1 := stateToMat sb k B_init s1
      set pos := a + i
      let G_sub : Nat → ℚ := fun r => if r < pos then G r else (2 : ℚ) ^ 12 * G a
      have hGa_pos : 0 < G a := by linarith only [hchol0.hG_ge1 a]
      have hGs80 : G_sub k ≤ (2 : ℚ) ^ 80 := by
        dsimp only [G_sub]; rw [if_neg (by omega), ← hG_const k (by omega)]
        calc (2 : ℚ) ^ 12 * G k ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
          _ = (2 : ℚ) ^ 40 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm1 r.val r.isLt c.val c.isLt
      have hInv_sr0 : SizeRedRngInvS8 sb k k pos (pos + 1) (by omega) le_rfl B1 G_sub pos s1 := by
        dsimp only [SizeRedRngInvS8]; rw [hB1_eq]
        refine ⟨le_rfl, by omega, sameRowLat_refl B1, rfl, fun _ _ _ => rfl, hBm1,
          hgs1, fun r _ hrk => hrow1 r hrk, fun r _ hrk => hB156_1 r hrk,
          fun _ => ?_, fun r hr => ?_,
          fun r hr _ => ⟨fun j => if j = ⟨r, hr⟩ then 1 else 0,
            fun j hj => ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            fun col => by rw [Finset.sum_eq_single ⟨r, hr⟩]; · simp only [↓reduceIte, one_mul]
                          · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
                          · intro h; exact absurd (Finset.mem_univ _) h⟩,
          hchol_sub⟩
        · by_cases hp0 : pos = 0
          · simp only [gsSqS_zero]
            have h0 := step0_gsSq_ge_one_zero hchol_sub.hdet hk1
            have hG0 := hchol_sub.hG_ge1 0; nlinarith only [h0, hG0]
          · exact hchol_sub.hlow0 (by omega)
        · simp only [gsSqS_zero]
          by_cases hrp : r + 1 < pos
          · simpa only [gsSqS_zero] using hchol_sub.hlov r hrp
          · have hreq : r = pos - 1 := by omega
            subst r
            have hgs1 : gsSqQ B1 (pos - 1 + 1) (by omega) = gsSqQ B1 pos (by omega) := by congr 1; omega
            have hG1 : G_sub (pos - 1 + 1) = G_sub pos := by congr 1; omega
            rw [hgs1, hG1]; dsimp only [G_sub]; rw [if_pos (by omega), if_neg (by omega)]
            exact hlov_gap (by omega) (by omega)
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hInv_f⟩ :=
        step0_fpSizeRedRng_s8 hT.hU.hM.hSizeRedRng hT.hU.hM.hL (by have := hT.hU.hM.hbSizeRedR; omega) mem hk1 hk65
          (by omega : pos ≤ pos + 1) (by omega : pos + 1 ≤ k) le_rfl hGs80 hInv_sr0
          hrt hpc1 hra1 hx10' hx11' hx12' hx13'
      obtain ⟨_, _, hlat_f, hdet_f, hfix_f, hBm_f, hgs_f, hrow_f, hB156_f, _, _, hspan_f, hchol_f⟩ := hInv_f
      set Bf := stateToMat sb k B1 sf
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat, Bf]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
      have hspan_all : ∀ r : Fin k, ∃ c : Fin k → Int, (∀ j : Fin k, r.val < j.val → c j = 0) ∧
          ∀ col : Fin k, Bf r col = ∑ j : Fin k, c j * B1 j col := fun r => by
        by_cases hr : r.val < pos + 1
        · exact hspan_f r.val r.isLt hr
        · exact ⟨fun j => if j = r then 1 else 0, fun j hj => ite_eq_right (fun h => by subst h; omega),
            fun col => by rw [congrFun (hfix_f r.val r.isLt (Or.inr (by omega))) col, Finset.sum_eq_single r]
                          · simp only [↓reduceIte, one_mul]
                          · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
                          · intro h; exact absurd (Finset.mem_univ r) h⟩
      have hgs_eq_all : ∀ r (hr : r < k), gsSqQ Bf r hr = gsSqQ B1 r hr :=
        step0_gsSq_eq_of_lowerTri hchol_sub.hdet (by rw [hdet_f]) hspan_all
      have hblk_sr : SameRowBlock a n B1 Bf :=
        { sameLat := hlat_f.symm
          fixLeft := fun r hr => hfix_f r.val r.isLt (Or.inl (by omega))
          fixRight := fun r hr => hfix_f r.val r.isLt (Or.inr (by omega))
          spanBlock := fun r _ hr2 => by
            by_cases hlt : r.val < pos + 1
            · obtain ⟨c, hc0, hc⟩ := hspan_f r.val r.isLt hlt
              exact ⟨c, fun j hj => hc0 j (by omega), hc⟩
            · exact ⟨fun j => if j = r then 1 else 0, fun j hj => ite_eq_right (fun h => by subst h; omega),
                fun col => by rw [congrFun (hfix_f r.val r.isLt (Or.inr (by omega))) col, Finset.sum_eq_single r]
                              · simp only [↓reduceIte, one_mul]
                              · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
                              · intro h; exact absurd (Finset.mem_univ r) h⟩ }
      have hsub_eq : ∀ m ≤ n, subHalfDev Bf a n m = subHalfDev B1 a n m := fun m hm =>
        subHalfDev_congr (fun j hj => by
          rw [gsSq_rowToCol_eq_gsSqQ Bf hchol_f.hdet (by omega),
              gsSq_rowToCol_eq_gsSqQ B1 hchol_sub.hdet (by omega), hgs_eq_all (a + j) (by omega)]) hm
      have hUf : UVecOptValid n (subHalfDev Bf a n) U :=
        ⟨hU1.1, fun m hm v hv => by rw [hsub_eq m hm]; exact hU1.2 m hm v hv⟩
      have hdmu_sr : DMUPrefixEq sb a s1 sf :=
        dmuPrefixEq_mono (by omega : a ≤ pos) (dmuPrefixEq_of_srRngMod (by have := mem.hsb_lt; omega) hk65 (by omega) (by omega) hmf)
      have hdmu_tot : DMUPrefixEq sb a s0 sf := dmuPrefixEq_trans hdmu1 hdmu_sr
      have hblk_tot : SameRowBlock a n B_init Bf := step0_sameRowBlock_trans hblk1 hblk_sr
      have hchol_a : FPCholeskyInvTight Bf (fun r j => getS sf (muTriAddr sb r j) 7)
          (fun r => getS sf (dEntryAddr sb r) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol0 hchol_f.hdet (fun r hr hra => hblk_tot.fixLeft ⟨r, hr⟩ hra) hdmu_tot.1 hdmu_tot.2
      have hcy_sr : (pos + 1 - pos) * SR_RNG_ROW_CYC + 50 ≤ 10 ^ 18 := step0_srRng_cyc_le_1e18 (by omega)
      refine ⟨sf, rf.mono hcy_sr hcy_sr, hpcf,
        fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 512)
          ((s8_submods_in_work (lo := pos) (hi := pos + 1) hk65 (by omega)).2.2 hm'))),
        hcsf, ?_⟩
      dsimp only [uvec16Inv]; rw [hBf_eq]
      exact ⟨hblk_tot, by rw [hdet_f]; exact hdet1, hBm_f, hgs_f, fun r hr => hrow_f r hr hr,
        fun r hr c => hB156_f r hr hr c, hchol_a, hUf, hdmu_tot⟩⟩
  -- Helper 5: `fpS8Dual28(a + (n - 28 - d), 28)` step (`UVec28LLLInv U → uvec16Inv U'`)
  have hmk_d28 : ∀ d (hd : d ≤ n - 28) (U : List (Option Nat)),
      CallStep regions image sb T.bS8Dual28 512 CY_S8_28_TIGHT
        (UVec28LLLInv sb k a n han B_init G U s0)
        (uvec16Inv sb k a n han B_init G
          (if d < n - 28 then stepDualOpt 28 LOG_H28_UB (n - 28 - d) U else eraseOpen28 U) false s0)
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + (n - 28 - d)) ∧ s.getReg .x13 = 28#64) := fun d hd U =>
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI,
     fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hI => by
      set i := n - 28 - d
      have hi : i ≤ n - 28 := by omega
      obtain ⟨hGs_k, hGs_const, hLm_sub, hLg_sub, hLlb_sub, hgl_sub, hgo_sub, hchol_sub⟩ := hsub_pre i hi U s1 hI
      obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, _, hchol1, hU1, hdmu1⟩ := hI
      set B1 := stateToMat sb k B_init s1
      set pos := a + i
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, hdet_s, hBm_f, hgs_f, hrow_f, hB156_f, _, hbstep, hdmu_s⟩ :=
        step0_s8Dual28_spec hT.hS8Dual28 hT.hU (by have := hT.hbS8Dual; omega) mem hk1 hk65
          (by decide : 2 ≤ 28) le_rfl (by omega : pos + 28 ≤ k) le_rfl hGs_k hGs_const
          hLm_sub hLg_sub hLlb_sub hgl_sub hgo_sub hBm1 hgs1 hrow1 hB156_1 hchol_sub hH28_pos
          (fun B hdetB => by
            obtain ⟨z, hznz, hz2⟩ := exists_short_dual_ce28 (R := B) (a := pos) (by omega) hdetB
            exact ⟨z, hznz, by rw [hH28_sq]; exact hz2⟩)
          hrt hpc1 hra1 hx10' hx11' hx12' (by simpa only [show BitVec.ofNat 64 28 = 28#64 by decide] using hx13')
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_f r.val r.isLt c.val c.isLt
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_s; exact hchol1.hdet (abs_eq_zero.mp hdet_s.symm)
      have hUf : UVecOptValid n (subHalfDev Bf a n)
          (if d < n - 28 then stepDualOpt 28 LOG_H28_UB i U else eraseOpen28 U) := by
        split_ifs with hdlt
        · have hda := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
          have hdan := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
          exact uvecOptValid_sub_dual (by decide) (by omega) han hchol1.hdet hdet_fnz
            step0_log_h28_eff_le hda hdan hU1 hbstep
        · have hieq : i = 0 := by omega
          have hpos_a : pos = a := by omega
          rw [hpos_a] at hblk_s
          exact uvecOptValid_eraseOpen28_of_block (by omega) han hchol1.hdet hdet_fnz hblk_s hU1
      have hdmu_tot : DMUPrefixEq sb a s0 sf := dmuPrefixEq_trans hdmu1 (dmuPrefixEq_mono (by omega : a ≤ pos) hdmu_s)
      have hblk_tot : SameRowBlock a n B_init Bf :=
        step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s)
      have hchol_a : FPCholeskyInvTight Bf (fun r j => getS sf (muTriAddr sb r j) 7)
          (fun r => getS sf (dEntryAddr sb r) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol0 hdet_fnz (fun r hr hra => hblk_tot.fixLeft ⟨r, hr⟩ hra) hdmu_tot.1 hdmu_tot.2
      refine ⟨sf, by simpa only [show ¬(28 : Nat) ≤ 16 by decide, ↓reduceIte] using rf, hpcf,
        fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 504 ≤ 512) hm')),
        hcsf, ?_⟩
      dsimp only [uvec16Inv]; rw [hBf_eq]
      exact ⟨hblk_tot, hdet_s.trans hdet1, hBm_f, hgs_f, hrow_f, hB156_f, hchol_a, hUf, hdmu_tot⟩⟩
  -- Build `UVec28PrimalCalls`
  let Ufin : List (Option Nat) := stepPrimalOpt 28 LOG_H28_UB 0 (UTour tours)
  let P0 : State → Prop := uvec16Inv sb k a n han B_init G Uany false s0
  let Qfinal : State → Prop := uvec16Inv sb k a n han B_init G Ufin false s0
  let C : UVec28PrimalCalls regions image T sb k a n tours P0 Qfinal (cyUVec28 n tours) :=
    { TourInv := fun t => UVec28LLLInv sb k a n han B_init G (UTour t) s0
      FwdInv  := fun t i => UVec28LLLInv sb k a n han B_init G (UFwd t i) s0
      BwdInv  := fun t d => UVec28LLLInv sb k a n han B_init G (UBwd t d) s0
      MidF    := fun t i => UVec28AfterPrim sb k a n i han B_init G (UFwd t (i + 1)) s0
      MidF2   := fun t i => uvec16Inv sb k a n han B_init G (UFwd t (i + 1)) false s0
      MidB    := fun t d => uvec16Inv sb k a n han B_init G (UBwd t (d + 1)) false s0
      FinMid  := UVec28AfterPrim sb k a n 0 han B_init G Ufin s0
      cyLLL := 10 ^ 18, cyP28 := CY_S8_28_TIGHT, cyD28 := CY_S8_28_TIGHT, cySR := 10 ^ 18
      hP_mem := fun _ _ hmem h => uvec16Inv_mem hmem h
      hP_stk := fun s1 s2 hme h => uvec16Inv_of_stk584_memExcept mem.hsb_lt hk65 hme h
      hT_mem := fun _ _ _ hmem h => uvec28LLLInv_mem hmem h
      hF_mem := fun _ _ _ _ hmem h => uvec28LLLInv_mem hmem h
      hB_mem := fun _ _ _ _ hmem h => uvec28LLLInv_mem hmem h
      hQ_mem := fun _ _ hmem h => uvec16Inv_mem hmem h
      initLLL := ⟨fun _ _ hmem h => uvec28LLLInv_mem hmem h, fun s1 rt hrt hpc1 hra1 hargs hI => by
        obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ⟩ := (hmk_lll Uany).run s1 rt hrt hpc1 hra1 hargs hI
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ := hQ
        have hU0 : UVecOptValid n (subHalfDev (stateToMat sb k B_init sf) a n) (UTour 0) :=
          uvecOptValid_initLLL log_136_le (fun m hm => subHalfDev_le_of_lll (by omega) han h8.hdet h7 m hm)
        exact ⟨sf, rf, hpcf, hmf, hcsf, ⟨h1, h2, h3, h4, h5, h6, h7, h8, hU0, h10⟩⟩⟩
      fwdStart := fun t _ s h => by dsimp only [UFwd]; rw [if_pos rfl]; exact h
      fwdP28 := fun t _ i hi => by
        have hstep : UFwd t (i + 1) = if i < n - 28 then stepPrimalOpt 28 LOG_H28_UB i (UFwd t i) else eraseLast28 n (UFwd t i) := by
          split_ifs with hilt
          · exact hUFwd_step t i hilt
          · have hieq : i = n - 28 := by omega
            subst hieq; dsimp only [UFwd]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos le_rfl]
        rw [hstep]; exact hmk_p28 i hi (UFwd t i)
      fwdSR := fun t _ i hi => hmk_sr i hi (UFwd t (i + 1))
      fwdLLL := fun t _ i _ => hmk_lll (UFwd t (i + 1))
      bwdStart := fun t _ s h => by
        have heq : UBwd t 0 = UFwd t (n - 27) := by
          dsimp only [UBwd, UFwd]; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        rwa [heq]
      bwdD28 := fun t _ d hd => by
        have hstep : UBwd t (d + 1) = if d < n - 28 then stepDualOpt 28 LOG_H28_UB (n - 28 - d) (UBwd t d) else eraseOpen28 (UBwd t d) := by
          split_ifs with hdlt
          · exact hUBwd_step t d hdlt
          · have hdeq : d = n - 28 := by omega
            subst hdeq; dsimp only [UBwd]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos le_rfl]
        rw [hstep]; exact hmk_d28 d hd (UBwd t d)
      bwdLLL := fun t _ d _ => hmk_lll (UBwd t (d + 1))
      bwdEnd := fun t _ s h => by
        have heq : UTour (t + 1) = UBwd t (n - 27) := by
          dsimp only [UTour, UTourRaw, UBwd]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rfl
        rwa [heq]
      finP28 := by
        have h0 := hmk_p28 0 (by omega) (UTour tours)
        simpa only [Nat.add_zero, show 0 < n - 28 by omega, ↓reduceIte, Ufin] using h0
      finSR := by
        simpa only [Nat.add_zero] using hmk_sr 0 (by omega) Ufin
      hcy := by unfold cyUVec28; exact le_of_eq (by ring) }
  have hI0 : P0 s0 := by
    have hB_eq : stateToMat sb k B_init s0 = B_init := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hB_mem0 r.val r.isLt c.val c.isLt
    dsimp only [P0, uvec16Inv]; rw [hB_eq]
    exact ⟨step0_sameRowBlock_refl B_init, rfl, hB_mem0, hgs0, hrow0, hB156_0, hchol0, hUany_ok B_init, dmuPrefixEq_refl sb a s0⟩
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
    fpUVec28Primal_spec hslice hT hmy mem hn29 han hk65 htours hret C hpc hra hx10 hx11 hx12 hx13 hx14 hI0
  obtain ⟨hblk_f, hdet_f, hBm_f, hgs_f, hrow_f, hB156_f, hchol_f, hU_f, hdmu_f⟩ := hQf
  refine ⟨sf, stateToMat sb k B_init sf, rf, hpcf, hmf, hcsf, hblk_f, hdet_f, hBm_f, hgs_f, hrow_f, hB156_f,
    hchol_f, hdmu_f, fun v hv => ?_⟩
  have hget1 : getOpt Ufin 1 = some v := by
    have hUfin_eq : Ufin = stepPrimalOpt 28 LOG_H28_UB 0 (UTourRaw tours) := by
      dsimp only [Ufin, UTour]; split_ifs with ht0
      · rw [ht0]
      · exact stepPrimalOpt_eraseOpen28 (by omega) (hUTourRaw_len tours)
    rw [hUfin_eq]; unfold stepPrimalOpt
    rw [getOpt_writeWindowOpt_pos (by rw [hUTourRaw_len tours]; omega)]
    exact hv
  exact hU_f.2 1 (by omega) v hget1

end Submission.Tower
