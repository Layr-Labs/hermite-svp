/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Cited/GN08/`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC), implementing Gama-Nguyen (2008) Slide Reduction Theorem 1,
stripped of abstract word-RAM wrappers and bridged directly to
`HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`, Lean v4.36.0).
-/
import Submission.Step0Base.AnthropicLattice.GramCore
import Submission.Step0Base.AnthropicLattice.DualBKZ

namespace HermiteSVP.AnthropicLattice.Slide

open Matrix Finset Real HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ

/-! ## Gama–Nguyen (2008) Slide Reduction (`[GN08, Theorem 1]`) on `HermiteSVP.Basis n` -/

/-- Log squared volume of block `j` (`[j*k, (j+1)*k)`): `V_j = logVol B ((j+1)*k) - logVol B (j*k)`. -/
noncomputable def blockLogVol {n : ℕ} (k : ℕ) (B : Basis n) (j : ℕ) : ℝ :=
  logVol B ((j + 1) * k) - logVol B (j * k)

/-- Primal block condition on `p` consecutive blocks of size `k` (`n = p * k`):
the first projected vector of each block `j < p` satisfies the rank-`k` Hermite-SVP bound with factor `h`. -/
def IsPrimalSlide {n : ℕ} (k p : ℕ) (h : ℝ) (B : Basis n) : Prop :=
  ∀ j : ℕ, j < p →
    Real.log (gsSq B (j * k)) ≤ 2 * Real.log h + blockLogVol k B j / (k : ℝ)

/-- Dual block condition on the `p - 1` shifted blocks `[j*k + 1, (j+1)*k + 1)` (`j + 1 < p`):
the last projected vector of each dual block satisfies the dual rank-`k` Hermite-SVP bound with factor `h_d`. -/
def IsDualSlide {n : ℕ} (k p : ℕ) (h_d : ℝ) (B : Basis n) : Prop :=
  ∀ j : ℕ, j + 1 < p →
    (logVol B ((j + 1) * k + 1) - logVol B (j * k + 1)) / (k : ℝ) ≤
      2 * Real.log h_d + Real.log (gsSq B ((j + 1) * k))

/-- Complete Gama–Nguyen slide-reduced basis predicate for `n = p * k`. -/
structure IsSlideReduced {n : ℕ} (k p : ℕ) (h h_d : ℝ) (B : Basis n) : Prop where
  primal : IsPrimalSlide k p h B
  dual : IsDualSlide k p h_d B

/-- Key shifted-block volume identity:
`logVol B ((j+1)*k + 1) - logVol B (j*k + 1) = blockLogVol k B j - log(gsSq(j*k)) + log(gsSq((j+1)*k))`. -/
theorem shifted_block_logVol {n k j : ℕ} {B : Basis n} (hB : B.det ≠ 0) :
    logVol B ((j + 1) * k + 1) - logVol B (j * k + 1) =
      blockLogVol k B j - Real.log (gsSq B (j * k)) + Real.log (gsSq B ((j + 1) * k)) := by
  have h1 : logVol B (j * k + 1) = logVol B (j * k) + Real.log (gsSq B (j * k)) := by
    unfold logVol
    rw [vol_succ hB (j * k), Real.log_mul (vol_pos hB _).ne' (gsSq_pos hB _).ne']
  have h2 : logVol B ((j + 1) * k + 1) = logVol B ((j + 1) * k) + Real.log (gsSq B ((j + 1) * k)) := by
    unfold logVol
    rw [vol_succ hB ((j + 1) * k), Real.log_mul (vol_pos hB _).ne' (gsSq_pos hB _).ne']
  unfold blockLogVol
  linarith

/-- One-step Gama–Nguyen block-volume step (`[GN08, Lemma 1 / Thm 1]`):
`V_j ≤ V_{j+1} + (2 k² / (k - 1)) * log(h * h_d)`. -/
theorem blockLogVol_step {n k p j : ℕ} {h h_d : ℝ} {B : Basis n}
    (hB : B.det ≠ 0) (hk : 2 ≤ k) (hh : 0 < h) (hhd : 0 < h_d)
    (hslide : IsSlideReduced k p h h_d B) (hj : j + 1 < p) :
    blockLogVol k B j ≤
      blockLogVol k B (j + 1) + 2 * (k : ℝ) ^ 2 / ((k : ℝ) - 1) * Real.log (h * h_d) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpj := hslide.primal j (by omega)
  have hpj1 := hslide.primal (j + 1) hj
  have hdj := hslide.dual j hj
  rw [shifted_block_logVol hB] at hdj
  have hdj_mul : blockLogVol k B j - Real.log (gsSq B (j * k)) + Real.log (gsSq B ((j + 1) * k)) ≤
      (k : ℝ) * (2 * Real.log h_d + Real.log (gsSq B ((j + 1) * k))) := by
    linarith [(div_le_iff₀ hk_pos).mp hdj]
  have hV_le : blockLogVol k B j ≤
      Real.log (gsSq B (j * k)) + ((k : ℝ) - 1) * Real.log (gsSq B ((j + 1) * k)) +
        2 * (k : ℝ) * Real.log h_d := by
    linarith
  have hsub1 : Real.log (gsSq B (j * k)) + ((k : ℝ) - 1) * Real.log (gsSq B ((j + 1) * k)) ≤
      (2 * Real.log h + blockLogVol k B j / (k : ℝ)) +
        ((k : ℝ) - 1) * (2 * Real.log h + blockLogVol k B (j + 1) / (k : ℝ)) :=
    add_le_add hpj (mul_le_mul_of_nonneg_left hpj1 hk1_pos.le)
  have hcomb : ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B j ≤
      ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B (j + 1) +
        2 * (k : ℝ) * (Real.log h + Real.log h_d) := by
    have hstep : blockLogVol k B j ≤
        (2 * Real.log h + blockLogVol k B j / (k : ℝ)) +
          ((k : ℝ) - 1) * (2 * Real.log h + blockLogVol k B (j + 1) / (k : ℝ)) +
          2 * (k : ℝ) * Real.log h_d := by linarith
    have halg : blockLogVol k B j - blockLogVol k B j / (k : ℝ) =
        ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B j := by field_simp
    have halg2 : ((k : ℝ) - 1) * (blockLogVol k B (j + 1) / (k : ℝ)) =
        ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B (j + 1) := by field_simp
    linarith
  have hfrac_pos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos hk1_pos hk_pos
  have hscaled : ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B j ≤
      ((k : ℝ) - 1) / (k : ℝ) *
        (blockLogVol k B (j + 1) + 2 * (k : ℝ) ^ 2 / ((k : ℝ) - 1) * Real.log (h * h_d)) := by
    rw [Real.log_mul hh.ne' hhd.ne']
    have hrhs : ((k : ℝ) - 1) / (k : ℝ) *
        (blockLogVol k B (j + 1) + 2 * (k : ℝ) ^ 2 / ((k : ℝ) - 1) * (Real.log h + Real.log h_d)) =
        ((k : ℝ) - 1) / (k : ℝ) * blockLogVol k B (j + 1) +
        2 * (k : ℝ) * (Real.log h + Real.log h_d) := by
      field_simp
    linarith
  exact le_of_mul_le_mul_left hscaled hfrac_pos

/-- Iterated block-volume bound: `V_0 ≤ V_j + j * (2 k² / (k - 1)) * log(h * h_d)`. -/
theorem blockLogVol_zero_le {n k p j : ℕ} {h h_d : ℝ} {B : Basis n}
    (hB : B.det ≠ 0) (hk : 2 ≤ k) (hh : 0 < h) (hhd : 0 < h_d)
    (hslide : IsSlideReduced k p h h_d B) (hj : j < p) :
    blockLogVol k B 0 ≤
      blockLogVol k B j + (j : ℝ) * (2 * (k : ℝ) ^ 2 / ((k : ℝ) - 1) * Real.log (h * h_d)) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hm : m < p := by omega
    have h1 := ih hm
    have h2 := blockLogVol_step hB hk hh hhd hslide hj
    push_cast
    linarith

/-- Telescoping sum of all `p` block log-volumes equals `logVol B (p * k)`. -/
theorem sum_blockLogVol {n k p : ℕ} (B : Basis n) :
    ∑ j ∈ Finset.range p, blockLogVol k B j = logVol B (p * k) := by
  induction p with
  | zero => simp [logVol, vol_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, blockLogVol]
    ring

private theorem sum_range_id_nat (m : ℕ) : ∑ j ∈ Finset.range m, j = m * (m - 1) / 2 := by
  have h2 : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, mul_add, ihr]
      cases r with
      | zero => simp
      | succ t =>
        change (t + 1) * t + 2 * (t + 1) = (t + 2) * (t + 1)
        ring
  omega

/-- Gama–Nguyen (2008) Theorem 1 (`[GN08, Thm 1]`): any slide-reduced basis `C` of `B`
with `n = p * k` (`k ≥ 2`, `p ≥ 1`) achieves exact Hermite factor
`γ = h * (h * h_d)^((n - k) / (2 * (k - 1)))`, which collapses to `h^((n - 1) / (k - 1))` when `h_d = h`
with zero `(1 + ε)` tour slack. -/
theorem hermiteShortVector_of_slideReduced {n k p a b_den : ℕ} {h h_d : ℝ} {B C : Basis n}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hh : 1 ≤ h) (hhd : 1 ≤ h_d)
    (hslide : IsSlideReduced k p h h_d C)
    (hγ : h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B (fun i => C i ⟨0, by nlinarith⟩) := by
  have hn_pos : 0 < n := by nlinarith
  have hC : C.det ≠ 0 := hsame.det_ne_zero hB
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hhd_pos : 0 < h_d := lt_of_lt_of_le zero_lt_one hhd
  have hhhd_pos : 0 < h * h_d := mul_pos hh_pos hhd_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn_real : (n : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hnp
  set γ : ℝ := h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) with hγ_def
  have hγ_pos : 0 < γ := mul_pos hh_pos (Real.rpow_pos_of_pos hhhd_pos _)
  apply hermiteShortVector_of_logVol_one hn_pos hB hsame hγ_pos hγ
  -- Sum `blockLogVol k C 0 ≤ blockLogVol k C j + j * step` over `j ∈ range p`
  set step : ℝ := 2 * (k : ℝ) ^ 2 / ((k : ℝ) - 1) * Real.log (h * h_d) with hstep_def
  have hsum_le : (p : ℝ) * blockLogVol k C 0 ≤
      logVol C n + ((p * (p - 1) / 2 : ℕ) : ℝ) * step := by
    have hsum := Finset.sum_le_sum (s := Finset.range p) fun j hj =>
      blockLogVol_zero_le hC hk hh_pos hhd_pos hslide (Finset.mem_range.mp hj)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_blockLogVol, ← hnp] at hsum
    have hsum_j : (∑ j ∈ Finset.range p, (j : ℝ)) = ((p * (p - 1) / 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_range_id_nat]
    rw [hsum_j, ← hstep_def] at hsum
    exact hsum
  have hp_div : ((p * (p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    have heven : 2 ∣ p * (p - 1) := by
      rcases Nat.even_or_odd p with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
    have hcast := Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)
    rw [Nat.cast_mul, Nat.cast_sub hp] at hcast
    simpa using hcast
  rw [hp_div] at hsum_le
  have hV0_div : blockLogVol k C 0 / (k : ℝ) ≤
      logVol C n / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / ((k : ℝ) - 1) * Real.log (h * h_d) := by
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    refine le_of_mul_le_mul_left ?_ hn_pos_r
    have hlhs : (n : ℝ) * (blockLogVol k C 0 / (k : ℝ)) = (p : ℝ) * blockLogVol k C 0 := by
      rw [hn_real]; field_simp
    have hrhs : (n : ℝ) * (logVol C n / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / ((k : ℝ) - 1) * Real.log (h * h_d)) =
        logVol C n + (p : ℝ) * ((p : ℝ) - 1) / 2 * step := by
      rw [hstep_def, hn_real]
      field_simp
    linarith
  have hp0 := hslide.primal 0 (by omega)
  have hgs0 : Real.log (gsSq C (0 * k)) = logVol C 1 := by
    rw [Nat.zero_mul, gsSq_zero hn_pos C, ← vol_one hn_pos C]; rfl
  rw [hgs0] at hp0
  have hvoln : logVol C n = logVol B n := by
    unfold logVol
    rw [vol_self, vol_self]
    have hsq : C.det ^ 2 = B.det ^ 2 := hsame.det_sq_eq
    exact congrArg Real.log (by exact_mod_cast hsq)
  have hlogγ : 2 * Real.log γ =
      2 * Real.log h + ((n : ℝ) - (k : ℝ)) / ((k : ℝ) - 1) * Real.log (h * h_d) := by
    rw [hγ_def, Real.log_mul hh_pos.ne' (Real.rpow_pos_of_pos hhhd_pos _).ne', Real.log_rpow hhhd_pos]
    field_simp
  unfold logVol at hp0 hV0_div hvoln
  rw [hvoln] at hV0_div
  linarith

/-- Symmetric `h_d = h` exponent collapse: `h * (h * h)^((n - k)/(2*(k - 1))) = h^((n - 1)/(k - 1))`. -/
theorem slide_symmetric_factor {n k : ℕ} {h : ℝ} (hk : 2 ≤ k) (hh : 0 < h) :
    h * (h * h) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) =
      h ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc h * (h * h) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1)))
      = h ^ (1 : ℝ) * (h ^ (2 : ℝ)) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) := by
          rw [Real.rpow_one, Real.rpow_two, sq]
    _ = h ^ (1 : ℝ) * h ^ (2 * (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1)))) := by
          rw [← Real.rpow_mul hh.le]
    _ = h ^ (1 + 2 * (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1)))) := by
          rw [← Real.rpow_add hh]
    _ = h ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) := by
          congr 1
          field_simp
          ring

end HermiteSVP.AnthropicLattice.Slide
