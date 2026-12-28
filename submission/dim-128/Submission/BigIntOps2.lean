import Submission.BigIntMul
import Submission.BigIntMulS

section _mod_Submission_AnthropicLattice_SlideCore
/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Cited/GN08/`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC), implementing Gama-Nguyen (2008) Slide Reduction Theorem 1,
stripped of abstract word-RAM wrappers and bridged directly to
`HermiteSVP.HermiteShortVector` (`theorem/Challenge.lean`, Lean v4.36.0).
-/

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

end _mod_Submission_AnthropicLattice_SlideCore

section _mod_Submission_AnthropicLattice_SlideTermination
/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Cited/GN08/`
(`Local.lean`, `Projected.lean`, `Reduce.lean`, `Poly.lean`; Apache 2.0, Copyright (c) 2026 Anthropic, PBC),
implementing Gama-Nguyen (2008) Slide Reduction Theorem 2 (explicit worst-case potential and iteration bounds),
stripped of abstract word-RAM (`QL.Poly` / `QL.Run` / `QL.Host` / `QL.Text`) wrappers and bridged directly to
`HermiteSVP.HermiteShortVector` and `RiscvDimensionInput` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0
-/

namespace HermiteSVP.AnthropicLattice.Slide

open Matrix Finset Real HermiteSVP.AnthropicLattice

/-! ## Gama-Nguyen Slide-Reduction Potential `P_k(B)` (`[GN08, Section 3.2]`) -/

/-- The Gama-Nguyen slide-reduction potential `P_k(B) = ∏_{j=0}^{p-1} vol(B, j * k)`
(equivalently `∏_{j=1}^{p-1} vol(B, j * k)` since `vol B 0 = 1`, and
`∏_{c < p * k, k ∣ c} vol(B, c)` matching `QL/Cited/GN08/Local.lean`). -/
def slidePot {n : ℕ} (k p : ℕ) (B : Basis n) : ℝ :=
  ∏ j ∈ Finset.range p, vol B (j * k)

theorem slidePot_eq_prod_Ico {n : ℕ} (k p : ℕ) (B : Basis n) :
    slidePot k p B = ∏ j ∈ Finset.Ico 1 p, vol B (j * k) := by
  cases p with
  | zero => simp [slidePot]
  | succ m =>
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x; simp; omega
    rw [slidePot, hsplit, Finset.prod_insert (by simp), Nat.zero_mul, vol_zero, one_mul]

/-- Exact equivalence with the divisibility-filtered product from `[GN08]` (`QL/Cited/GN08/Local.lean`). -/
theorem slidePot_eq_prod_filter {n k p : ℕ} (hk : 0 < k) (hnp : n = p * k) (B : Basis n) :
    slidePot k p B = ∏ c ∈ (Finset.range n).filter (k ∣ ·), vol B c := by
  unfold slidePot
  refine Finset.prod_bij (fun j _ => j * k) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hjp : j < p := Finset.mem_range.mp hj
    refine ⟨?_, dvd_mul_left k j⟩
    rw [hnp]
    exact Nat.mul_lt_mul_of_pos_right hjp hk
  · intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hk heq
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hlt, j, rfl⟩ := hc
    refine ⟨j, Finset.mem_range.mpr ?_, mul_comm j k⟩
    rw [hnp, mul_comm p k] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro _ _; rfl

/-- When block size `k = 1`, `slidePot 1 n B` collapses identically to the Lovász potential `pot B`. -/
theorem slidePot_one_eq_pot {n : ℕ} (B : Basis n) :
    slidePot 1 n B = pot B := by
  rw [slidePot_eq_prod_Ico]
  simp [pot]

theorem one_le_slidePot {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (k p : ℕ) :
    1 ≤ slidePot k p B := by
  unfold slidePot
  induction (Finset.range p) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (one_le_vol hB (a * k)) ih

theorem slidePot_pos {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) (k p : ℕ) :
    0 < slidePot k p B :=
  lt_of_lt_of_le zero_lt_one (one_le_slidePot hB k p)

theorem slidePot_le_of_vol_le {n k p : ℕ} {C C' : Basis n}
    (hC' : C'.det ≠ 0) (hle : ∀ j < p, vol C' (j * k) ≤ vol C (j * k)) :
    slidePot k p C' ≤ slidePot k p C := by
  unfold slidePot
  exact Finset.prod_le_prod₀ (fun j _ => (vol_pos hC' (j * k)).le)
    (fun j hj => hle j (Finset.mem_range.mp hj))

/-- Explicit initial upper bound on `slidePot k p B` directly from `Challenge.lean`'s `EntriesFit bits B`.
For `n = p * k`, the exponent `(p * (p - 1) / 2) * k` improves on `LLLCore.pot` by a factor of `k`. -/
theorem slidePot_le_of_entriesFit {n bits k p : ℕ} {B : Basis n}
    (hB : B.det ≠ 0) (hfit : EntriesFit bits B) (hpk : p * k ≤ n) :
    slidePot k p B ≤ ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (p * (p - 1) / 2 * k) := by
  unfold slidePot
  set M : ℝ := (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2
  have hM : 0 ≤ M := by positivity
  have hsum : ∑ j ∈ Finset.range p, j * k = p * (p - 1) / 2 * k := by
    rw [← Finset.sum_mul, sum_range_id_eq p]
  have hprod_le : ∏ j ∈ Finset.range p, vol B (j * k) ≤ ∏ j ∈ Finset.range p, M ^ (j * k) := by
    refine Finset.prod_le_prod₀ (fun j _ => (vol_pos hB (j * k)).le) fun j hj => ?_
    have hjp : j < p := Finset.mem_range.mp hj
    have hjk_le : j * k ≤ n := (Nat.mul_le_mul_right k hjp.le).trans hpk
    exact vol_le_of_entriesFit hB hfit hjk_le
  calc ∏ j ∈ Finset.range p, vol B (j * k)
      ≤ ∏ j ∈ Finset.range p, M ^ (j * k) := hprod_le
    _ = M ^ (∑ j ∈ Finset.range p, j * k) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = M ^ (p * (p - 1) / 2 * k) := by rw [hsum]

/-- Direct `RiscvDimensionInput d B` wrapper for the initial slide-potential upper bound. -/
theorem slidePot_le_of_riscvInput {d n k p : ℕ} {B : Basis n}
    (hin : RiscvDimensionInput d B) (hpk : p * k ≤ n) :
    slidePot k p B ≤
      ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) ^ (p * (p - 1) / 2 * k) :=
  slidePot_le_of_entriesFit hin.1 hin.2 hpk

/-! ## One-Iteration Invariance and Contraction (`[GN08, Section 3.2]`) -/

/-- One-iteration slide-potential contraction: if a primal or dual slide step contracts block
boundary `j < p` by `δ` (`vol C' (j * k) ≤ δ * vol C (j * k)`) while preserving all other
block-boundary volumes `vol C' (i * k) = vol C (i * k)` (`i ≠ j`), then `slidePot` contracts by `δ`. -/
theorem slidePot_contract_at {n k p j : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hj : j < p)
    (hdrop : vol C' (j * k) ≤ δ * vol C (j * k))
    (hrest : ∀ i < p, i ≠ j → vol C' (i * k) = vol C (i * k)) :
    slidePot k p C' ≤ δ * slidePot k p C := by
  have hj_mem : j ∈ Finset.range p := Finset.mem_range.mpr hj
  rw [slidePot, slidePot, ← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem,
    ← mul_assoc]
  have herase : ∏ i ∈ (Finset.range p).erase j, vol C' (i * k) =
      ∏ i ∈ (Finset.range p).erase j, vol C (i * k) :=
    Finset.prod_congr rfl fun i hi =>
      hrest i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  rw [herase]
  exact mul_le_mul_of_nonneg_right hdrop (Finset.prod_nonneg fun i _ => (vol_pos hC (i * k)).le)

/-- Monotone form of slide-potential contraction (matching `QL/Cited/GN08/Local.lean` `potential_drop`):
other block boundaries only need to be non-increasing (`vol C' (i * k) ≤ vol C (i * k)`). -/
theorem slidePot_contract_of_le {n k p j : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hC' : C'.det ≠ 0) (hδ : 0 ≤ δ) (hj : j < p)
    (hdrop : vol C' (j * k) ≤ δ * vol C (j * k))
    (hle : ∀ i < p, i ≠ j → vol C' (i * k) ≤ vol C (i * k)) :
    slidePot k p C' ≤ δ * slidePot k p C := by
  have hj_mem : j ∈ Finset.range p := Finset.mem_range.mpr hj
  rw [slidePot, slidePot, ← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem,
    ← mul_assoc]
  have herase : ∏ i ∈ (Finset.range p).erase j, vol C' (i * k) ≤
      ∏ i ∈ (Finset.range p).erase j, vol C (i * k) :=
    Finset.prod_le_prod₀ (fun i _ => (vol_pos hC' (i * k)).le) fun i hi =>
      hle i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  exact mul_le_mul hdrop herase
    (Finset.prod_nonneg fun i _ => (vol_pos hC' (i * k)).le)
    (mul_nonneg hδ (vol_pos hC (j * k)).le)

/-- Dual-step boundary-volume drop (`[GN08]` `vol_drop`): if `vol C' (c + 1) = vol C (c + 1)`
and the last Gram-Schmidt squared norm `gsSq C c` grows by at least `δ⁻¹` (`gsSq C c ≤ δ * gsSq C' c`),
then `vol C' c ≤ δ * vol C c`. -/
theorem vol_drop_of_gsSq_boost {n c : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hC' : C'.det ≠ 0)
    (hsame : vol C' (c + 1) = vol C (c + 1))
    (hboost : gsSq C c ≤ δ * gsSq C' c) :
    vol C' c ≤ δ * vol C c := by
  rw [vol_succ hC' c, vol_succ hC c] at hsame
  refine le_of_mul_le_mul_right ?_ (gsSq_pos hC' c)
  calc vol C' c * gsSq C' c
      = vol C c * gsSq C c := hsame
    _ ≤ vol C c * (δ * gsSq C' c) := mul_le_mul_of_nonneg_left hboost (vol_pos hC c).le
    _ = δ * vol C c * gsSq C' c := by ring

/-- `[GN08, Section 3.2]` norm-slack specialization: if a dual step lengthens `‖b_c*‖` by `(1 + ε)`
(so `(1 + ε)² * gsSq C c ≤ gsSq C' c`) while preserving `vol C' (c + 1) = vol C (c + 1)`,
then `vol C' c ≤ ((1 + ε) ^ 2)⁻¹ * vol C c` and hence `vol C' c ≤ (1 + ε)⁻¹ * vol C c`. -/
theorem vol_drop_of_gsSq_eps_sq {n c : ℕ} {ε : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hC' : C'.det ≠ 0) (hε : 0 < ε)
    (hsame : vol C' (c + 1) = vol C (c + 1))
    (hboost : (1 + ε) ^ 2 * gsSq C c ≤ gsSq C' c) :
    vol C' c ≤ ((1 + ε) ^ 2)⁻¹ * vol C c := by
  have h1 : 0 < (1 + ε) ^ 2 := by positivity
  refine vol_drop_of_gsSq_boost hC hC' hsame ?_
  calc gsSq C c
      = ((1 + ε) ^ 2)⁻¹ * ((1 + ε) ^ 2 * gsSq C c) := by field_simp
    _ ≤ ((1 + ε) ^ 2)⁻¹ * gsSq C' c := mul_le_mul_of_nonneg_left hboost (inv_nonneg.mpr h1.le)

theorem vol_drop_of_gsSq_eps {n c : ℕ} {ε : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hC' : C'.det ≠ 0) (hε : 0 < ε)
    (hsame : vol C' (c + 1) = vol C (c + 1))
    (hboost : (1 + ε) ^ 2 * gsSq C c ≤ gsSq C' c) :
    vol C' c ≤ (1 + ε)⁻¹ * vol C c := by
  have hle : ((1 + ε) ^ 2)⁻¹ ≤ (1 + ε)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by linarith)]
    nlinarith
  exact (vol_drop_of_gsSq_eps_sq hC hC' hε hsame hboost).trans
    (mul_le_mul_of_nonneg_right hle (vol_pos hC c).le)

/-- Any block-unimodular primal update inside block `[j * k, (j + 1) * k)` preserves every
block-boundary volume and hence leaves `slidePot k p` identically unchanged. -/
theorem slidePot_eq_of_primalBlock {n k p j : ℕ} {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular (j * k) k U) :
    slidePot k p (C * U) = slidePot k p C := by
  unfold slidePot
  refine Finset.prod_congr rfl fun i _ => ?_
  apply hU.vol_eq_outside C
  rcases le_or_gt i j with hij | hji
  · exact .inl (Nat.mul_le_mul_right k hij)
  · right
    have hj1 : j + 1 ≤ i := hji
    calc j * k + k = (j + 1) * k := by ring
      _ ≤ i * k := Nat.mul_le_mul_right k hj1

/-- Elementary size reduction `C_i ← C_i - q * C_j` (`j < i`) preserves `slidePot k p`. -/
theorem slidePot_colUpdate_eq {n k p : ℕ} (C : Basis n) {i j : Fin n} (hji : j < i) (q : ℤ) :
    slidePot k p (colUpdate C i j q) = slidePot k p C := by
  unfold slidePot
  exact Finset.prod_congr rfl fun t _ => vol_colUpdate_eq C hji q (t * k)

/-- Block-unimodular dual step on shifted block `[j * k + 1, (j + 1) * k + 1)` (`j + 1 < p`,
`1 ≤ k`): lengthening `gsSq` at boundary `(j + 1) * k` by `δ⁻¹` contracts `slidePot k p` by `δ`. -/
theorem slidePot_contract_of_dualBlock {n k p j : ℕ} {δ : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hk : 1 ≤ k) (hj : j + 1 < p) (hC : C.det ≠ 0)
    (hU : IsBlockUnimodular (j * k + 1) k U)
    (hboost : gsSq C ((j + 1) * k) ≤ δ * gsSq (C * U) ((j + 1) * k)) :
    slidePot k p (C * U) ≤ δ * slidePot k p C := by
  have hCU : (C * U).det ≠ 0 := SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hC
  have hsame_end : vol (C * U) ((j + 1) * k + 1) = vol C ((j + 1) * k + 1) := by
    apply hU.vol_eq_of_ge C
    have heq : j * k + 1 + k = (j + 1) * k + 1 := by ring
    omega
  have hdrop : vol (C * U) ((j + 1) * k) ≤ δ * vol C ((j + 1) * k) :=
    vol_drop_of_gsSq_boost hC hCU hsame_end hboost
  refine slidePot_contract_at hC hj hdrop fun i _ hne => ?_
  apply hU.vol_eq_outside C
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hij : i ≤ j := by omega
    calc i * k ≤ j * k := Nat.mul_le_mul_right k hij
      _ ≤ j * k + 1 := Nat.le_succ _
  · right
    have hi2 : j + 2 ≤ i := hgt
    have hmul : (j + 2) * k ≤ i * k := Nat.mul_le_mul_right k hi2
    have hadd : j * k + 1 + k ≤ (j + 2) * k := by
      calc j * k + 1 + k ≤ j * k + k + k := by omega
        _ = (j + 2) * k := by ring
    exact hadd.trans hmul

/-- Adjacent LLL boundary swap `C_{j*k - 1} ↔ C_{j*k}` (`1 ≤ j < p`) with boundary volume drop
`vol C' (j * k) ≤ δ * vol C (j * k)` contracts `slidePot k p` by `δ`. -/
theorem slidePot_contract_of_boundarySwap {n k p j : ℕ} {δ : ℝ} {C : Basis n}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjp : j < p) (hjk : j * k < n) (hC : C.det ≠ 0)
    (hdrop : vol (colSwap C ⟨j * k - 1, by omega⟩ ⟨j * k, hjk⟩) (j * k) ≤ δ * vol C (j * k)) :
    slidePot k p (colSwap C ⟨j * k - 1, by omega⟩ ⟨j * k, hjk⟩) ≤ δ * slidePot k p C := by
  have hjk1 : 1 ≤ j * k := Nat.mul_pos (by omega) hk
  refine slidePot_contract_at hC hjp hdrop fun i _ hne => ?_
  refine vol_colSwap_adj_ne C hjk1 hjk ?_
  intro heq
  exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) heq)

/-! ## Host-Free Slide-Reduction Trace and `[GN08, Theorem 2]` Worst-Case Iteration Bound -/

/-- One nontrivial contractive slide step (primal boundary swap or dual block DSVP update)
preserving the lattice and contracting `slidePot k p` by `δ`. -/
structure SlideStep {n : ℕ} (k p : ℕ) (δ : ℝ) (C C' : Basis n) : Prop where
  same : SameLattice C C'
  contract : slidePot k p C' ≤ δ * slidePot k p C

theorem SlideStep.of_boundaryDrop {n k p j : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hj : j < p) (hsame : SameLattice C C')
    (hdrop : vol C' (j * k) ≤ δ * vol C (j * k))
    (hrest : ∀ i < p, i ≠ j → vol C' (i * k) = vol C (i * k)) :
    SlideStep k p δ C C' where
  same := hsame
  contract := slidePot_contract_at hC hj hdrop hrest

theorem SlideStep.of_dualBlock {n k p j : ℕ} {δ : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hk : 1 ≤ k) (hj : j + 1 < p) (hC : C.det ≠ 0)
    (hU : IsBlockUnimodular (j * k + 1) k U)
    (hboost : gsSq C ((j + 1) * k) ≤ δ * gsSq (C * U) ((j + 1) * k)) :
    SlideStep k p δ C (C * U) where
  same := ⟨U, hU.unimodular, rfl⟩
  contract := slidePot_contract_of_dualBlock hk hj hC hU hboost

theorem SlideStep.of_boundarySwap {n k p j : ℕ} {δ : ℝ} {C : Basis n}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjp : j < p) (hjk : j * k < n) (hC : C.det ≠ 0)
    (hdrop : vol (colSwap C ⟨j * k - 1, by omega⟩ ⟨j * k, hjk⟩) (j * k) ≤ δ * vol C (j * k)) :
    SlideStep k p δ C (colSwap C ⟨j * k - 1, by omega⟩ ⟨j * k, hjk⟩) where
  same := sameLattice_colSwap C ⟨j * k - 1, by omega⟩ ⟨j * k, hjk⟩
  contract := slidePot_contract_of_boundarySwap hk hj1 hjp hjk hC hdrop

/-- Host-free relational slide-reduction run recording `S` nontrivial contractive steps
(interleaved with arbitrary potential-nonincreasing lattice-preserving operations such as
primal block HKZ reductions, size reductions, and interior LLL swaps). -/
inductive SlideRun {n : ℕ} (k p : ℕ) (δ : ℝ) : ℕ → Basis n → Basis n → Prop
  | refl (C : Basis n) : SlideRun k p δ 0 C C
  | neutral {S : ℕ} {C D E : Basis n} :
      SlideRun k p δ S C D →
      SameLattice D E →
      slidePot k p E ≤ slidePot k p D →
      SlideRun k p δ S C E
  | contract {S : ℕ} {C D E : Basis n} :
      SlideRun k p δ S C D →
      SlideStep k p δ D E →
      SlideRun k p δ (S + 1) C E

theorem SlideRun.sameLattice {n k p S : ℕ} {δ : ℝ} {C C' : Basis n}
    (hrun : SlideRun k p δ S C C') : SameLattice C C' := by
  induction hrun with
  | refl C => exact SameLattice.refl C
  | neutral _ hsame _ ih => exact ih.trans hsame
  | contract _ hstep ih => exact ih.trans hstep.same

theorem SlideRun.pot_le {n k p S : ℕ} {δ : ℝ} {C C' : Basis n}
    (hδ : 0 ≤ δ) (hrun : SlideRun k p δ S C C') :
    slidePot k p C' ≤ δ ^ S * slidePot k p C := by
  induction hrun with
  | refl C => simp
  | neutral _ _ hle ih => exact hle.trans ih
  | @contract m C D E _ hstep ih =>
    calc slidePot k p E
        ≤ δ * slidePot k p D := hstep.contract
      _ ≤ δ * (δ ^ m * slidePot k p C) := mul_le_mul_of_nonneg_left ih hδ
      _ = δ ^ (m + 1) * slidePot k p C := by rw [pow_succ', mul_assoc]

/-- Explicit worst-case slide-step bound from the initial potential:
if `S` contractive steps reduce `slidePot` by `δ ∈ (0, 1)` each, then
`S ≤ log (slidePot k p B₀) / log (1 / δ)`. -/
theorem slide_steps_le_log_pot {n k p S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpot : slidePot k p B_S ≤ δ ^ S * slidePot k p B₀) :
    (S : ℝ) ≤ Real.log (slidePot k p B₀) / Real.log (1 / δ) := by
  have h1 : 1 ≤ δ ^ S * slidePot k p B₀ := (one_le_slidePot hBS k p).trans hpot
  have hlog : 0 ≤ Real.log (δ ^ S * slidePot k p B₀) := Real.log_nonneg h1
  rw [Real.log_mul (pow_pos hδ0 S).ne' (slidePot_pos hB₀ k p).ne', Real.log_pow] at hlog
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hneg : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [le_div_iff₀ hlog_inv, hneg]
  linarith

/-- `[GN08, Theorem 2]` worst-case slide-iteration bound directly in terms of `EntriesFit bits B₀`
(potential-contraction hypothesis form, matching `LLLCore.lll_swaps_le_of_entriesFit`). -/
theorem slide_steps_le_of_entriesFit_pot {n bits k p S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hfit : EntriesFit bits B₀) (hpk : p * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpot : slidePot k p B_S ≤ δ ^ S * slidePot k p B₀) :
    (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
      Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  calc (S : ℝ)
      ≤ Real.log (slidePot k p B₀) / Real.log (1 / δ) :=
          slide_steps_le_log_pot hB₀ hBS hδ0 hδ1 hpot
    _ ≤ Real.log (((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (p * (p - 1) / 2 * k)) / Real.log (1 / δ) :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (slidePot_pos hB₀ k p) (slidePot_le_of_entriesFit hB₀ hfit hpk))
          hlog_inv.le
    _ = ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
          Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
        rw [Real.log_pow]

/-- `[GN08, Theorem 2]` worst-case slide-iteration bound for any `SlideRun k p δ S B₀ B_S`
starting from a basis satisfying `EntriesFit bits B₀`. -/
theorem slide_steps_le_of_entriesFit {n bits k p S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hfit : EntriesFit bits B₀) (hpk : p * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrun : SlideRun k p δ S B₀ B_S) :
    (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
      Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) :=
  slide_steps_le_of_entriesFit_pot hB₀ (hrun.sameLattice.det_ne_zero hB₀) hfit hpk hδ0 hδ1
    (hrun.pot_le hδ0.le)

/-- Direct `RiscvDimensionInput d B₀` wrapper for the worst-case slide-iteration bound. -/
theorem slide_steps_le_of_riscvInput {d n k p S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hin : RiscvDimensionInput d B₀) (hpk : p * k ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrun : SlideRun k p δ S B₀ B_S) :
    (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
      Real.log ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) / Real.log (1 / δ) :=
  slide_steps_le_of_entriesFit hin.1 hin.2 hpk hδ0 hδ1 hrun

/-! ## Discrete Termination Measure `slideFalls` (`[GN08]` `Projected.lean` / `Reduce.lean`) -/

/-- Discrete `[GN08]` potential-drop counter `⌊log_{1/δ}(x)⌋₊` (equals `falls` in
`QL/Cited/GN08/Projected.lean` when `δ = 3 / 4`). -/
noncomputable def slideFalls (δ x : ℝ) : ℕ :=
  ⌊Real.logb (1 / δ) x⌋₊

theorem slideFalls_mono {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) (hxy : x ≤ y) :
    slideFalls δ x ≤ slideFalls δ y :=
  Nat.floor_mono (Real.logb_le_logb_of_le ((one_lt_div hδ0).mpr hδ1) hx hxy)

/-- Every `δ`-contractive step strictly decreases `slideFalls δ`. -/
theorem slideFalls_lt {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 1 ≤ x) (hxy : x ≤ δ * y) :
    slideFalls δ x < slideFalls δ y := by
  have hbase : 1 < 1 / δ := (one_lt_div hδ0).mpr hδ1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy_pos : 0 < y := by nlinarith
  have hlog_nn : 0 ≤ Real.logb (1 / δ) x := Real.logb_nonneg hbase hx
  have hmul : (1 / δ) * x ≤ y := by
    have h1 : (1 / δ) * x ≤ (1 / δ) * (δ * y) :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    have h2 : (1 / δ) * (δ * y) = y := by field_simp
    linarith
  have hstep : Real.logb (1 / δ) x + 1 ≤ Real.logb (1 / δ) y := by
    calc Real.logb (1 / δ) x + 1
        = Real.logb (1 / δ) (1 / δ) + Real.logb (1 / δ) x := by
            rw [Real.logb_self_eq_one hbase, add_comm]
      _ = Real.logb (1 / δ) ((1 / δ) * x) :=
            (Real.logb_mul (by positivity) hx_pos.ne').symm
      _ ≤ Real.logb (1 / δ) y := Real.logb_le_logb_of_le hbase (by positivity) hmul
  exact (Nat.floor_add_one hlog_nn).ge.trans (Nat.floor_mono hstep)

/-- Exact discrete step bound: `S ≤ slideFalls δ (slidePot k p B₀)` for any `SlideRun`. -/
theorem slideRun_steps_le_slideFalls {n k p S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrun : SlideRun k p δ S B₀ B_S) :
    S ≤ slideFalls δ (slidePot k p B₀) := by
  have hBS : B_S.det ≠ 0 := hrun.sameLattice.det_ne_zero hB₀
  have hreal := slide_steps_le_log_pot hB₀ hBS hδ0 hδ1 (hrun.pot_le hδ0.le)
  have hlogb : Real.log (slidePot k p B₀) / Real.log (1 / δ) =
      Real.logb (1 / δ) (slidePot k p B₀) := by
    rw [Real.logb]
  rw [hlogb] at hreal
  exact Nat.le_floor hreal

/-- Anthropic `[GN08]` constant `δ = 3 / 4` (`ε = 1 / 3`) bit-length bound matching `Projected.lean`
`falls_le`: since `(4 / 3)^3 = 64 / 27 ≥ 2`, `x ≤ 2^d` implies `slideFalls (3 / 4) x ≤ 3 * d`. -/
theorem slideFalls_three_fourths_le {x : ℝ} {d : ℕ} (hx : 0 < x) (hle : x ≤ (2 : ℝ) ^ d) :
    slideFalls (3 / 4) x ≤ 3 * d := by
  have hbase : (1 : ℝ) < 1 / (3 / 4 : ℝ) := by norm_num
  have hpow : x ≤ (1 / (3 / 4 : ℝ)) ^ (3 * d) := by
    calc x ≤ (2 : ℝ) ^ d := hle
      _ ≤ ((1 / (3 / 4 : ℝ)) ^ 3) ^ d := by
            refine pow_le_pow_left₀ (by norm_num) ?_ d
            norm_num
      _ = (1 / (3 / 4 : ℝ)) ^ (3 * d) := (pow_mul _ 3 d).symm
  refine Nat.floor_le_of_le ?_
  calc Real.logb (1 / (3 / 4 : ℝ)) x
      ≤ Real.logb (1 / (3 / 4 : ℝ)) ((1 / (3 / 4 : ℝ)) ^ (3 * d)) :=
          Real.logb_le_logb_of_le hbase hx hpow
    _ = ((3 * d : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one]

/-- Pure natural-number worst-case step bound for `δ = 3 / 4` (`ε = 1 / 3`) when `n ≤ 2 ^ logN`:
`S ≤ 3 * (p * (p - 1) / 2 * k) * (logN + 2 * bits)`. -/
theorem slide_steps_le_nat_three_fourths {n bits logN k p S : ℕ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hfit : EntriesFit bits B₀) (hpk : p * k ≤ n)
    (hn_pow : n ≤ 2 ^ logN) (hrun : SlideRun k p (3 / 4) S B₀ B_S) :
    S ≤ 3 * (p * (p - 1) / 2 * k * (logN + 2 * bits)) := by
  refine (slideRun_steps_le_slideFalls hB₀ (by norm_num) (by norm_num) hrun).trans ?_
  refine slideFalls_three_fourths_le (slidePot_pos hB₀ k p) ?_
  have hbase : (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2 ≤ (2 : ℝ) ^ (logN + 2 * bits) := by
    have hn_r : (n : ℝ) ≤ (2 : ℝ) ^ logN := by exact_mod_cast hn_pow
    calc (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2
        ≤ (2 : ℝ) ^ logN * ((2 : ℝ) ^ bits) ^ 2 :=
            mul_le_mul_of_nonneg_right hn_r (by positivity)
      _ = (2 : ℝ) ^ (logN + 2 * bits) := by
            rw [← pow_mul, ← pow_add, mul_comm bits 2]
  calc slidePot k p B₀
      ≤ ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (p * (p - 1) / 2 * k) :=
          slidePot_le_of_entriesFit hB₀ hfit hpk
    _ ≤ ((2 : ℝ) ^ (logN + 2 * bits)) ^ (p * (p - 1) / 2 * k) :=
          pow_le_pow_left₀ (by positivity) hbase _
    _ = (2 : ℝ) ^ (p * (p - 1) / 2 * k * (logN + 2 * bits)) := by
          rw [← pow_mul, mul_comm]

/-! ## End-to-End Bounded-Step Slide Reduction Certificates (`[GN08, Theorems 1 and 2]`) -/

/-- Combined `[GN08, Theorems 1 and 2]` certificate for `EntriesFit bits B₀`:
any `SlideRun k p δ S B₀ C` terminating at a slide-reduced basis `C` simultaneously certifies:
1. `HermiteShortVector a b_den B₀ (col 0 of C)` with exact factor `h * (h * h_d)^((n - k)/(2*(k - 1)))`,
2. Explicit worst-case step bound `S ≤ (p(p-1)/2 * k) * log(n * 2^(2*bits)) / log(1/δ)`. -/
theorem slide_bounded_certificate {n bits k p S a b_den : ℕ} {h h_d δ : ℝ} {B₀ C : Basis n}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hB₀ : B₀.det ≠ 0) (hfit : EntriesFit bits B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h) (hhd : 1 ≤ h_d)
    (hrun : SlideRun k p δ S B₀ C)
    (hslide : IsSlideReduced k p h h_d C)
    (hγ : h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (fun i => C i ⟨0, by nlinarith⟩) ∧
      (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) :=
  ⟨hermiteShortVector_of_slideReduced hnp hk hp hB₀ hrun.sameLattice hh hhd hslide hγ,
    slide_steps_le_of_entriesFit hB₀ hfit (by omega) hδ0 hδ1 hrun⟩

/-- Direct `RiscvDimensionInput d B₀` end-to-end bounded-step Slide Reduction certificate. -/
theorem slide_bounded_certificate_input {d n k p S a b_den : ℕ} {h h_d δ : ℝ} {B₀ C : Basis n}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hin : RiscvDimensionInput d B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h) (hhd : 1 ≤ h_d)
    (hrun : SlideRun k p δ S B₀ C)
    (hslide : IsSlideReduced k p h h_d C)
    (hγ : h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (fun i => C i ⟨0, by nlinarith⟩) ∧
      (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) / Real.log (1 / δ) :=
  slide_bounded_certificate hnp hk hp hin.1 hin.2 hδ0 hδ1 hh hhd hrun hslide hγ

/-- Symmetric `h_d = h` end-to-end bounded-step Slide Reduction certificate for `RiscvDimensionInput`:
achieves exact Hermite factor `h ^ ((n - 1) / (k - 1))` with zero tour slack and bounded steps. -/
theorem slide_bounded_symmetric_certificate_input {d n k p S a b_den : ℕ} {h δ : ℝ} {B₀ C : Basis n}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hin : RiscvDimensionInput d B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h)
    (hrun : SlideRun k p δ S B₀ C)
    (hslide : IsSlideReduced k p h h C)
    (hγ : h ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (fun i => C i ⟨0, by nlinarith⟩) ∧
      (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) / Real.log (1 / δ) := by
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hγ' : h * (h * h) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ) := by
    rwa [slide_symmetric_factor hk hh_pos]
  exact slide_bounded_certificate_input hnp hk hp hin hδ0 hδ1 hh hh hrun hslide hγ'

end HermiteSVP.AnthropicLattice.Slide

end _mod_Submission_AnthropicLattice_SlideTermination

section _mod_Submission_AnthropicLattice_FPSlideBridge
/-
Copyright (c) 2026 Anthropic, PBC. Adapted for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Fixed-point Cholesky / row-major basis bridge to `SlideCore` and `SlideTermination`:
connects row-vector bases `R : Fin n → Fin n → ℤ` (as used in `hermite-svp` RV64IM solvers),
mutual row-lattice equivalence `SameRowLat`, multiplicative `gsSq` block-product inequalities
(including fixed-point Cholesky relative-error slack `(1 + η) / (1 - η)`), and exact block-SVP
minimizers directly to `Slide.IsSlideReduced`, `Slide.hermiteShortVector_of_slideReduced`,
and `Slide.slide_bounded_symmetric_certificate_input`.
-/

namespace HermiteSVP.AnthropicLattice.FPBridge

open Matrix Finset Real HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.Slide

/-! ## Row-Major Basis ↔ Column-Major `HermiteSVP.Basis` Conversion -/

/-- Convert a row-major integer basis `R` (rows are lattice vectors) into column-major `Basis n`. -/
def rowToCol {n : ℕ} (R : Fin n → Fin n → ℤ) : Basis n :=
  (Matrix.of R)ᵀ

/-- Row-lattice membership: `v = ∑ j, c j * R j`. -/
def InRowLat {n : ℕ} (R : Fin n → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  ∃ c : Fin n → ℤ, ∀ r : Fin n, v r = ∑ j : Fin n, c j * R j r

/-- Mutual row-lattice equivalence matching `hermite-svp`'s `SameRowLat`. -/
def SameRowLat {n : ℕ} (R₀ R : Fin n → Fin n → ℤ) : Prop :=
  (∀ i : Fin n, InRowLat R₀ (R i)) ∧ (∀ i : Fin n, InRowLat R (R₀ i))

theorem rowToCol_apply {n : ℕ} (R : Fin n → Fin n → ℤ) (i j : Fin n) :
    rowToCol R i j = R j i :=
  rfl

theorem rowToCol_col {n : ℕ} (R : Fin n → Fin n → ℤ) (j : Fin n) :
    (fun i => rowToCol R i j) = R j :=
  rfl

theorem colGram_rowToCol {n : ℕ} (R : Fin n → Fin n → ℤ) (i j : Fin n) :
    colGram (rowToCol R) i j = ∑ r : Fin n, R i r * R j r := by
  simp [colGram, rowToCol, Matrix.mul_apply]

/-- Convert mutual `SameRowLat` (between the transpose of column basis `B` and row basis `R`)
into unimodular `SameLattice B (rowToCol R)`. -/
theorem sameLattice_rowToCol_of_sameRowLat {n : ℕ} {B : Basis n} {R : Fin n → Fin n → ℤ}
    (hB : B.det ≠ 0) (hs : SameRowLat (fun i j => B j i) R) :
    SameLattice B (rowToCol R) := by
  choose U hU using hs.1
  choose V hV using hs.2
  let M_U : Matrix (Fin n) (Fin n) ℤ := Matrix.of U
  let M_V : Matrix (Fin n) (Fin n) ℤ := Matrix.of V
  have hR_eq : Matrix.of R = M_U * Bᵀ := by
    ext i r
    simpa [M_U, Matrix.mul_apply] using hU i r
  have hBT_eq : Bᵀ = M_V * Matrix.of R := by
    ext i r
    simpa [M_V, Matrix.mul_apply] using hV i r
  have hdet_BT : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hdet_eq : Bᵀ.det = M_V.det * M_U.det * Bᵀ.det := by
    conv_lhs => rw [hBT_eq, hR_eq]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
  have hVU_det : M_V.det * M_U.det = 1 := by
    have : (M_V.det * M_U.det) * Bᵀ.det = 1 * Bᵀ.det := by linarith
    exact mul_right_cancel₀ hdet_BT this
  refine ⟨M_Uᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact isUnit_iff_exists_inv.mpr ⟨M_V.det, by rw [mul_comm]; exact hVU_det⟩
  · unfold rowToCol
    rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ## Block-Product Telescoping and Multiplicative → Logarithmic Slide Bridges -/

/-- Exact telescoping product of `m` consecutive Gram-Schmidt squared norms starting at `a`:
`vol C (a + m) = vol C a * ∏ t ∈ range m, gsSq C (a + t)`. -/
theorem vol_add_eq_mul_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    vol C (a + m) = vol C a * ∏ t ∈ Finset.range m, gsSq C (a + t) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, vol_succ hC (a + r)]

/-- Ratio of leading volumes equals the product of the intervening `gsSq` values. -/
theorem vol_div_eq_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    vol C (a + m) / vol C a = ∏ t ∈ Finset.range m, gsSq C (a + t) := by
  rw [vol_add_eq_mul_prod_gsSq hC a m, mul_div_cancel_left₀ _ (vol_pos hC a).ne']

/-- Log-volume difference over `[a, a + m)` equals `log (∏ t ∈ range m, gsSq C (a + t))`. -/
theorem logVol_sub_eq_log_prod_gsSq {n : ℕ} {C : Basis n} (hC : C.det ≠ 0) (a m : ℕ) :
    logVol C (a + m) - logVol C a = Real.log (∏ t ∈ Finset.range m, gsSq C (a + t)) := by
  unfold logVol
  rw [← Real.log_div (vol_pos hC (a + m)).ne' (vol_pos hC a).ne', vol_div_eq_prod_gsSq hC a m]

/-- Convert multiplicative primal block bounds (`gsSq (j*k)^k ≤ h^(2k) * vol((j+1)*k)/vol(j*k)`)
directly into `Slide.IsPrimalSlide k p h C`. -/
theorem isPrimalSlide_of_pow {n k p : ℕ} {h : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq C (j * k) ^ k ≤ h ^ (2 * k) * (vol C ((j + 1) * k) / vol C (j * k))) :
    IsPrimalSlide k p h C := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgs_pos : 0 < gsSq C (j * k) := gsSq_pos hC (j * k)
  have hvol_ratio_pos : 0 < vol C ((j + 1) * k) / vol C (j * k) :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log (pow_pos hgs_pos k) (hprimal j hj)
  rw [Real.log_pow, Real.log_mul (pow_pos hh _).ne' hvol_ratio_pos.ne', Real.log_pow,
    Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne'] at hlog
  have hblock : Real.log (vol C ((j + 1) * k)) - Real.log (vol C (j * k)) = blockLogVol k C j := rfl
  rw [hblock] at hlog
  refine le_of_mul_le_mul_left ?_ hk_pos
  have hrhs : (k : ℝ) * (2 * Real.log h + blockLogVol k C j / (k : ℝ)) =
      ((2 * k : ℕ) : ℝ) * Real.log h + blockLogVol k C j := by
    push_cast; field_simp
  linarith

/-- Convert multiplicative primal block bounds stated directly in terms of `gsSq` products
(matching `FPCholeskyInv`'s `gsSqQ` array) into `Slide.IsPrimalSlide k p h C`. -/
theorem isPrimalSlide_of_gsSq_prod {n k p : ℕ} {h : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq C (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) :
    IsPrimalSlide k p h C := by
  refine isPrimalSlide_of_pow hC hk hh fun j hj => ?_
  have hidx : (j + 1) * k = j * k + k := by ring
  rw [hidx, vol_div_eq_prod_gsSq hC (j * k) k]
  exact hprimal j hj

/-- Convert multiplicative dual block bounds (`vol((j+1)*k + 1)/vol(j*k + 1) ≤ h_d^(2k) * gsSq((j+1)*k)^k`)
directly into `Slide.IsDualSlide k p h_d C`. -/
theorem isDualSlide_of_pow {n k p : ℕ} {h_d : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d)
    (hdual : ∀ j : ℕ, j + 1 < p →
      vol C ((j + 1) * k + 1) / vol C (j * k + 1) ≤ h_d ^ (2 * k) * gsSq C ((j + 1) * k) ^ k) :
    IsDualSlide k p h_d C := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgs_pos : 0 < gsSq C ((j + 1) * k) := gsSq_pos hC _
  have hvol_ratio_pos : 0 < vol C ((j + 1) * k + 1) / vol C (j * k + 1) :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log hvol_ratio_pos (hdual j hj)
  rw [Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne',
    Real.log_mul (pow_pos hhd _).ne' (pow_pos hgs_pos k).ne',
    Real.log_pow, Real.log_pow] at hlog
  rw [div_le_iff₀ hk_pos]
  have hrhs : (2 * Real.log h_d + Real.log (gsSq C ((j + 1) * k))) * (k : ℝ) =
      ((2 * k : ℕ) : ℝ) * Real.log h_d + (k : ℝ) * Real.log (gsSq C ((j + 1) * k)) := by
    push_cast; ring
  unfold logVol
  linarith

/-- Convert multiplicative dual block bounds stated directly in terms of `gsSq` products
(matching `FPCholeskyInv`'s `gsSqQ` array) into `Slide.IsDualSlide k p h_d C`. -/
theorem isDualSlide_of_gsSq_prod {n k p : ℕ} {h_d : ℝ} {C : Basis n}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d)
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤ h_d ^ (2 * k) * gsSq C ((j + 1) * k) ^ k) :
    IsDualSlide k p h_d C := by
  refine isDualSlide_of_pow hC hk hhd fun j hj => ?_
  have hidx : (j + 1) * k + 1 = j * k + 1 + k := by ring
  rw [hidx, vol_div_eq_prod_gsSq hC (j * k + 1) k]
  exact hdual j hj

/-! ## Fixed-Point Relative-Error Slack Absorbers (`FPCholeskyInv` `D / 2^P ≈ gsSq`) -/

/-- Absorb fixed-point relative Cholesky error `(1 - η) * gsSq ≤ approx ≤ (1 + η) * gsSq`
into an explicit primal block factor `h * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem isPrimalSlide_of_fp_approx {n k p : ℕ} {h η : ℝ} {C : Basis n} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hk : 0 < k) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hD_lo : ∀ t < p * k, (1 - η) * gsSq C t ≤ D t)
    (hD_hi : ∀ t < p * k, D t ≤ (1 + η) * gsSq C t)
    (hfp : ∀ j : ℕ, j < p →
      D (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, D (j * k + t)) :
    IsPrimalSlide k p (h * Real.sqrt ((1 + η) / (1 - η))) C := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine isPrimalSlide_of_gsSq_prod hC hk (mul_pos hh (Real.sqrt_pos.mpr hrat_pos)) fun j hj => ?_
  have hjk_lt : j * k < p * k := Nat.mul_lt_mul_of_pos_right hj hk
  have hlhs : ((1 - η) * gsSq C (j * k)) ^ k ≤ D (j * k) ^ k :=
    pow_le_pow_left₀ (mul_nonneg h1m.le (gsSq_pos hC _).le) (hD_lo (j * k) hjk_lt) k
  have hprod_hi : ∀ m ≤ k, ∏ t ∈ Finset.range m, D (j * k + t) ≤
      ∏ t ∈ Finset.range m, ((1 + η) * gsSq C (j * k + t)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < k := hm
      have hidx : j * k + r < p * k := by
        have : (j + 1) * k ≤ p * k := Nat.mul_le_mul_right k hj
        nlinarith
      have hDr_nn : 0 ≤ D (j * k + r) :=
        (mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ hidx)
      have hprod_nn : 0 ≤ ∏ t ∈ Finset.range r, ((1 + η) * gsSq C (j * k + t)) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg h1p.le (gsSq_pos hC _).le
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_hi _ hidx) hDr_nn hprod_nn
  have hrhs : ∏ t ∈ Finset.range k, D (j * k + t) ≤
      (1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t) := by
    calc ∏ t ∈ Finset.range k, D (j * k + t)
        ≤ ∏ t ∈ Finset.range k, ((1 + η) * gsSq C (j * k + t)) := hprod_hi k le_rfl
      _ = (∏ _t ∈ Finset.range k, (1 + η)) * ∏ t ∈ Finset.range k, gsSq C (j * k + t) :=
          Finset.prod_mul_distrib
      _ = (1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t) := by simp
  have hcomb : (1 - η) ^ k * gsSq C (j * k) ^ k ≤
      h ^ (2 * k) * ((1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) := by
    rw [← mul_pow]
    exact hlhs.trans ((hfp j hj).trans (mul_le_mul_of_nonneg_left hrhs (pow_nonneg hh.le _)))
  have hsqrt_pow : (h * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * k) =
      h ^ (2 * k) * ((1 + η) / (1 - η)) ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ k := pow_pos h1m k
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ k * (h ^ (2 * k) * ((1 + η) ^ k / (1 - η) ^ k) *
      ∏ t ∈ Finset.range k, gsSq C (j * k + t)) =
      h ^ (2 * k) * ((1 + η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + t)) := by
    field_simp
  linarith

/-- Symmetric dual fixed-point relative Cholesky error absorber: absorbs
`(1 - η) * gsSq ≤ D ≤ (1 + η) * gsSq` into dual block factor `h_d * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem isDualSlide_of_fp_approx {n k p : ℕ} {h_d η : ℝ} {C : Basis n} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hk : 0 < k) (hhd : 0 < h_d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hD_lo : ∀ t < p * k, (1 - η) * gsSq C t ≤ D t)
    (hD_hi : ∀ t < p * k, D t ≤ (1 + η) * gsSq C t)
    (hfp : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, D (j * k + 1 + t) ≤ h_d ^ (2 * k) * D ((j + 1) * k) ^ k) :
    IsDualSlide k p (h_d * Real.sqrt ((1 + η) / (1 - η))) C := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine isDualSlide_of_gsSq_prod hC hk (mul_pos hhd (Real.sqrt_pos.mpr hrat_pos)) fun j hj => ?_
  have hj1_lt : (j + 1) * k < p * k := Nat.mul_lt_mul_of_pos_right hj hk
  have hprod_lo : ∀ m ≤ k, ∏ t ∈ Finset.range m, ((1 - η) * gsSq C (j * k + 1 + t)) ≤
      ∏ t ∈ Finset.range m, D (j * k + 1 + t) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < k := hm
      have hidx : j * k + 1 + r < p * k := by
        have : (j + 1) * k < p * k := hj1_lt
        nlinarith
      have hprod_nn : 0 ≤ ∏ t ∈ Finset.range r, D (j * k + 1 + t) :=
        Finset.prod_nonneg fun t ht => by
          have ht_idx : j * k + 1 + t < p * k := by
            have := Finset.mem_range.mp ht
            nlinarith
          exact (mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ ht_idx)
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_lo _ hidx)
        (mul_nonneg h1m.le (gsSq_pos hC _).le) hprod_nn
  have hlhs : (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤
      ∏ t ∈ Finset.range k, D (j * k + 1 + t) := by
    calc (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t)
        = (∏ _t ∈ Finset.range k, (1 - η)) * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) := by simp
      _ = ∏ t ∈ Finset.range k, ((1 - η) * gsSq C (j * k + 1 + t)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ t ∈ Finset.range k, D (j * k + 1 + t) := hprod_lo k le_rfl
  have hrhs_D : D ((j + 1) * k) ^ k ≤ ((1 + η) * gsSq C ((j + 1) * k)) ^ k :=
    pow_le_pow_left₀
      ((mul_nonneg h1m.le (gsSq_pos hC _).le).trans (hD_lo _ hj1_lt))
      (hD_hi _ hj1_lt) k
  have hcomb : (1 - η) ^ k * ∏ t ∈ Finset.range k, gsSq C (j * k + 1 + t) ≤
      h_d ^ (2 * k) * ((1 + η) ^ k * gsSq C ((j + 1) * k) ^ k) := by
    rw [← mul_pow]
    exact hlhs.trans ((hfp j hj).trans (mul_le_mul_of_nonneg_left hrhs_D (pow_nonneg hhd.le _)))
  have hsqrt_pow : (h_d * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * k) =
      h_d ^ (2 * k) * ((1 + η) / (1 - η)) ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ k := pow_pos h1m k
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ k * (h_d ^ (2 * k) * ((1 + η) ^ k / (1 - η) ^ k) *
      gsSq C ((j + 1) * k) ^ k) =
      h_d ^ (2 * k) * ((1 + η) ^ k * gsSq C ((j + 1) * k) ^ k) := by
    field_simp
  linarith

/-! ## Direct End-to-End Row-Major Slide Certificates for `HermiteSVP` -/

/-- Direct `HermiteShortVector` certificate for a row-major output basis `R` satisfying
`SameRowLat (fun i j => B₀ j i) R` and multiplicative `gsSq`-product primal/dual slide bounds. -/
theorem hermiteShortVector_of_rowSlide_gsSq {n k p a b_den : ℕ} {h h_d : ℝ}
    {B₀ : Basis n} {R : Fin n → Fin n → ℤ}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hB₀ : B₀.det ≠ 0) (hsame : SameRowLat (fun i j => B₀ j i) R)
    (hh : 1 ≤ h) (hhd : 1 ≤ h_d)
    (hprimal : ∀ j : ℕ, j < p →
      gsSq (rowToCol R) (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + t))
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + 1 + t) ≤
        h_d ^ (2 * k) * gsSq (rowToCol R) ((j + 1) * k) ^ k)
    (hγ : h * (h * h_d) ^ (((n : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R ⟨0, by nlinarith⟩) := by
  have hlat : SameLattice B₀ (rowToCol R) := sameLattice_rowToCol_of_sameRowLat hB₀ hsame
  have hR_det : (rowToCol R).det ≠ 0 := hlat.det_ne_zero hB₀
  have hslide : IsSlideReduced k p h h_d (rowToCol R) :=
    ⟨isPrimalSlide_of_gsSq_prod hR_det (by omega) (lt_of_lt_of_le zero_lt_one hh) hprimal,
     isDualSlide_of_gsSq_prod hR_det (by omega) (lt_of_lt_of_le zero_lt_one hhd) hdual⟩
  exact hermiteShortVector_of_slideReduced hnp hk hp hB₀ hlat hh hhd hslide hγ

/-- End-to-end bounded-step symmetric (`h_d = h`) row-major Slide Reduction certificate
directly taking `RiscvDimensionInput d B₀` and yielding `γ = h^((n-1)/(k-1))` plus the
explicit worst-case step bound. -/
theorem rowSlide_bounded_symmetric_certificate_input {d n k p S a b_den : ℕ} {h δ : ℝ}
    {B₀ : Basis n} {R : Fin n → Fin n → ℤ}
    (hnp : n = p * k) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hin : RiscvDimensionInput d B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h)
    (hrun : SlideRun k p δ S B₀ (rowToCol R))
    (hprimal : ∀ j : ℕ, j < p →
      gsSq (rowToCol R) (j * k) ^ k ≤ h ^ (2 * k) * ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + t))
    (hdual : ∀ j : ℕ, j + 1 < p →
      ∏ t ∈ Finset.range k, gsSq (rowToCol R) (j * k + 1 + t) ≤
        h ^ (2 * k) * gsSq (rowToCol R) ((j + 1) * k) ^ k)
    (hγ : h ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R ⟨0, by nlinarith⟩) ∧
      (S : ℝ) ≤ ((p * (p - 1) / 2 * k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits d) ^ 2) / Real.log (1 / δ) := by
  have hR_det : (rowToCol R).det ≠ 0 := hrun.sameLattice.det_ne_zero hin.1
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hslide : IsSlideReduced k p h h (rowToCol R) :=
    ⟨isPrimalSlide_of_gsSq_prod hR_det (by omega) hh_pos hprimal,
     isDualSlide_of_gsSq_prod hR_det (by omega) hh_pos hdual⟩
  exact slide_bounded_symmetric_certificate_input hnp hk hp hin hδ0 hδ1 hh hrun hslide hγ

end HermiteSVP.AnthropicLattice.FPBridge

end _mod_Submission_AnthropicLattice_FPSlideBridge
