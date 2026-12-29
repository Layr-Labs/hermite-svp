/-
Ported and refactored from `anthropics/formal-math/lattices/proof/QL/Lattice/Reduce/`
(Apache 2.0, Copyright (c) 2026 Anthropic, PBC) for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
-/
import Submission.Step0Base.AnthropicLattice.GramCore

namespace HermiteSVP.AnthropicLattice

open Matrix Finset Real

/-! ## Generalized Siegel / Lovász Reduction and `[LLL82]` Hermite-SVP Bounds -/

/-- Generalized Siegel condition `‖b_i*‖² ≤ β * ‖b_{i+1}*‖²` for all `i + 1 < n`.
For `δ`-LLL (`δ ∈ (1/4, 1)`) with size-reduction `|μ| ≤ 1/2`, Lovász implies Siegel with `β = 1 / (δ - 1/4)`
(`β = 2` for standard `δ = 3/4`; `β = 50/37` for `δ = 99/100`). -/
def IsSiegelReduced {n : ℕ} (β : ℝ) (B : Basis n) : Prop :=
  ∀ i : ℕ, i + 1 < n → gsSq B i ≤ β * gsSq B (i + 1)

theorem IsSiegelReduced.gsSq_le {n : ℕ} {β : ℝ} {B : Basis n}
    (hβ : 0 ≤ β) (hred : IsSiegelReduced β B)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    gsSq B i ≤ β ^ (j - i) * gsSq B j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; simp
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    · have hik : i ≤ k := Nat.le_of_lt_succ hlt
      have hk : k < n := Nat.lt_of_succ_lt hj
      have h1 : gsSq B i ≤ β ^ (k - i) * gsSq B k := ih hik hk
      have h2 : gsSq B k ≤ β * gsSq B (k + 1) := hred k hj
      calc gsSq B i
          ≤ β ^ (k - i) * gsSq B k := h1
        _ ≤ β ^ (k - i) * (β * gsSq B (k + 1)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ _)
        _ = β ^ (k + 1 - i) * gsSq B (k + 1) := by
            rw [← mul_assoc, ← pow_succ, Nat.succ_sub hik]

theorem sum_range_id_eq (n : ℕ) : ∑ i ∈ Finset.range n, i = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ m =>
        change (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1)
        ring
  omega

/-- `[LLL82]` first-vector determinant bound: `‖b_0‖^(2n) ≤ β^(n(n-1)/2) * |det B|²`. -/
theorem IsSiegelReduced.gsSq_zero_pow_le_vol {n : ℕ} {β : ℝ} {B : Basis n}
    (hB : B.det ≠ 0) (hβ : 0 ≤ β) (hred : IsSiegelReduced β B) :
    (gsSq B 0) ^ n ≤ β ^ (n * (n - 1) / 2) * vol B n := by
  rw [vol_eq_prod_gsSq hB n]
  have hprod : ∀ m ≤ n, ∏ _i ∈ Finset.range m, gsSq B 0 ≤
      ∏ i ∈ Finset.range m, (β ^ i * gsSq B i) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hk : k < n := hm
      have hnonneg : 0 ≤ ∏ _i ∈ Finset.range k, gsSq B 0 :=
        Finset.prod_nonneg fun _ _ => (gsSq_pos hB 0).le
      exact mul_le_mul (ih (Nat.le_of_lt hk))
        (by simpa using hred.gsSq_le hβ (Nat.zero_le k) hk)
        (gsSq_pos hB 0).le (by exact hnonneg.trans (ih (Nat.le_of_lt hk)))
  calc (gsSq B 0) ^ n
      = ∏ _i ∈ Finset.range n, gsSq B 0 := by simp
    _ ≤ ∏ i ∈ Finset.range n, (β ^ i * gsSq B i) := hprod n le_rfl
    _ = (∏ i ∈ Finset.range n, β ^ i) * (∏ i ∈ Finset.range n, gsSq B i) :=
        Finset.prod_mul_distrib
    _ = β ^ (∑ i ∈ Finset.range n, i) * (∏ i ∈ Finset.range n, gsSq B i) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = β ^ (n * (n - 1) / 2) * (∏ i ∈ Finset.range n, gsSq B i) := by
        rw [sum_range_id_eq]

/-- Direct `HermiteSVP.HermiteShortVector` certificate from any Siegel-reduced basis `C` of `B`:
achieves exact Hermite factor `γ = β^((n-1)/4)`. -/
theorem hermiteShortVector_of_siegelReduced {n a b : ℕ} {β : ℝ} {B C : Basis n}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hβ : 1 ≤ β) (hred : IsSiegelReduced β C)
    (hγ : β ^ (((n - 1 : ℕ) : ℝ) / 4) ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) := by
  have hC : C.det ≠ 0 := hsame.det_ne_zero hB
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hγ_pos : 0 < β ^ (((n - 1 : ℕ) : ℝ) / 4) := Real.rpow_pos_of_pos hβ_pos _
  apply hermiteShortVector_of_logVol_one hn hB hsame hγ_pos hγ
  have hpow := hred.gsSq_zero_pow_le_vol hC hβ_pos.le
  rw [gsSq_zero hn C, ← vol_one hn C] at hpow
  have hvol1_pos : 0 < vol C 1 := vol_pos hC 1
  have hvoln_eq : vol C n = vol B n := by
    rw [vol_self, vol_self]
    have hsq : C.det ^ 2 = B.det ^ 2 := hsame.det_sq_eq
    exact_mod_cast hsq
  rw [hvoln_eq] at hpow
  have hvoln_pos : 0 < vol B n := vol_pos hB n
  have hlog_pow : Real.log ((vol C 1) ^ n) ≤ Real.log (β ^ (n * (n - 1) / 2) * vol B n) :=
    Real.log_le_log (pow_pos hvol1_pos n) (by exact hpow)
  rw [Real.log_pow, Real.log_mul (pow_pos hβ_pos _).ne' hvoln_pos.ne', Real.log_pow] at hlog_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    exact_mod_cast Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)
  rw [Real.log_rpow hβ_pos]
  rw [hdiv] at hlog_pow
  have hstep : (n : ℝ) * Real.log (vol C 1) ≤
      (n : ℝ) * (2 * (((n - 1 : ℕ) : ℝ) / 4 * Real.log β) + Real.log (vol B n) / (n : ℝ)) := by
    have hring : (n : ℝ) * (2 * (((n - 1 : ℕ) : ℝ) / 4 * Real.log β) + Real.log (vol B n) / (n : ℝ)) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 * Real.log β + Real.log (vol B n) := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_left hstep hn_pos

/-- Specialized `δ = 3/4` LLL (`β = 2`) Hermite-SVP certificate: `γ = 2^((n-1)/4)`. -/
theorem hermiteShortVector_of_lll34 {n a b : ℕ} {B C : Basis n}
    (hn : 0 < n) (hB : B.det ≠ 0) (hsame : SameLattice B C)
    (hred : IsSiegelReduced 2 C)
    (hγ : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 4) ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B (fun i => C i ⟨0, hn⟩) :=
  hermiteShortVector_of_siegelReduced hn hB hsame (by norm_num) hred hγ

/-! ## Lovász Potential `D(B)` and Explicit Worst-Case LLL Swap Termination Bound -/

/-- The Lovász potential `D(B) = ∏_{t=1}^{n-1} vol(B, t)` (`[LLL82, (1.23)]`). -/
def pot {n : ℕ} (B : Basis n) : ℝ :=
  ∏ t ∈ Finset.Ico 1 n, vol B t

theorem one_le_pot {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : 1 ≤ pot B := by
  unfold pot
  induction (Finset.Ico 1 n) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (one_le_vol hB a) ih

theorem pot_pos {n : ℕ} {B : Basis n} (hB : B.det ≠ 0) : 0 < pot B :=
  lt_of_lt_of_le zero_lt_one (one_le_pot hB)

/-- Explicit upper bound on `pot B` from `Challenge.lean`'s `EntriesFit bits B`. -/
theorem pot_le_of_entriesFit {n bits : ℕ} {B : Basis n}
    (hB : B.det ≠ 0) (hfit : EntriesFit bits B) :
    pot B ≤ ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (n * (n - 1) / 2) := by
  unfold pot
  set M : ℝ := (n : ℝ) * ((2 : ℝ) ^ bits) ^ 2
  have hM : 0 ≤ M := by positivity
  have hsum : ∑ t ∈ Finset.Ico 1 n, t = n * (n - 1) / 2 := by
    rw [← sum_range_id_eq n]
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext x; simp; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
  have hprod_le : ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ n) →
      ∏ t ∈ s, vol B t ≤ ∏ t ∈ s, M ^ t := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le : a ≤ n := hs a (Finset.mem_insert_self a s)
      have hs_le : ∀ t ∈ s, t ≤ n := fun t ht => hs t (Finset.mem_insert_of_mem ht)
      exact mul_le_mul (vol_le_of_entriesFit hB hfit ha_le) (ih hs_le)
        (Finset.prod_nonneg fun t _ => (vol_pos hB t).le) (pow_nonneg hM a)
  calc ∏ t ∈ Finset.Ico 1 n, vol B t
      ≤ ∏ t ∈ Finset.Ico 1 n, M ^ t := hprod_le _ (fun t ht => (Finset.mem_Ico.mp ht).2.le)
    _ = M ^ (∑ t ∈ Finset.Ico 1 n, t) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ = M ^ (n * (n - 1) / 2) := by rw [hsum]

/-- One Lovász swap at index `k ∈ [1, n)` that leaves all `t ≠ k` leading volumes invariant
and drops `vol C' k ≤ δ * vol C k` contracts `pot C' ≤ δ * pot C`. -/
theorem pot_swap_le {n k : ℕ} {δ : ℝ} {C C' : Basis n}
    (hC : C.det ≠ 0) (hk1 : 1 ≤ k) (hkn : k < n)
    (hdrop : vol C' k ≤ δ * vol C k)
    (hrest : ∀ t ∈ Finset.Ico 1 n, t ≠ k → vol C' t = vol C t) :
    pot C' ≤ δ * pot C := by
  have hk_mem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk1, hkn⟩
  rw [pot, pot, ← Finset.mul_prod_erase _ _ hk_mem, ← Finset.mul_prod_erase _ _ hk_mem, ← mul_assoc]
  have herase : ∏ t ∈ (Finset.Ico 1 n).erase k, vol C' t =
      ∏ t ∈ (Finset.Ico 1 n).erase k, vol C t :=
    Finset.prod_congr rfl fun t ht => hrest t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
  rw [herase]
  exact mul_le_mul_of_nonneg_right hdrop (Finset.prod_nonneg fun t _ => (vol_pos hC t).le)

/-- Explicit worst-case LLL swap count bound: if `S` Lovász swaps contract `pot` by `δ ∈ (0, 1)`
per swap starting from `B₀`, then `S ≤ log (pot B₀) / log (1 / δ)`. -/
theorem lll_swaps_le_log_pot {n S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hrun : pot B_S ≤ δ ^ S * pot B₀) :
    (S : ℝ) ≤ Real.log (pot B₀) / Real.log (1 / δ) := by
  have h1 : 1 ≤ δ ^ S * pot B₀ := (one_le_pot hBS).trans hrun
  have hlog : 0 ≤ Real.log (δ ^ S * pot B₀) := Real.log_nonneg h1
  rw [Real.log_mul (pow_pos hδ0 S).ne' (pot_pos hB₀).ne', Real.log_pow] at hlog
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hneg : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [le_div_iff₀ hlog_inv, hneg]
  linarith

/-- Explicit RV64IM swap count upper bound directly in terms of `EntriesFit bits B₀`. -/
theorem lll_swaps_le_of_entriesFit {n bits S : ℕ} {δ : ℝ} {B₀ B_S : Basis n}
    (hB₀ : B₀.det ≠ 0) (hBS : B_S.det ≠ 0) (hfit : EntriesFit bits B₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrun : pot B_S ≤ δ ^ S * pot B₀) :
    (S : ℝ) ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) *
      Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
  have hlog_inv : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  calc (S : ℝ)
      ≤ Real.log (pot B₀) / Real.log (1 / δ) := lll_swaps_le_log_pot hB₀ hBS hδ0 hδ1 hrun
    _ ≤ Real.log (((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) ^ (n * (n - 1) / 2)) / Real.log (1 / δ) :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (pot_pos hB₀) (pot_le_of_entriesFit hB₀ hfit)) hlog_inv.le
    _ = ((n * (n - 1) / 2 : ℕ) : ℝ) *
        Real.log ((n : ℝ) * ((2 : ℝ) ^ bits) ^ 2) / Real.log (1 / δ) := by
        rw [Real.log_pow]

end HermiteSVP.AnthropicLattice
