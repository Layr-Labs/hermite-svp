import Submission.SublatticeCompose
import Submission.LLLReduced

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-!
# Progressive LLL: Potential-Ratio Termination Theorem & RV64 Stage Composition

This module is standalone (imports `Submission.SublatticeCompose` and `Submission.LLLReduced`)
and provides:

1. **Tight Potential-Ratio Theorem (directly over `IsLLLReduced δ₁ B₁`):**
   - `cauchy_binet_diag`: diagonal Cauchy–Binet formula
     `(Wᵀ * diagonal d * W).det = ∑ S, (∏ r, d (eS r)) * (W.submatrix eS id).det ^ 2`.
   - `det_mul_upperTri_eq_of_max_sum`: for unit upper-triangular `R` and a `k`-row subset `S*`
     maximizing `∑_{x ∈ S} x.val` among nonzero `k × k` minors of `U`,
     `((R * U).submatrix eS* id).det = (U.submatrix eS* id).det`.
   - `prefix_det_ratio_le`: for `1 / 4 < δ₁`, `IsLLLReduced δ₁ B₁`, `|U.det| = 1`, `B₂ = B₁ * U`,
     and `1 ≤ k < n`:
     `(prefixGramDet B₁ k hk : ℚ) ≤ (1 / (δ₁ - 1 / 4)) ^ (k * (n - k)) * (prefixGramDet B₂ k hk : ℚ)`.
   - `lllPotential_ratio_le` & `lllPotentialR_ratio_le`:
     `(lllPotential B₁) ^ 6 ≤ (1 / (δ₁ - 1 / 4)) ^ (n * (n * n - 1)) * (lllPotential B₂) ^ 6`
     and `lllPotentialR B₁ ≤ ρ₁ ^ ((n * (n * n - 1) : ℝ) / 6) * lllPotentialR B₂`.
   - `progressive_stage2_swaps_le`: swap-count termination bound for stage 2 starting from
     a `δ₁`-LLL reduced basis.

2. **Clean Fixed Progressive LLL Stage & RV64 Composition:**
   - Fixes the `MachineStage` syntax error from `ProgressiveLLL.lean:103` and adds an explicit
     `Layout : B → Riscv.State → Prop` precondition so real RV64IM subroutines can instantiate it.
   - Provides `Stage`, `Compatible`, `compose`, `Chain`, `chain_run`, `MachineStage`,
     `composeMachine`, `composeMachine_W`, `composeMachine_S`, and `IsLLLReduced` instantiations.
-/

set_option autoImplicit false

namespace HermiteSVP.ProgressiveLLL

open Matrix HermiteSVP.Compose
open scoped BigOperators Matrix

/-! ## Section 1: Cauchy–Binet & Tight Potential-Ratio Theorem -/

/-- Determinant of the leading `k × k` Gram matrix `(prefixColsRect B k hk)ᵀ * prefixColsRect B k hk`. -/
def prefixGramDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (hk : k ≤ n) : ℤ :=
  ((prefixColsRect B k hk)ᵀ * prefixColsRect B k hk).det

theorem prefixGramDet_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B)
    (k : ℕ) (hk : k ≤ n) : 0 < prefixGramDet B k hk :=
  fullRank_prefixColsRect B hfr hk

theorem prefixGramDet_eq_prod_gsNormSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (hk : k ≤ n) :
    (prefixGramDet B k hk : ℚ) = ∏ r : Fin k, gsNormSq B (Fin.castLE hk r) :=
  gram_det_prefixColsRect B hk

/-- Rational LLL potential: `∏_{k=1}^{n-1} det(B_{[0,k)}ᵀ B_{[0,k)})`. -/
noncomputable def lllPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ℚ :=
  ∏ k ∈ Finset.Ico 1 n, if hk : k ≤ n then (prefixGramDet B k hk : ℚ) else 1

/-- Real LLL potential: `(lllPotential B : ℝ)`. -/
noncomputable def lllPotentialR {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  (lllPotential B : ℝ)

theorem lllPotential_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B) :
    0 < lllPotential B := by
  unfold lllPotential
  refine Finset.prod_pos fun k hk => ?_
  have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
  rw [dif_pos hkn]
  exact_mod_cast prefixGramDet_pos B hfr k hkn

theorem lllPotentialR_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B) :
    0 < lllPotentialR B := by
  unfold lllPotentialR
  exact_mod_cast lllPotential_pos B hfr

theorem lllPotentialR_eq_prod_sublatticeDet_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hfr : FullRank B) :
    lllPotentialR B =
      ∏ k ∈ Finset.Ico 1 n,
        if hk : k ≤ n then (sublatticeDet (prefixColsRect B k hk)) ^ 2 else 1 := by
  unfold lllPotentialR lllPotential
  rw [Rat.cast_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
  rw [dif_pos hkn, dif_pos hkn, Rat.cast_intCast]
  have hnn : (0 : ℝ) ≤ ((prefixGramDet B k hkn : ℤ) : ℝ) := by
    exact_mod_cast (prefixGramDet_pos B hfr k hkn).le
  exact (Real.sq_sqrt hnn).symm

/-- Row-expansion determinant identity:
`det ((R * U).submatrix f id) = ∑ φ, (∏ r, R (f r) (φ r)) * det (U.submatrix φ id)`. -/
theorem det_mul_submatrix {n k : ℕ} (R : Matrix (Fin n) (Fin n) ℚ)
    (U : Matrix (Fin n) (Fin k) ℚ) (f : Fin k → Fin n) :
    ((R * U).submatrix f id).det =
      ∑ φ : Fin k → Fin n, (∏ r : Fin k, R (f r) (φ r)) * (U.submatrix φ id).det := by
  rw [← Matrix.det_transpose ((R * U).submatrix f id), Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℚ) * ∏ r : Fin k, ((R * U).submatrix f id)ᵀ (σ r) r =
        ∑ φ : Fin k → Fin n,
          (∏ r : Fin k, R (f r) (φ r)) * ((Equiv.Perm.sign σ : ℚ) * ∏ r : Fin k, U (φ r) (σ r)) := by
    intro σ
    have hprod : ∏ r : Fin k, ((R * U).submatrix f id)ᵀ (σ r) r =
        ∑ φ : Fin k → Fin n, ∏ r : Fin k, (R (f r) (φ r) * U (φ r) (σ r)) := by
      have heq : ∀ r : Fin k, ((R * U).submatrix f id)ᵀ (σ r) r =
          ∑ l : Fin n, R (f r) l * U l (σ r) := fun r => by
        simp [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      simp_rw [heq]
      exact Fintype.prod_sum (fun r l => R (f r) l * U l (σ r))
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Matrix.det_transpose (U.submatrix φ id), Matrix.det_apply']
  rfl

/-- Helper: every injective `φ : Fin k → Fin n` factors uniquely as `(S.orderEmbOfFin hS) ∘ τ`
for `S = image φ univ` and `τ : Equiv.Perm (Fin k)`. -/
private theorem injective_factor_perm {n k : ℕ} {φ : Fin k → Fin n} (hφ : Function.Injective φ) :
    let S : Finset (Fin n) := Finset.univ.image φ
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ hφ, Finset.card_fin]
    ∃ τ : Equiv.Perm (Fin k), φ = fun r => S.orderEmbOfFin hS (τ r) := by
  intro S hS
  let f := S.orderEmbOfFin hS
  have hmem : ∀ r : Fin k, φ r ∈ Set.range f := fun r => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem φ (Finset.mem_univ r)
  let g : Fin k → Fin k := fun r => Classical.choose (hmem r)
  have hg : ∀ r : Fin k, f (g r) = φ r := fun r => Classical.choose_spec (hmem r)
  have hginj : Function.Injective g := fun a b hab => by
    apply hφ
    rw [← hg a, ← hg b, hab]
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  exact ⟨τ, funext fun r => (hg r).symm⟩

/-- Diagonal Cauchy–Binet formula for `W : Matrix (Fin n) (Fin k) ℚ` and `d : Fin n → ℚ`. -/
theorem cauchy_binet_diag {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℚ) (d : Fin n → ℚ) :
    (Wᵀ * Matrix.diagonal d * W).det =
      ∑ S ∈ (Finset.univ.powersetCard k).attach,
        (∏ r : Fin k, d (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2 r)) *
          (W.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det ^ 2 := by
  -- Step 1: Expand Gram determinant using `det_apply'` and `Fintype.prod_sum`.
  have hexp : (Wᵀ * Matrix.diagonal d * W).det =
      ∑ φ : Fin k → Fin n,
        (∏ r : Fin k, d (φ r)) * (∏ r : Fin k, W (φ r) r) * (W.submatrix φ id).det := by
    rw [Matrix.det_apply']
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℚ) * ∏ r : Fin k, (Wᵀ * Matrix.diagonal d * W) (σ r) r =
          ∑ φ : Fin k → Fin n,
            (∏ r : Fin k, d (φ r)) * (∏ r : Fin k, W (φ r) r) *
              ((Equiv.Perm.sign σ : ℚ) * ∏ r : Fin k, W (φ r) (σ r)) := by
      intro σ
      have heq : ∀ r : Fin k, (Wᵀ * Matrix.diagonal d * W) (σ r) r =
          ∑ l : Fin n, (d l * W l r) * W l (σ r) := fun r => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hprod : ∏ r : Fin k, (Wᵀ * Matrix.diagonal d * W) (σ r) r =
          ∑ φ : Fin k → Fin n, ∏ r : Fin k, ((d (φ r) * W (φ r) r) * W (φ r) (σ r)) := by
        simp_rw [heq]
        exact Fintype.prod_sum (fun r l => (d l * W l r) * W l (σ r))
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose (W.submatrix φ id), Matrix.det_apply']
    rfl
  rw [hexp]
  -- Step 2: Restrict to injective `φ : Fin k → Fin n`.
  have hinj_sum :
      ∑ φ : Fin k → Fin n,
        (∏ r : Fin k, d (φ r)) * (∏ r : Fin k, W (φ r) r) * (W.submatrix φ id).det =
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin n => Function.Injective φ),
        (∏ r : Fin k, d (φ r)) * (∏ r : Fin k, W (φ r) r) * (W.submatrix φ id).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hnot => ?_
    have hni : ¬ Function.Injective φ := by
      simpa [Finset.mem_filter] using hnot
    have hex : ∃ a b : Fin k, a ≠ b ∧ φ a = φ b := by
      by_contra h
      push_neg at h
      exact hni fun a b hab => by_contra fun hne => h a b hne hab
    obtain ⟨a, b, hab, hφeq⟩ := hex
    have hdet0 : (W.submatrix φ id).det = 0 :=
      Matrix.det_zero_of_row_eq hab (funext fun c => by simp [Matrix.submatrix_apply, hφeq])
    rw [hdet0, mul_zero]
  rw [hinj_sum]
  -- Step 3: Biject injective `φ` with `(S, τ)` where `S ∈ powersetCard k` and `τ : Perm (Fin k)`.
  let P : Finset {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} :=
    (Finset.univ.powersetCard k).attach
  let embOf : {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} → (Fin k ↪o Fin n) :=
    fun S => S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  let toInj : {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} × Equiv.Perm (Fin k) →
      (Fin k → Fin n) :=
    fun p r => embOf p.1 (p.2 r)
  have hbij :
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin n => Function.Injective φ),
        (∏ r : Fin k, d (φ r)) * (∏ r : Fin k, W (φ r) r) * (W.submatrix φ id).det =
      ∑ p ∈ P ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        (∏ r : Fin k, d (toInj p r)) * (∏ r : Fin k, W (toInj p r) r) *
          (W.submatrix (toInj p) id).det := by
    symm
    refine Finset.sum_nbij toInj ?_ ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a b hab
      exact p.2.injective ((embOf p.1).injective hab)
    · intro p₁ _ p₂ _ heq
      have hset : p₁.1.1 = p₂.1.1 := by
        have h1 : Finset.univ.image (toInj p₁) = p₁.1.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, toInj]
          constructor
          · rintro ⟨r, rfl⟩
            exact Finset.orderEmbOfFin_mem _ _ _
          · intro hx
            have hx' : x ∈ Set.range (embOf p₁.1) := by
              show x ∈ Set.range (p₁.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p₁.1.2).2)
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨s, hs⟩ := hx'
            exact ⟨p₁.2.symm s, by simp [hs]⟩
        have h2 : Finset.univ.image (toInj p₂) = p₂.1.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, toInj]
          constructor
          · rintro ⟨r, rfl⟩
            exact Finset.orderEmbOfFin_mem _ _ _
          · intro hx
            have hx' : x ∈ Set.range (embOf p₂.1) := by
              show x ∈ Set.range (p₂.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p₂.1.2).2)
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨s, hs⟩ := hx'
            exact ⟨p₂.2.symm s, by simp [hs]⟩
        rw [← h1, ← h2, heq]
      have hp1 : p₁.1 = p₂.1 := Subtype.ext hset
      have hτ : p₁.2 = p₂.2 := by
        ext r
        have hr : embOf p₁.1 (p₁.2 r) = embOf p₂.1 (p₂.2 r) := congrFun heq r
        rw [hp1] at hr
        exact congrArg Fin.val ((embOf p₂.1).injective hr)
      exact Prod.ext hp1 hτ
    · intro φ hφ
      have hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
      let S : Finset (Fin n) := Finset.univ.image φ
      have hcard : S.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hmemP : S ∈ Finset.univ.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      obtain ⟨τ, hτ⟩ := injective_factor_perm hinj
      refine ⟨(⟨S, hmemP⟩, τ), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩), ?_⟩
      exact hτ.symm
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  -- Step 4: Collapse the inner sum over `τ : Perm (Fin k)` to `det(W_{S,:})^2`.
  refine Finset.sum_congr rfl fun S _ => ?_
  let f := S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2
  have hinner : ∀ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, d (f (τ r))) * (∏ r : Fin k, W (f (τ r)) r) * (W.submatrix (f ∘ τ) id).det =
        (∏ r : Fin k, d (f r)) * (W.submatrix f id).det *
          ((Equiv.Perm.sign τ : ℚ) * ∏ r : Fin k, W (f (τ r)) r) := by
    intro τ
    have hd_perm : ∏ r : Fin k, d (f (τ r)) = ∏ r : Fin k, d (f r) :=
      Equiv.prod_comp τ (fun r => d (f r))
    have hdet_perm : (W.submatrix (f ∘ τ) id).det =
        (Equiv.Perm.sign τ : ℚ) * (W.submatrix f id).det := by
      have : W.submatrix (f ∘ τ) id = (W.submatrix f id).submatrix τ id := rfl
      rw [this, Matrix.det_permute]
    rw [hd_perm, hdet_perm]
    ring
  change ∑ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, d (f (τ r))) * (∏ r : Fin k, W (f (τ r)) r) * (W.submatrix (f ∘ τ) id).det =
    (∏ r : Fin k, d (f r)) * (W.submatrix f id).det ^ 2
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hdet_eq : ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℚ) * ∏ r : Fin k, W (f (τ r)) r =
      (W.submatrix f id).det := by
    rw [Matrix.det_apply']
    rfl
  rw [hdet_eq]
  ring

/-- For any strictly increasing `f : Fin k ↪o Fin n`, we have `r.val ≤ (f r).val ≤ n - k + r.val`. -/
private theorem orderEmb_bounds {n k : ℕ} (f : Fin k ↪o Fin n) (r : Fin k) :
    r.val ≤ (f r).val ∧ (f r).val ≤ n - k + r.val := by
  constructor
  · have haux : ∀ i : ℕ, (hi : i < k) → i ≤ (f ⟨i, hi⟩).val := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hlt : f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩ :=
          f.strictMono (by show i < i + 1; omega)
        have h1 := ih (Nat.lt_of_succ_lt hi)
        have h2 : (f ⟨i, Nat.lt_of_succ_lt hi⟩).val < (f ⟨i + 1, hi⟩).val := hlt
        omega
    exact haux r.val r.isLt
  · have haux : ∀ d : ℕ, (hd : d < k) → (f ⟨k - 1 - d, by omega⟩).val + d < n := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using (f ⟨k - 1 - 0, by omega⟩).isLt
      | succ d ih =>
        intro hd
        have hlt : f ⟨k - 1 - (d + 1), by omega⟩ < f ⟨k - 1 - d, by omega⟩ :=
          f.strictMono (by show k - 1 - (d + 1) < k - 1 - d; omega)
        have h1 := ih (by omega)
        have h2 : (f ⟨k - 1 - (d + 1), by omega⟩).val < (f ⟨k - 1 - d, by omega⟩).val := hlt
        omega
    have hr := haux (k - 1 - r.val) (by omega)
    have hidx : (⟨k - 1 - (k - 1 - r.val), by omega⟩ : Fin k) = r := by
      apply Fin.ext
      have := r.isLt
      dsimp only
      omega
    rw [hidx] at hr
    omega

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- **Tight prefix determinant ratio bound** under a unimodular change of basis `B₂ = B₁ * U`. -/
theorem prefix_det_ratio_le {n k : ℕ} {δ₁ : ℚ}
    (B₁ B₂ U : Matrix (Fin n) (Fin n) ℤ)
    (hδ : (1 : ℚ) / 4 < δ₁)
    (hδ1 : δ₁ ≤ 1)
    (hL : IsLLLReduced δ₁ B₁)
    (hUdet : |U.det| = 1)
    (hB₂ : B₂ = B₁ * U)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (prefixGramDet B₁ k hkn.le : ℚ) ≤
      (1 / (δ₁ - 1 / 4)) ^ (k * (n - k)) * (prefixGramDet B₂ k hkn.le : ℚ) := by
  have hk : k ≤ n := hkn.le
  let Uk : Matrix (Fin n) (Fin k) ℤ := prefixColsRect U k hk
  let Ukq : Matrix (Fin n) (Fin k) ℚ := Uk.map fun x : ℤ => (x : ℚ)
  let R : Matrix (Fin n) (Fin n) ℚ := gsTriU B₁
  let W : Matrix (Fin n) (Fin k) ℚ := R * Ukq
  let P : Finset {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} :=
    (Finset.univ.powersetCard k).attach
  -- Step 1: `Uk` has full rank, so by Cauchy–Binet some `k × k` minor of `Uk` is nonzero.
  have hU_fr : FullRank U := by
    rw [fullRank_iff_det_ne_zero]
    intro h0
    rw [h0, abs_zero] at hUdet
    norm_num at hUdet
  have hUk_fr : FullRank Uk := fullRank_prefixColsRect U hU_fr hk
  let good : Finset {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} :=
    P.filter fun S =>
      (Uk.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det ≠ 0
  have hgood_ne : good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ S ∈ P,
        (Ukq.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det = 0 := by
      intro S hSP
      have hnot : S ∉ good := by rw [hemp]; exact Finset.notMem_empty S
      have hz : (Uk.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det = 0 := by
        simpa [good, hSP] using hnot
      have hmap : (Ukq.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det =
          ((Uk.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det : ℚ) := by
        rw [Int.cast_det]; rfl
      rw [hmap, hz, Int.cast_zero]
    have hsum0 : (Ukqᵀ * Matrix.diagonal (fun _ => (1 : ℚ)) * Ukq).det = 0 := by
      rw [cauchy_binet_diag Ukq (fun _ => 1)]
      exact Finset.sum_eq_zero fun S hS => by rw [hall S hS]; ring
    have hgram : (Ukqᵀ * Matrix.diagonal (fun _ => (1 : ℚ)) * Ukq).det =
        (((Ukᵀ * Uk).det : ℤ) : ℚ) := by
      simp only [Matrix.diagonal_one, Matrix.mul_one, Int.cast_det]
      congr 1
      ext i j
      simp [Ukq, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hgram] at hsum0
    have hpos : (0 : ℚ) < (((Ukᵀ * Uk).det : ℤ) : ℚ) := by exact_mod_cast hUk_fr
    linarith
  -- Step 2: Pick `S* ∈ good` maximizing `∑_{x ∈ S} x.val`.
  let wt : {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} → ℕ :=
    fun S => ∑ x ∈ S.val, x.val
  obtain ⟨Sstar, hSstar_good, hSstar_max⟩ := Finset.exists_max_image good wt hgood_ne
  let f := Sstar.val.orderEmbOfFin (Finset.mem_powersetCard.mp Sstar.prop).2
  have hUk_det_ne : (Uk.submatrix f id).det ≠ 0 := (Finset.mem_filter.mp hSstar_good).2
  have hUkq_det_sq_ge : (1 : ℚ) ≤ (Ukq.submatrix f id).det ^ 2 := by
    have hmap : (Ukq.submatrix f id).det = ((Uk.submatrix f id).det : ℚ) := by
      rw [Int.cast_det]; rfl
    rw [hmap]
    have hge1 : (1 : ℤ) ≤ (Uk.submatrix f id).det ^ 2 := by
      have habs : (1 : ℤ) ≤ |(Uk.submatrix f id).det| := Int.one_le_abs hUk_det_ne
      nlinarith [sq_abs (Uk.submatrix f id).det]
    exact_mod_cast hge1
  -- Step 3: Upper-triangularity of `R = gsTriU B₁` + maximality of `S*` ⇒ `det(W_{S*,:}) = det(Ukq_{S*,:})`.
  have hW_eq_Uk : (W.submatrix f id).det = (Ukq.submatrix f id).det := by
    show ((R * Ukq).submatrix f id).det = (Ukq.submatrix f id).det
    rw [det_mul_submatrix R Ukq f]
    rw [Finset.sum_eq_single (⇑f)]
    · have hdiag : ∏ r : Fin k, R (f r) (f r) = 1 :=
        Finset.prod_eq_one fun r _ => by simp [R, gsTriU]
      rw [hdiag, one_mul]
    · intro φ _ hne
      by_cases hinj : Function.Injective φ
      · by_cases hlt : ∃ r : Fin k, φ r < f r
        · obtain ⟨r, hr⟩ := hlt
          have h0 : R (f r) (φ r) = 0 := gsTriU_isUpperTriangular B₁ hr
          rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, zero_mul]
        · push_neg at hlt
          have hex_gt : ∃ r : Fin k, f r < φ r := by
            by_contra h
            push_neg at h
            exact hne (funext fun r => le_antisymm (h r) (hlt r))
          obtain ⟨r₀, hr₀⟩ := hex_gt
          let T : Finset (Fin n) := Finset.univ.image φ
          have hTcard : T.card = k := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          have hTmem : T ∈ Finset.univ.powersetCard k :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
          let Tsub : {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} := ⟨T, hTmem⟩
          have hwt_lt : wt Sstar < wt Tsub := by
            have hS_sum : wt Sstar = ∑ r : Fin k, (f r).val := by
              unfold wt
              have himg : Sstar.val = Finset.univ.image f := by
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · intro hx
                  have hx' : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
                  exact hx'
                · rintro ⟨r, rfl⟩
                  exact Finset.orderEmbOfFin_mem _ _ _
              conv_lhs => rw [himg]
              rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
            have hT_sum : wt Tsub = ∑ r : Fin k, (φ r).val := by
              unfold wt
              exact Finset.sum_image (fun a _ b _ h => hinj h)
            rw [hS_sum, hT_sum]
            exact Finset.sum_lt_sum (fun r _ => hlt r) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
          have hT_not_good : Tsub ∉ good := fun hg =>
            not_lt_of_ge (hSstar_max Tsub hg) hwt_lt
          have hT_det0 : (Uk.submatrix (T.orderEmbOfFin hTcard) id).det = 0 := by
            simpa [good, Tsub, P] using hT_not_good
          obtain ⟨τ, hτ⟩ := injective_factor_perm hinj
          have hφ_det0 : (Ukq.submatrix φ id).det = 0 := by
            have hsub : Ukq.submatrix φ id = (Ukq.submatrix (T.orderEmbOfFin hTcard) id).submatrix τ id := by
              ext r c
              change Ukq (φ r) c = Ukq (T.orderEmbOfFin hTcard (τ r)) c
              rw [congrFun hτ r]
            rw [hsub, Matrix.det_permute]
            have hmap : (Ukq.submatrix (T.orderEmbOfFin hTcard) id).det =
                ((Uk.submatrix (T.orderEmbOfFin hTcard) id).det : ℚ) := by
              rw [Int.cast_det]; rfl
            rw [hmap, hT_det0, Int.cast_zero, mul_zero]
          rw [hφ_det0, mul_zero]
      · have hex : ∃ a b : Fin k, a ≠ b ∧ φ a = φ b := by
          by_contra h; push_neg at h
          exact hinj fun a b hab => by_contra fun hne => h a b hne hab
        obtain ⟨a, b, hab, hφeq⟩ := hex
        have hdet0 : (Ukq.submatrix φ id).det = 0 :=
          Matrix.det_zero_of_row_eq hab (funext fun c => by simp [Matrix.submatrix_apply, hφeq])
        rw [hdet0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 4: Express `prefixGramDet B₂ k` as `det(Wᵀ * diag(gsNormSq B₁) * W)` and apply Cauchy–Binet.
  have hB₂_gram : (prefixGramDet B₂ k hk : ℚ) =
      (Wᵀ * Matrix.diagonal (gsNormSq B₁) * W).det := by
    let B₂k : Matrix (Fin n) (Fin k) ℤ := prefixColsRect B₂ k hk
    let B₂kq : Matrix (Fin n) (Fin k) ℚ := B₂k.map fun x : ℤ => (x : ℚ)
    have hmul_k : B₂k = B₁ * Uk := by
      ext r c
      simp only [B₂k, Uk, prefixColsRect, Matrix.of_apply, hB₂, Matrix.mul_apply]
    have hB₂kq_eq : B₂kq = gsMatQ B₁ * W := by
      have hcast : B₂kq = (B₁.map fun x : ℤ => (x : ℚ)) * Ukq := by
        dsimp only [B₂kq, Ukq]
        rw [hmul_k]
        ext r c
        simp [Matrix.mul_apply]
      rw [hcast, map_eq_gsMatQ_mul_gsTriU B₁, Matrix.mul_assoc]
    have hcast_det : (prefixGramDet B₂ k hk : ℚ) = (B₂kqᵀ * B₂kq).det := by
      unfold prefixGramDet
      rw [Int.cast_det]
      congr 1
      ext i j
      simp [B₂kq, B₂k, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hcast_det, hB₂kq_eq, Matrix.transpose_mul]
    congr 1
    calc Wᵀ * (gsMatQ B₁)ᵀ * (gsMatQ B₁ * W)
        = Wᵀ * ((gsMatQ B₁)ᵀ * gsMatQ B₁) * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * Matrix.diagonal (gsNormSq B₁) * W := by rw [gsMatQ_gram_eq_diagonal]
  have hcb_ge : (∏ r : Fin k, gsNormSq B₁ (f r)) * (W.submatrix f id).det ^ 2 ≤
      (prefixGramDet B₂ k hk : ℚ) := by
    rw [hB₂_gram, cauchy_binet_diag W (gsNormSq B₁)]
    exact Finset.single_le_sum
      (f := fun S : {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard k} =>
        (∏ r : Fin k, gsNormSq B₁ (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2 r)) *
          (W.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det ^ 2)
      (fun S _ => mul_nonneg (Finset.prod_nonneg fun r _ => gsNormSq_nonneg B₁ _) (sq_nonneg _))
      (Finset.mem_attach _ Sstar)
  have hprod_le_B₂ : ∏ r : Fin k, gsNormSq B₁ (f r) ≤ (prefixGramDet B₂ k hk : ℚ) := by
    have hWsq : (1 : ℚ) ≤ (W.submatrix f id).det ^ 2 := by rw [hW_eq_Uk]; exact hUkq_det_sq_ge
    calc ∏ r : Fin k, gsNormSq B₁ (f r)
        = (∏ r : Fin k, gsNormSq B₁ (f r)) * 1 := (mul_one _).symm
      _ ≤ (∏ r : Fin k, gsNormSq B₁ (f r)) * (W.submatrix f id).det ^ 2 :=
          mul_le_mul_of_nonneg_left hWsq (Finset.prod_nonneg fun r _ => gsNormSq_nonneg B₁ _)
      _ ≤ (prefixGramDet B₂ k hk : ℚ) := hcb_ge
  -- Step 5: Apply `gsNormSq_ratio` coordinatewise on `r ≤ (f r).val ≤ n - k + r`.
  set ρ : ℚ := 1 / (δ₁ - 1 / 4)
  have hdiff_pos : (0 : ℚ) < δ₁ - 1 / 4 := by linarith
  have hρ_ge1 : (1 : ℚ) ≤ ρ := by
    show (1 : ℚ) ≤ 1 / (δ₁ - 1 / 4)
    rw [le_div_iff₀ hdiff_pos]
    linarith
  have hρ_nn : (0 : ℚ) ≤ ρ := by linarith
  have hterm_le : ∀ r : Fin k,
      gsNormSq B₁ (Fin.castLE hk r) ≤ ρ ^ (n - k) * gsNormSq B₁ (f r) := by
    intro r
    have hbd := orderEmb_bounds f r
    have hle : Fin.castLE hk r ≤ f r := hbd.1
    have h1 := gsNormSq_ratio B₁ hδ hL hle
    have hsub : (f r).val - (Fin.castLE hk r).val ≤ n - k := by
      change (f r).val - r.val ≤ n - k
      omega
    have hpow_le : ρ ^ ((f r).val - (Fin.castLE hk r).val) ≤ ρ ^ (n - k) :=
      pow_le_pow_right₀ hρ_ge1 hsub
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (gsNormSq_nonneg B₁ (f r)))
  calc (prefixGramDet B₁ k hk : ℚ)
      = ∏ r : Fin k, gsNormSq B₁ (Fin.castLE hk r) := prefixGramDet_eq_prod_gsNormSq B₁ k hk
    _ ≤ ∏ r : Fin k, (ρ ^ (n - k) * gsNormSq B₁ (f r)) :=
        prod_le_prod_nonneg (fun r _ => gsNormSq_nonneg B₁ _) (fun r _ => hterm_le r)
    _ = (∏ _r : Fin k, ρ ^ (n - k)) * (∏ r : Fin k, gsNormSq B₁ (f r)) :=
        Finset.prod_mul_distrib
    _ = ρ ^ (k * (n - k)) * (∏ r : Fin k, gsNormSq B₁ (f r)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (n - k) k]
    _ ≤ ρ ^ (k * (n - k)) * (prefixGramDet B₂ k hk : ℚ) :=
        mul_le_mul_of_nonneg_left hprod_le_B₂ (pow_nonneg hρ_nn _)

/-- Closed form for the potential exponent sum:
`6 * ∑ k ∈ Finset.range n, k * (n - k) = n * (n * n - 1)`. -/
theorem sum_k_mul_n_sub_k (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, k * (n - k) = n * (n * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ k ∈ Finset.range (n + 1), k * (n + 1 - k) =
        ∑ k ∈ Finset.range n, k * (n - k) + ∑ k ∈ Finset.range (n + 1), k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hterm : ∀ k ∈ Finset.range n, k * (n + 1 - k) = k * (n - k) + k := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have : n + 1 - k = (n - k) + 1 := by omega
        rw [this, mul_add, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hlast : n * (n + 1 - n) = n := by
        rw [Nat.add_sub_cancel_left, mul_one]
      rw [hlast, add_assoc]
    have htri : (∑ k ∈ Finset.range (n + 1), k) * 2 = (n + 1) * n := by
      simpa using Finset.sum_range_id_mul_two (n + 1)
    have htri' : 6 * ∑ k ∈ Finset.range (n + 1), k = 3 * (n * (n + 1)) := by
      nlinarith
    rw [hsplit, mul_add, ih, htri']
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
        zify [show 1 ≤ (m + 1) * (m + 1) by nlinarith]
        ring
      have h2 : (m + 1 + 1) * (m + 1 + 1) - 1 = (m + 1) * (m + 3) := by
        zify [show 1 ≤ (m + 1 + 1) * (m + 1 + 1) by nlinarith]
        ring
      rw [h1, h2]
      ring

theorem sum_Ico_k_mul_n_sub_k (n : ℕ) :
    6 * ∑ k ∈ Finset.Ico 1 n, k * (n - k) = n * (n * n - 1) := by
  have heq : ∑ k ∈ Finset.Ico 1 n, k * (n - k) = ∑ k ∈ Finset.range n, k * (n - k) := by
    cases n with
    | zero => simp
    | succ m =>
      have hr : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hr, Finset.sum_insert (by simp)]
      simp
  rw [heq, sum_k_mul_n_sub_k]

/-- **Full LLL potential ratio bound (exact rational form, raised to the 6th power):**
`(lllPotential B₁) ^ 6 ≤ (1 / (δ₁ - 1 / 4)) ^ (n * (n * n - 1)) * (lllPotential B₂) ^ 6`. -/
theorem lllPotential_ratio_le {n : ℕ} {δ₁ : ℚ}
    (B₁ B₂ U : Matrix (Fin n) (Fin n) ℤ)
    (hδ : (1 : ℚ) / 4 < δ₁) (hδ1 : δ₁ ≤ 1)
    (hL : IsLLLReduced δ₁ B₁)
    (hUdet : |U.det| = 1) (hB₂ : B₂ = B₁ * U) :
    (lllPotential B₁) ^ 6 ≤
      (1 / (δ₁ - 1 / 4)) ^ (n * (n * n - 1)) * (lllPotential B₂) ^ 6 := by
  set ρ : ℚ := 1 / (δ₁ - 1 / 4)
  have hρ_nn : (0 : ℚ) ≤ ρ := div_nonneg (by norm_num) (by linarith)
  have hprod : lllPotential B₁ ≤
      ρ ^ (∑ k ∈ Finset.Ico 1 n, k * (n - k)) * lllPotential B₂ := by
    unfold lllPotential
    have hstep : ∏ k ∈ Finset.Ico 1 n, (if hk : k ≤ n then (prefixGramDet B₁ k hk : ℚ) else 1) ≤
        ∏ k ∈ Finset.Ico 1 n,
          (ρ ^ (k * (n - k)) * (if hk : k ≤ n then (prefixGramDet B₂ k hk : ℚ) else 1)) := by
      refine prod_le_prod_nonneg (fun k hk => ?_) (fun k hk => ?_)
      · have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
        rw [dif_pos hkn]
        exact_mod_cast (prefixGramDet_pos B₁ hL.fullRank k hkn).le
      · have ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
        rw [dif_pos hkn.le, dif_pos hkn.le]
        exact prefix_det_ratio_le B₁ B₂ U hδ hδ1 hL hUdet hB₂ hk1 hkn
    calc ∏ k ∈ Finset.Ico 1 n, (if hk : k ≤ n then (prefixGramDet B₁ k hk : ℚ) else 1)
        ≤ ∏ k ∈ Finset.Ico 1 n,
            (ρ ^ (k * (n - k)) * (if hk : k ≤ n then (prefixGramDet B₂ k hk : ℚ) else 1)) := hstep
      _ = (∏ k ∈ Finset.Ico 1 n, ρ ^ (k * (n - k))) *
            (∏ k ∈ Finset.Ico 1 n, (if hk : k ≤ n then (prefixGramDet B₂ k hk : ℚ) else 1)) :=
          Finset.prod_mul_distrib
      _ = ρ ^ (∑ k ∈ Finset.Ico 1 n, k * (n - k)) *
            (∏ k ∈ Finset.Ico 1 n, (if hk : k ≤ n then (prefixGramDet B₂ k hk : ℚ) else 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hnn₁ : 0 ≤ lllPotential B₁ := (lllPotential_pos B₁ hL.fullRank).le
  have hpow6 := pow_le_pow_left₀ hnn₁ hprod 6
  rw [mul_pow, ← pow_mul, mul_comm _ 6, sum_Ico_k_mul_n_sub_k n] at hpow6
  exact hpow6

/-- **Full LLL potential ratio bound (real form):**
`lllPotentialR B₁ ≤ ρ₁ ^ (n * (n^2 - 1) / 6) * lllPotentialR B₂`. -/
theorem lllPotentialR_ratio_le {n : ℕ} {δ₁ : ℚ}
    (B₁ B₂ U : Matrix (Fin n) (Fin n) ℤ)
    (hδ : (1 : ℚ) / 4 < δ₁) (hδ1 : δ₁ ≤ 1)
    (hL : IsLLLReduced δ₁ B₁)
    (hUdet : |U.det| = 1) (hB₂ : B₂ = B₁ * U) :
    lllPotentialR B₁ ≤
      ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) *
        lllPotentialR B₂ := by
  have hq := lllPotential_ratio_le B₁ B₂ U hδ hδ1 hL hUdet hB₂
  have hR : (lllPotentialR B₁) ^ 6 ≤
      ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (n * (n * n - 1)) * (lllPotentialR B₂) ^ 6 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [lllPotentialR, Rat.cast_pow, Rat.cast_mul] using hcast
  have hU_fr : FullRank U := by
    rw [fullRank_iff_det_ne_zero]
    intro h0; rw [h0, abs_zero] at hUdet; norm_num at hUdet
  have hB₂_fr : FullRank B₂ := by
    rw [hB₂, fullRank_iff_det_ne_zero, Matrix.det_mul]
    exact mul_ne_zero ((fullRank_iff_det_ne_zero B₁).mp hL.fullRank)
      ((fullRank_iff_det_ne_zero U).mp hU_fr)
  have hnn₁ : 0 ≤ lllPotentialR B₁ := (lllPotentialR_pos B₁ hL.fullRank).le
  have hnn₂ : 0 ≤ lllPotentialR B₂ := (lllPotentialR_pos B₂ hB₂_fr).le
  have hρ_nn : (0 : ℝ) ≤ ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) := by
    exact_mod_cast (div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (by linarith))
  have hrhs_nn : 0 ≤ ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) *
      lllPotentialR B₂ := mul_nonneg (Real.rpow_nonneg hρ_nn _) hnn₂
  have hpow6_rhs :
      (((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) *
        lllPotentialR B₂) ^ 6 =
      ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (n * (n * n - 1)) * (lllPotentialR B₂) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hρ_nn]
    have hexp : (((n * (n * n - 1) : ℕ) : ℝ) / 6) * ((6 : ℕ) : ℝ) = ((n * (n * n - 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hle6 : (lllPotentialR B₁) ^ 6 ≤
      (((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) *
        lllPotentialR B₂) ^ 6 := by
    rw [hpow6_rhs]; exact hR
  exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hrhs_nn hle6

/-- **Stage-2 swap bound corollary:** if stage 2 starts from a `δ₁`-LLL reduced basis `B₁`,
reaches a unimodularly equivalent `B₂ = B₁ * U`, and decreases `lllPotential` by a factor of at
most `δ₂_num / δ₂_den` per swap, then `(δ₂_den / δ₂_num) ^ swaps ≤ ρ₁ ^ (n * (n^2 - 1) / 6)`. -/
theorem progressive_stage2_swaps_le {n swaps δ₂_num δ₂_den : ℕ} {δ₁ : ℚ}
    (B₁ B₂ U : Matrix (Fin n) (Fin n) ℤ)
    (hδ : (1 : ℚ) / 4 < δ₁) (hδ1 : δ₁ ≤ 1)
    (hL : IsLLLReduced δ₁ B₁)
    (hUdet : |U.det| = 1) (hB₂ : B₂ = B₁ * U)
    (hnum : 0 < δ₂_num) (hden : 0 < δ₂_den)
    (hdrop : ((δ₂_den : ℚ) ^ swaps) * lllPotential B₂ ≤
      ((δ₂_num : ℚ) ^ swaps) * lllPotential B₁) :
    (((δ₂_den : ℝ) / (δ₂_num : ℝ)) ^ swaps) ≤
      ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) := by
  have hU_fr : FullRank U := by
    rw [fullRank_iff_det_ne_zero]
    intro h0; rw [h0, abs_zero] at hUdet; norm_num at hUdet
  have hB₂_fr : FullRank B₂ := by
    rw [hB₂, fullRank_iff_det_ne_zero, Matrix.det_mul]
    exact mul_ne_zero ((fullRank_iff_det_ne_zero B₁).mp hL.fullRank)
      ((fullRank_iff_det_ne_zero U).mp hU_fr)
  have hpot_pos : 0 < lllPotentialR B₂ := lllPotentialR_pos B₂ hB₂_fr
  have hdropR : ((δ₂_den : ℝ) ^ swaps) * lllPotentialR B₂ ≤
      ((δ₂_num : ℝ) ^ swaps) * lllPotentialR B₁ := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hdrop
    simpa only [lllPotentialR, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hcast
  have hrat := lllPotentialR_ratio_le B₁ B₂ U hδ hδ1 hL hUdet hB₂
  have hnum_pos : (0 : ℝ) < (δ₂_num : ℝ) ^ swaps := pow_pos (by exact_mod_cast hnum) _
  have hcomb : ((δ₂_den : ℝ) ^ swaps) * lllPotentialR B₂ ≤
      ((δ₂_num : ℝ) ^ swaps) *
        (((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) * lllPotentialR B₂) :=
    hdropR.trans (mul_le_mul_of_nonneg_left hrat hnum_pos.le)
  have hcancel : (δ₂_den : ℝ) ^ swaps ≤
      (δ₂_num : ℝ) ^ swaps *
        ((1 / (δ₁ - 1 / 4) : ℚ) : ℝ) ^ (((n * (n * n - 1) : ℕ) : ℝ) / 6) :=
    le_of_mul_le_mul_right (by linarith) hpot_pos
  rw [div_pow, div_le_iff₀ hnum_pos]
  linarith

/-! ## Section 2: Fixed Progressive LLL Stage & RV64 Composition -/

/-- Contract for one progressive LLL stage: a full-rank, size-bounded input meeting `Input`
is transformed to an equivalent, full-rank output reduced at a stronger `δ`. -/
structure Stage (B : Type) (FullRankP : B → Prop)
    (Reduced : ℚ → B → Prop) (SameLattice : B → B → Prop)
    (Fits : ℕ → B → Prop) where
  Input : B → Prop
  deltaIn : ℚ
  deltaOut : ℚ
  bitsIn : ℕ
  bitsOut : ℕ
  W : ℕ
  S : ℕ
  strengthens : deltaIn < deltaOut
  run : ∀ b, FullRankP b → Fits bitsIn b → Input b →
    ∃ b', FullRankP b' ∧ SameLattice b b' ∧ Reduced deltaOut b' ∧ Fits bitsOut b'

/-- Adjacent stages agree on their intermediate `δ` and bit bound, and the first stage's
reduction guarantee establishes the next stage's input condition. -/
def Compatible {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    (A C : Stage B FullRankP Reduced SameLattice Fits) : Prop :=
  A.deltaOut = C.deltaIn ∧ A.bitsOut = C.bitsIn ∧
    ∀ b, Reduced A.deltaOut b → C.Input b

/-- Compose two adjacent progressive stages. -/
def compose {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    (A C : Stage B FullRankP Reduced SameLattice Fits)
    (hc : Compatible A C)
    (htrans : ∀ {b₀ b₁ b₂}, SameLattice b₀ b₁ → SameLattice b₁ b₂ →
      SameLattice b₀ b₂) : Stage B FullRankP Reduced SameLattice Fits where
  Input := A.Input
  deltaIn := A.deltaIn
  deltaOut := C.deltaOut
  bitsIn := A.bitsIn
  bitsOut := C.bitsOut
  W := A.W + C.W
  S := max A.S C.S
  strengthens := A.strengthens.trans (hc.1 ▸ C.strengthens)
  run := by
    intro b hfr hfit hin
    obtain ⟨b₁, hfr₁, hlat₁, hred₁, hfit₁⟩ := A.run b hfr hfit hin
    have hfit₂ : Fits C.bitsIn b₁ := hc.2.1 ▸ hfit₁
    have hin₂ : C.Input b₁ := hc.2.2 b₁ hred₁
    obtain ⟨b₂, hfr₂, hlat₂, hred₂, hfit₂⟩ := C.run b₁ hfr₁ hfit₂ hin₂
    exact ⟨b₂, hfr₂, htrans hlat₁ hlat₂, hred₂, hfit₂⟩

@[simp] theorem compose_W {B : Type} {FullRankP : B → Prop}
    {Reduced : ℚ → B → Prop} {SameLattice : B → B → Prop}
    {Fits : ℕ → B → Prop} (A C : Stage B FullRankP Reduced SameLattice Fits)
    (hc : Compatible A C) (htrans : ∀ {b₀ b₁ b₂},
      SameLattice b₀ b₁ → SameLattice b₁ b₂ → SameLattice b₀ b₂) :
    (compose A C hc htrans).W = A.W + C.W := rfl

@[simp] theorem compose_S {B : Type} {FullRankP : B → Prop}
    {Reduced : ℚ → B → Prop} {SameLattice : B → B → Prop}
    {Fits : ℕ → B → Prop} (A C : Stage B FullRankP Reduced SameLattice Fits)
    (hc : Compatible A C) (htrans : ∀ {b₀ b₁ b₂},
      SameLattice b₀ b₁ → SameLattice b₁ b₂ → SameLattice b₀ b₂) :
    (compose A C hc htrans).S = max A.S C.S := rfl

/-- A finite compatible schedule, formed by repeated stage composition. -/
inductive Chain {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop} :
    Stage B FullRankP Reduced SameLattice Fits → Type 1 where
  | one (A : Stage B FullRankP Reduced SameLattice Fits) : Chain A
  | snoc {A : Stage B FullRankP Reduced SameLattice Fits}
      (prior : Chain A) (next : Stage B FullRankP Reduced SameLattice Fits)
      (hc : Compatible A next)
      (htrans : ∀ {b₀ b₁ b₂}, SameLattice b₀ b₁ → SameLattice b₁ b₂ → SameLattice b₀ b₂) :
      Chain (compose A next hc htrans)

/-- A chain has the input/output guarantee of its composed stage. Its `W` and
`S` fields are respectively the accumulated sum and maximum. -/
theorem chain_run {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    {A : Stage B FullRankP Reduced SameLattice Fits} (_chain : Chain A)
    (b : B) (hfr : FullRankP b) (hfit : Fits A.bitsIn b) (hin : A.Input b) :
    ∃ b', FullRankP b' ∧ SameLattice b b' ∧ Reduced A.deltaOut b' ∧ Fits A.bitsOut b' :=
  A.run b hfr hfit hin

/-- A progressive stage backed by an actual verified RV64 subroutine, with an explicit
memory-layout precondition `Layout : B → Riscv.State → Prop` (fixes the syntax error from
`ProgressiveLLL.lean:103`). -/
structure MachineStage {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    (B : Type) (FullRankP : B → Prop) (Reduced : ℚ → B → Prop)
    (SameLattice : B → B → Prop) (Fits : ℕ → B → Prop) where
  Layout : B → Riscv.State → Prop
  deltaIn : ℚ
  deltaOut : ℚ
  bitsIn : ℕ
  bitsOut : ℕ
  impl : HermiteSVP.Compose.Rv64Subroutine image regions B B
  strengthens : deltaIn < deltaOut
  input_ok : ∀ b s, Layout b s → FullRankP b → Fits bitsIn b → Reduced deltaIn b → impl.pre b s
  output_ok : ∀ b b', impl.spec b b' →
    FullRankP b' ∧ SameLattice b b' ∧ Reduced deltaOut b' ∧ Fits bitsOut b'

/-- Specialize verified RV64 sequential composition to two progressive stages. -/
def composeMachine {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    (A C : MachineStage (image := image) (regions := regions)
      B FullRankP Reduced SameLattice Fits)
    (G : HermiteSVP.Compose.Rv64Glue A.impl C.impl)
    (hbase : C.impl.scratchBase = A.impl.scratchBase)
    (hGS : G.S ≤ max A.impl.S C.impl.S)
    (mid : Set ℕ) (hmidA : A.impl.out ⊆ mid) (hmidG : G.out ⊆ mid)
    (hc : A.deltaOut = C.deltaIn ∧ A.bitsOut = C.bitsIn ∧
      ∀ b, Reduced A.deltaOut b → Reduced C.deltaIn b)
    (htrans : ∀ {b₀ b₁ b₂}, SameLattice b₀ b₁ → SameLattice b₁ b₂ →
      SameLattice b₀ b₂) :
    MachineStage (image := image) (regions := regions) B FullRankP Reduced SameLattice Fits where
  Layout := A.Layout
  deltaIn := A.deltaIn
  deltaOut := C.deltaOut
  bitsIn := A.bitsIn
  bitsOut := C.bitsOut
  impl := HermiteSVP.Compose.compose_rv64_subroutines A.impl C.impl G hbase hGS mid hmidA hmidG
  strengthens := A.strengthens.trans (hc.1 ▸ C.strengthens)
  input_ok := A.input_ok
  output_ok := by
    intro b b' hspec
    change ∃ b₁, A.impl.spec b b₁ ∧ C.impl.spec b₁ b' at hspec
    obtain ⟨b₁, hA, hC⟩ := hspec
    obtain ⟨_, hlat₁, hred₁, _⟩ := A.output_ok b b₁ hA
    have _hin₂ : Reduced C.deltaIn b₁ := hc.2.2 b₁ hred₁
    obtain ⟨hfr₂, hlat₂, hred₂, hfit₂⟩ := C.output_ok b₁ b' hC
    exact ⟨hfr₂, htrans hlat₁ hlat₂, hred₂, hfit₂⟩

@[simp] theorem composeMachine_W {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    (A C : MachineStage (image := image) (regions := regions)
      B FullRankP Reduced SameLattice Fits)
    (G : HermiteSVP.Compose.Rv64Glue A.impl C.impl)
    (hbase : C.impl.scratchBase = A.impl.scratchBase)
    (hGS : G.S ≤ max A.impl.S C.impl.S) (mid : Set ℕ)
    (hmidA : A.impl.out ⊆ mid) (hmidG : G.out ⊆ mid)
    (hc : A.deltaOut = C.deltaIn ∧ A.bitsOut = C.bitsIn ∧
      ∀ b, Reduced A.deltaOut b → Reduced C.deltaIn b)
    (htrans : ∀ {b₀ b₁ b₂}, SameLattice b₀ b₁ → SameLattice b₁ b₂ → SameLattice b₀ b₂) :
    (composeMachine A C G hbase hGS mid hmidA hmidG hc htrans).impl.W =
      A.impl.W + G.W + C.impl.W := rfl

@[simp] theorem composeMachine_S {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    {B : Type} {FullRankP : B → Prop} {Reduced : ℚ → B → Prop}
    {SameLattice : B → B → Prop} {Fits : ℕ → B → Prop}
    (A C : MachineStage (image := image) (regions := regions)
      B FullRankP Reduced SameLattice Fits)
    (G : HermiteSVP.Compose.Rv64Glue A.impl C.impl)
    (hbase : C.impl.scratchBase = A.impl.scratchBase)
    (hGS : G.S ≤ max A.impl.S C.impl.S) (mid : Set ℕ)
    (hmidA : A.impl.out ⊆ mid) (hmidG : G.out ⊆ mid)
    (hc : A.deltaOut = C.deltaIn ∧ A.bitsOut = C.bitsIn ∧
      ∀ b, Reduced A.deltaOut b → Reduced C.deltaIn b)
    (htrans : ∀ {b₀ b₁ b₂}, SameLattice b₀ b₁ → SameLattice b₁ b₂ → SameLattice b₀ b₂) :
    (composeMachine A C G hbase hGS mid hmidA hmidG hc htrans).impl.S =
      max A.impl.S C.impl.S := rfl

/-- Unimodular equivalence on square integer bases (column convention). -/
def UnimodularEquiv (n : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, |U.det| = 1 ∧ B₂ = B₁ * U

theorem UnimodularEquiv.trans {n : ℕ} {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₀₁ : UnimodularEquiv n B₀ B₁) (h₁₂ : UnimodularEquiv n B₁ B₂) :
    UnimodularEquiv n B₀ B₂ := by
  obtain ⟨U₁, hU₁, rfl⟩ := h₀₁
  obtain ⟨U₂, hU₂, rfl⟩ := h₁₂
  exact ⟨U₁ * U₂, by rw [Matrix.det_mul, abs_mul, hU₁, hU₂, one_mul], Matrix.mul_assoc B₀ U₁ U₂⟩

/-- Instantiation of `Stage` using the shared column-basis `IsLLLReduced` predicate. -/
abbrev LLLStage (n : ℕ) :=
  Stage (Matrix (Fin n) (Fin n) ℤ) FullRank (fun δ B => IsLLLReduced δ B)
    (UnimodularEquiv n) EntriesFitRect

/-- Instantiation of `MachineStage` using the shared column-basis `IsLLLReduced` predicate. -/
abbrev LLLMachineStage (image : Riscv.Image) (regions : Riscv.MemoryRegions) (n : ℕ) :=
  MachineStage (image := image) (regions := regions)
    (Matrix (Fin n) (Fin n) ℤ) FullRank (fun δ B => IsLLLReduced δ B)
    (UnimodularEquiv n) EntriesFitRect

/-- Two `LLLStage`s compose directly using `UnimodularEquiv.trans`, preserving the
exact `W` sum and `S` max. -/
def composeLLL {n : ℕ} (A C : LLLStage n) (hc : Compatible A C) : LLLStage n :=
  compose A C hc (fun h₁ h₂ => UnimodularEquiv.trans h₁ h₂)

/-- Two `LLLMachineStage`s compose directly using `UnimodularEquiv.trans` and shared scratch. -/
def composeLLLMachine {image : Riscv.Image} {regions : Riscv.MemoryRegions} {n : ℕ}
    (A C : LLLMachineStage image regions n)
    (G : HermiteSVP.Compose.Rv64Glue A.impl C.impl)
    (hbase : C.impl.scratchBase = A.impl.scratchBase)
    (hGS : G.S ≤ max A.impl.S C.impl.S)
    (mid : Set ℕ) (hmidA : A.impl.out ⊆ mid) (hmidG : G.out ⊆ mid)
    (hc : A.deltaOut = C.deltaIn ∧ A.bitsOut = C.bitsIn ∧
      ∀ b : Matrix (Fin n) (Fin n) ℤ, IsLLLReduced A.deltaOut b → IsLLLReduced C.deltaIn b) :
    LLLMachineStage image regions n :=
  composeMachine A C G hbase hGS mid hmidA hmidG hc (fun h₁ h₂ => UnimodularEquiv.trans h₁ h₂)

/-- For a nonsingular row basis, the integer potential on its row Gram matrix is the
rational prefix-Gram potential of the transposed column basis.  This makes the matrix
orientation in the row/column LLL bridge explicit. -/
theorem lllPhi_eq_lllPotential_transpose {k : ℕ} (A : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of A).det ≠ 0) :
    (HermiteSVP.Gen.lllPhi (HermiteSVP.Gen.gramMat A) : ℚ) =
      lllPotential (Matrix.of A).transpose := by
  classical
  unfold HermiteSVP.Gen.lllPhi lllPotential
  push_cast
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmle : m ≤ k := (Finset.mem_Ico.mp hm).2.le
  rw [dif_pos hmle]
  have hprefix : (prefixGramDet (Matrix.of A).transpose m hmle : ℚ) =
      ∏ j : Fin m, HermiteSVP.Gen.gsSqQ A j.val (by omega) := by
    rw [prefixGramDet_eq_prod_gsNormSq]
    exact Finset.prod_congr rfl fun j _ => by
      simpa using HermiteSVP.Compose.gsNormSq_transpose_eq A hdet (Fin.castLE hmle j)
  have hbD : (HermiteSVP.Gen.bD (HermiteSVP.Gen.gramMat A) m : ℚ) =
      ∏ j : Fin m, HermiteSVP.Gen.gsSqQ A j.val (by omega) :=
    HermiteSVP.Gen.bD_eq_prod_gsSqQ A hdet hmle
  exact hbD.trans hprefix.symm


/-- Uniform row-potential bridge for dimensions `k ≤ 16`: if `A` and `B` generate the same
row lattice and `Aᵀ` is `(85/100)`-LLL reduced, then the row potential of `A` is at most
`(5/3)^680` times that of `B`. The uniform exponent 680 bounds the ratio theorem's actual
exponent `k*(k^2-1)/6` for every `k ≤ 16`. The transpose is essential: `SameRowLat` is a
row-basis statement while `IsLLLReduced` and the ratio theorem use column bases. -/
theorem dim16_lllPhi_sameRowLat_ratio_le {k : ℕ} (hk16 : k ≤ 16)
    (A B : Fin k → Fin k → ℤ)
    (hdetA : (Matrix.of A).det ≠ 0)
    (hdetB : (Matrix.of B).det ≠ 0)
    (hlat : HermiteSVP.Gen.SameRowLat A B)
    (hL : IsLLLReduced ((85 : ℚ) / 100) (Matrix.of A).transpose) :
    (HermiteSVP.Gen.lllPhi (HermiteSVP.Gen.gramMat A) : ℚ) ≤
      (5 / 3 : ℚ) ^ 680 *
        (HermiteSVP.Gen.lllPhi (HermiteSVP.Gen.gramMat B) : ℚ) := by
  classical
  let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    Classical.choose (hlat.1 i) j
  have hC : ∀ i r : Fin k, B i r = ∑ j : Fin k, C i j * A j r := by
    intro i r
    simpa [C] using (Classical.choose_spec (hlat.1 i) r)
  have hBA : Matrix.of B = C * Matrix.of A := by
    ext i r
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact hC i r
  let U : Matrix (Fin k) (Fin k) ℤ := C.transpose
  have hBtranspose : (Matrix.of B).transpose = (Matrix.of A).transpose * U := by
    rw [hBA, Matrix.transpose_mul]
  have hdetBA : (Matrix.of B).det = C.det * (Matrix.of A).det := by
    rw [hBA, Matrix.det_mul]
  have hdetAT : ((Matrix.of A).transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdetA
  have hlat' : HermiteSVP.Gen.SameRowLat
      (fun i j => ((Matrix.of A).transpose) j i) B := hlat
  obtain ⟨_hdetB', habs⟩ := HermiteSVP.Compose.det_of_sameRowLat hdetAT hlat'
  have habsA : |(Matrix.of B).det| = |(Matrix.of A).det| := by
    simpa only [Matrix.det_transpose] using habs
  have hmulAbs : |C.det| * |(Matrix.of A).det| = |(Matrix.of A).det| := by
    calc |C.det| * |(Matrix.of A).det|
        = |C.det * (Matrix.of A).det| := (abs_mul _ _).symm
      _ = |(Matrix.of B).det| := by rw [hdetBA]
      _ = |(Matrix.of A).det| := habsA
  have hAabs : |(Matrix.of A).det| ≠ 0 := by
    intro hz
    apply hdetA
    exact abs_eq_zero.mp hz
  have hCdet : |C.det| = 1 := by
    apply (mul_right_cancel₀ hAabs)
    simpa only [one_mul] using hmulAbs
  have hUdet : |U.det| = 1 := by
    dsimp [U]
    rw [Matrix.det_transpose]
    exact hCdet
  have hδ : (1 : ℚ) / 4 < (85 : ℚ) / 100 := by norm_num
  have hδ1 : (85 : ℚ) / 100 ≤ 1 := by norm_num
  have hratioR := lllPotentialR_ratio_le
    (Matrix.of A).transpose (Matrix.of B).transpose U hδ hδ1 hL hUdet hBtranspose
  have hfac : (1 / ((85 : ℚ) / 100 - 1 / 4) : ℚ) = 5 / 3 := by norm_num
  have hkSqSub : k * k - 1 ≤ 16 * 16 - 1 := by
    exact Nat.sub_le_sub_right (Nat.mul_le_mul hk16 hk16) 1
  have hkexp : k * (k * k - 1) ≤ 16 * (16 * 16 - 1) :=
    Nat.mul_le_mul hk16 hkSqSub
  have hexp : (((k * (k * k - 1) : ℕ) : ℝ) / 6) ≤ 680 := by
    calc
      (((k * (k * k - 1) : ℕ) : ℝ) / 6) ≤
          ((16 * (16 * 16 - 1) : ℕ) : ℝ) / 6 := by
            exact div_le_div_of_nonneg_right (by exact_mod_cast hkexp) (by norm_num)
      _ = 680 := by norm_num
  have hpow : (5 / 3 : ℝ) ^ (((k * (k * k - 1) : ℕ) : ℝ) / 6) ≤
      (5 / 3 : ℝ) ^ (680 : ℕ) := by
    rw [← Real.rpow_natCast (5 / 3 : ℝ) 680]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 3) (by exact_mod_cast hexp)
  have hBfr : FullRank (Matrix.of B).transpose := by
    rw [fullRank_iff_det_ne_zero, Matrix.det_transpose]
    exact hdetB
  have hpotB_nonneg : 0 ≤ lllPotentialR (Matrix.of B).transpose :=
    (lllPotentialR_pos (Matrix.of B).transpose hBfr).le
  have hratioR' : (lllPotential (Matrix.of A).transpose : ℝ) ≤
      (5 / 3 : ℝ) ^ (680 : ℕ) * (lllPotential (Matrix.of B).transpose : ℝ) := by
    change lllPotentialR (Matrix.of A).transpose ≤
      (5 / 3 : ℝ) ^ (680 : ℕ) * lllPotentialR (Matrix.of B).transpose
    have hratioRfac : lllPotentialR (Matrix.of A).transpose ≤
        (5 / 3 : ℝ) ^ (((k * (k * k - 1) : ℕ) : ℝ) / 6) *
          lllPotentialR (Matrix.of B).transpose := by
      rw [hfac] at hratioR
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hratioR
    exact hratioRfac.trans (mul_le_mul_of_nonneg_right hpow hpotB_nonneg)
  have hratioRat : lllPotential (Matrix.of A).transpose ≤
      (5 / 3 : ℚ) ^ 680 * lllPotential (Matrix.of B).transpose := by
    have hcast : ((lllPotential (Matrix.of A).transpose : ℚ) : ℝ) ≤
        (((5 / 3 : ℚ) ^ 680 * lllPotential (Matrix.of B).transpose : ℚ) : ℝ) := by
      push_cast
      exact hratioR'
    exact_mod_cast hcast
  rw [lllPhi_eq_lllPotential_transpose A hdetA,
    lllPhi_eq_lllPotential_transpose B hdetB]
  exact hratioRat

/-- Uniform lower-bound form for all dimensions `k ≤ 16`, convenient as the `phiMin`
premise for a same-row-lattice Stage-2 loop. -/
theorem dim16_lllPhi_sameRowLat_lower {k : ℕ} (hk16 : k ≤ 16)
    (A B : Fin k → Fin k → ℤ)
    (hdetA : (Matrix.of A).det ≠ 0)
    (hdetB : (Matrix.of B).det ≠ 0)
    (hlat : HermiteSVP.Gen.SameRowLat A B)
    (hL : IsLLLReduced ((85 : ℚ) / 100) (Matrix.of A).transpose) :
    ((5 / 3 : ℚ) ^ 680)⁻¹ *
        (HermiteSVP.Gen.lllPhi (HermiteSVP.Gen.gramMat A) : ℚ) ≤
      (HermiteSVP.Gen.lllPhi (HermiteSVP.Gen.gramMat B) : ℚ) := by
  have hratio := dim16_lllPhi_sameRowLat_ratio_le hk16 A B hdetA hdetB hlat hL
  have hK : (0 : ℚ) < (5 / 3 : ℚ) ^ 680 := pow_pos (by norm_num) _
  rw [inv_mul_eq_div, div_le_iff₀ hK]
  simpa only [mul_comm] using hratio

end HermiteSVP.ProgressiveLLL
