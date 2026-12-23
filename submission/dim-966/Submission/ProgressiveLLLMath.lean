import Submission.LLLMathGen2

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-!
# Progressive LLL: General `α`-Ratio Potential Bound (Row-Basis Formulation)

Provides the reusable Cauchy–Binet potential-ratio theorem directly over
`HermiteSVP.Gen.gsSqQ`, `HermiteSVP.Gen.lllPhi`, and `HermiteSVP.Gen.SameRowLat`:

For any full-rank row-bases `B₁, B₂ : Fin k → Fin k → ℤ` of the same lattice
(`SameRowLat B₂ B₁`) and any rational `α ≥ 1` such that
`∀ a, a + 1 < k → gsSqQ B₁ a ≤ α * gsSqQ B₁ (a + 1)`:

  `((lllPhi (gramMat B₁) : ℚ)) ^ 6 ≤ α ^ (k * (k * k - 1)) * ((lllPhi (gramMat B₂) : ℚ)) ^ 6`.

Crucially, this requires only the adjacent Gram–Schmidt ratio `α` and never uses
exact `|μ_{i,j}| ≤ 1/2` size reduction, so it plugs directly into fixed-point
Cholesky LLL (`FPCholeskyInv.hlov`) with zero edits to `FPCholeskyMath.lean`.
-/

namespace HermiteSVP.Gen.ProgressiveLLL

open Matrix
open scoped BigOperators Matrix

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

/-- Every injective `φ : Fin k → Fin n` factors uniquely as `(S.orderEmbOfFin hS) ∘ τ`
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
      refine ⟨(⟨S, hmemP⟩, τ),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩), ?_⟩
      exact hτ.symm
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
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

/-! ## Row-basis Gram–Schmidt & Unimodular Bridge -/

/-- Orthogonal matrix whose columns are the Gram–Schmidt vectors `bStar B j`. -/
private noncomputable def gsMatQ {k : ℕ} (B : Fin k → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun r j => bStar B j.val j.isLt r

/-- Unit upper-triangular matrix with `(j, i)` entry `gsMuQ B i j` for `j < i`. -/
private noncomputable def gsTriU {k : ℕ} (B : Fin k → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun j i =>
    if j = i then 1
    else if j.val < i.val then gsMuQ B i.val j.val i.isLt j.isLt
    else 0

private theorem gsTriU_isUpperTriangular {k : ℕ} (B : Fin k → Fin k → ℤ) {a b : Fin k} (h : b < a) :
    gsTriU B a b = 0 := by
  simp only [gsTriU, Matrix.of_apply]
  have hlt : ¬ a.val < b.val := not_lt.mpr (le_of_lt h)
  rw [ite_eq_right (ne_of_gt h), ite_eq_right hlt]

private theorem gsMatQ_mul_gsTriU {k : ℕ} (B : Fin k → Fin k → ℤ) :
    (Matrix.of B)ᵀ.map (fun x : ℤ => (x : ℚ)) = gsMatQ B * gsTriU B := by
  ext r i
  simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
    gsMatQ, gsTriU]
  rw [row_eq_bStar_sum B i.isLt r]
  have hsplit : ∑ j : Fin k, bStar B j.val j.isLt r *
      (if j = i then 1 else if j.val < i.val then gsMuQ B i.val j.val i.isLt j.isLt else 0) =
      bStar B i.val i.isLt r +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
        gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r := by
    have hsplit_i : ∑ j : Fin k, bStar B j.val j.isLt r *
        (if j = i then 1 else if j.val < i.val then gsMuQ B i.val j.val i.isLt j.isLt else 0) =
        bStar B i.val i.isLt r +
        ∑ j ∈ Finset.univ.erase i, bStar B j.val j.isLt r *
          (if j = i then 1 else if j.val < i.val then gsMuQ B i.val j.val i.isLt j.isLt else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp
    rw [hsplit_i]
    congr 1
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ => j) ?_ ?_ ?_ ?_
    · intro j hj _
      have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (ne_of_lt hlt), Finset.mem_univ j⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro j hj hne
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [if_neg hj_ne] at hne
      by_cases hlt : j.val < i.val
      · rw [ite_eq_left hlt] at hne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, by rw [mul_comm]; exact hne, rfl⟩
      · simp [hlt] at hne
    · intro j hj _
      have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := Fin.ne_of_val_ne (ne_of_lt hlt)
      rw [if_neg hne, if_pos hlt]
      ring
  rw [hsplit]
  congr 1
  refine Finset.sum_nbij (fun l : Fin i.val => ⟨l.val, lt_trans l.isLt i.isLt⟩) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
  · intro a _ b _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem gsMatQ_gram_eq_diagonal {k : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) :
    (gsMatQ B)ᵀ * gsMatQ B = Matrix.diagonal (fun j : Fin k => gsSqQ B j.val j.isLt) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gsMatQ, Matrix.of_apply,
    Matrix.diagonal_apply]
  change gsDot (bStar B a.val a.isLt) (bStar B b.val b.isLt) =
    if a = b then gsSqQ B a.val a.isLt else 0
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]; rfl
  · rw [if_neg hab]
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [gsDot_comm]
      exact (bStar_props B hdet b.val b.isLt).1 a.val hlt
    · exact (bStar_props B hdet a.val a.isLt).1 b.val hgt

/-- Chaining adjacent Gram–Schmidt ratio bounds `gsSqQ B a ≤ α * gsSqQ B (a + 1)`. -/
private theorem gsSqQ_ratio_chain {k : ℕ} {α : ℚ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hα : 1 ≤ α)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B a (by omega) ≤ α * gsSqQ B (a + 1) (by omega))
    {a b : Fin k} (hab : a ≤ b) :
    gsSqQ B a.val a.isLt ≤ α ^ (b.val - a.val) * gsSqQ B b.val b.isLt := by
  have haux : ∀ d : ℕ, (hd : a.val + d < k) →
      gsSqQ B a.val a.isLt ≤ α ^ d * gsSqQ B (a.val + d) hd := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hratio (a.val + d) hd
      have hpow_nn : 0 ≤ α ^ d := pow_nonneg (by linarith) d
      calc gsSqQ B a.val a.isLt
          ≤ α ^ d * gsSqQ B (a.val + d) (by omega) := h1
        _ ≤ α ^ d * (α * gsSqQ B (a.val + d + 1) hd) :=
            mul_le_mul_of_nonneg_left h2 hpow_nn
        _ = α ^ (d + 1) * gsSqQ B (a.val + (d + 1)) hd := by
            rw [pow_succ]; ring
  have h := haux (b.val - a.val) (by have := b.isLt; have : a.val ≤ b.val := hab; omega)
  have heq : a.val + (b.val - a.val) = b.val := by
    have : a.val ≤ b.val := hab; omega
  have hgs_eq : gsSqQ B (a.val + (b.val - a.val)) (by have := b.isLt; omega) =
      gsSqQ B b.val b.isLt := by
    congr 1
  rwa [hgs_eq] at h

/-- Leading `m × k` column slice of a `k × k` integer matrix. -/
private def prefixCols {k m : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (hm : m ≤ k) :
    Matrix (Fin k) (Fin m) ℤ :=
  Matrix.of fun r c => M r ⟨c.val, by omega⟩

/-- Two full-rank row-bases of the same lattice are related by an integer unimodular matrix. -/
theorem sameRowLat_exists_unimodular {k : ℕ} {B₁ B₂ : Fin k → Fin k → ℤ}
    (hdet₁ : (Matrix.of B₁).det ≠ 0) (hdet₂ : (Matrix.of B₂).det ≠ 0)
    (hlat : SameRowLat B₂ B₁) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, |U.det| = 1 ∧ Matrix.of B₂ = U * Matrix.of B₁ := by
  -- From `hlat.1 : ∀ i, InRowLat B₂ (B₁ i)`, there exists `V` with `B₁ = V * B₂`.
  -- From `hlat.2 : ∀ i, InRowLat B₁ (B₂ i)`, there exists `U` with `B₂ = U * B₁`.
  have hV : ∃ V : Matrix (Fin k) (Fin k) ℤ, Matrix.of B₁ = V * Matrix.of B₂ := by
    choose c hc using hlat.1
    refine ⟨Matrix.of c, ?_⟩
    ext i r
    simpa [Matrix.mul_apply, Matrix.of_apply] using hc i r
  have hU : ∃ U : Matrix (Fin k) (Fin k) ℤ, Matrix.of B₂ = U * Matrix.of B₁ := by
    choose c hc using hlat.2
    refine ⟨Matrix.of c, ?_⟩
    ext i r
    simpa [Matrix.mul_apply, Matrix.of_apply] using hc i r
  obtain ⟨V, hVB⟩ := hV
  obtain ⟨U, hUB⟩ := hU
  have hdet_mul : U.det * V.det = 1 := by
    have h1 : (Matrix.of B₂).det = U.det * (Matrix.of B₁).det := by rw [hUB, Matrix.det_mul]
    have h2 : (Matrix.of B₁).det = V.det * (Matrix.of B₂).det := by rw [hVB, Matrix.det_mul]
    have h3 : (Matrix.of B₂).det = (U.det * V.det) * (Matrix.of B₂).det := calc
      (Matrix.of B₂).det = U.det * (Matrix.of B₁).det := h1
      _ = U.det * (V.det * (Matrix.of B₂).det) := by rw [h2]
      _ = (U.det * V.det) * (Matrix.of B₂).det := by ring
    have h4 : (1 - U.det * V.det) * (Matrix.of B₂).det = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h | h
    · linarith
    · exact absurd h hdet₂
  have hUabs : |U.det| = 1 := by
    have h1 : |U.det| * |V.det| = 1 := by
      rw [← abs_mul, hdet_mul, abs_one]
    exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) h1
  exact ⟨U, hUabs, hUB⟩

/-- **Leading principal minor ratio bound** from adjacent Gram–Schmidt ratio `α ≥ 1`. -/
theorem bD_ratio_le_of_ratio {k m : ℕ} {α : ℚ}
    (B₁ B₂ : Fin k → Fin k → ℤ) (U : Matrix (Fin k) (Fin k) ℤ)
    (hα : 1 ≤ α)
    (hdet₁ : (Matrix.of B₁).det ≠ 0)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B₁ a (by omega) ≤ α * gsSqQ B₁ (a + 1) (by omega))
    (hUdet : |U.det| = 1)
    (hB₂ : Matrix.of B₂ = U * Matrix.of B₁)
    (hm1 : 1 ≤ m) (hmk : m < k) :
    (bD (gramMat B₁) m : ℚ) ≤ α ^ (m * (k - m)) * (bD (gramMat B₂) m : ℚ) := by
  have hm : m ≤ k := hmk.le
  let Ut : Matrix (Fin k) (Fin k) ℤ := Uᵀ
  let Uk : Matrix (Fin k) (Fin m) ℤ := prefixCols Ut hm
  let Ukq : Matrix (Fin k) (Fin m) ℚ := Uk.map fun x : ℤ => (x : ℚ)
  let R : Matrix (Fin k) (Fin k) ℚ := gsTriU B₁
  let W : Matrix (Fin k) (Fin m) ℚ := R * Ukq
  let P : Finset {S : Finset (Fin k) // S ∈ Finset.univ.powersetCard m} :=
    (Finset.univ.powersetCard m).attach
  -- Step 1: Some `m × m` minor of `Uk` is nonzero (since `|Ut.det| = 1`).
  have hUt_det : Ut.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0; rw [h0, abs_zero] at hUdet; norm_num at hUdet
  have hUk_gram_pos : (0 : ℤ) < (Ukᵀ * Uk).det := by
    -- `Ukᵀ * Uk` is the leading `m × m` Gram matrix of rows of `U`, which is `bD (gramMat U) m`.
    have heq : (Ukᵀ * Uk).det = bD (gramMat U) m := by
      unfold bD
      rw [dite_eq_left hm]
      congr 1
    rw [heq]
    have hUdet_ne : (Matrix.of (fun i j => U i j)).det ≠ 0 := by
      intro h0; rw [show Matrix.of (fun i j => U i j) = U from rfl] at h0
      rw [h0, abs_zero] at hUdet; norm_num at hUdet
    exact bD_gram_pos (fun i j => U i j) hUdet_ne hm
  let good : Finset {S : Finset (Fin k) // S ∈ Finset.univ.powersetCard m} :=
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
    have hpos : (0 : ℚ) < (((Ukᵀ * Uk).det : ℤ) : ℚ) := by exact_mod_cast hUk_gram_pos
    linarith
  -- Step 2: Pick `S* ∈ good` maximizing `∑_{x ∈ S} x.val`.
  let wt : {S : Finset (Fin k) // S ∈ Finset.univ.powersetCard m} → ℕ :=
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
  -- Step 3: Upper-triangularity of `R` + maximality of `S*` ⇒ `det(W_{S*,:}) = det(Ukq_{S*,:})`.
  have hW_eq_Uk : (W.submatrix f id).det = (Ukq.submatrix f id).det := by
    show ((R * Ukq).submatrix f id).det = (Ukq.submatrix f id).det
    rw [det_mul_submatrix R Ukq f]
    rw [Finset.sum_eq_single (⇑f)]
    · have hdiag : ∏ r : Fin m, R (f r) (f r) = 1 :=
        Finset.prod_eq_one fun r _ => by simp [R, gsTriU]
      rw [hdiag, one_mul]
    · intro φ _ hne
      by_cases hinj : Function.Injective φ
      · by_cases hlt : ∃ r : Fin m, φ r < f r
        · obtain ⟨r, hr⟩ := hlt
          have h0 : R (f r) (φ r) = 0 := gsTriU_isUpperTriangular B₁ hr
          rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, zero_mul]
        · push_neg at hlt
          have hex_gt : ∃ r : Fin m, f r < φ r := by
            by_contra h
            push_neg at h
            exact hne (funext fun r => le_antisymm (h r) (hlt r))
          obtain ⟨r₀, hr₀⟩ := hex_gt
          let T : Finset (Fin k) := Finset.univ.image φ
          have hTcard : T.card = m := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          have hTmem : T ∈ Finset.univ.powersetCard m :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
          let Tsub : {S : Finset (Fin k) // S ∈ Finset.univ.powersetCard m} := ⟨T, hTmem⟩
          have hwt_lt : wt Sstar < wt Tsub := by
            have hS_sum : wt Sstar = ∑ r : Fin m, (f r).val := by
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
            have hT_sum : wt Tsub = ∑ r : Fin m, (φ r).val := by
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
      · have hex : ∃ a b : Fin m, a ≠ b ∧ φ a = φ b := by
          by_contra h; push_neg at h
          exact hinj fun a b hab => by_contra fun hne => h a b hne hab
        obtain ⟨a, b, hab, hφeq⟩ := hex
        have hdet0 : (Ukq.submatrix φ id).det = 0 :=
          Matrix.det_zero_of_row_eq hab (funext fun c => by simp [Matrix.submatrix_apply, hφeq])
        rw [hdet0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 4: Express `bD (gramMat B₂) m` as `det(Wᵀ * diag(gsSqQ B₁) * W)` and apply Cauchy–Binet.
  have hB₂_gram : (bD (gramMat B₂) m : ℚ) =
      (Wᵀ * Matrix.diagonal (fun j : Fin k => gsSqQ B₁ j.val j.isLt) * W).det := by
    let B₂t : Matrix (Fin k) (Fin k) ℤ := (Matrix.of B₂)ᵀ
    let B₂k : Matrix (Fin k) (Fin m) ℤ := prefixCols B₂t hm
    let B₂kq : Matrix (Fin k) (Fin m) ℚ := B₂k.map fun x : ℤ => (x : ℚ)
    have hmul_k : B₂k = (Matrix.of B₁)ᵀ * Uk := by
      have hBt : B₂t = (Matrix.of B₁)ᵀ * Ut := by
        dsimp only [B₂t, Ut]
        rw [hB₂, Matrix.transpose_mul]
      ext r c
      simp only [B₂k, Uk, prefixCols, Matrix.of_apply, hBt, Matrix.mul_apply]
    have hB₂kq_eq : B₂kq = gsMatQ B₁ * W := by
      have hcast : B₂kq = ((Matrix.of B₁)ᵀ.map fun x : ℤ => (x : ℚ)) * Ukq := by
        dsimp only [B₂kq, Ukq]
        rw [hmul_k]
        ext r c
        simp [Matrix.mul_apply]
      rw [hcast, gsMatQ_mul_gsTriU B₁, Matrix.mul_assoc]
    have hcast_det : (bD (gramMat B₂) m : ℚ) = (B₂kqᵀ * B₂kq).det := by
      unfold bD
      rw [dif_pos hm, Int.cast_det]
      congr 1
      ext i j
      simp [B₂kq, B₂k, B₂t, prefixCols, gramMat, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hcast_det, hB₂kq_eq, Matrix.transpose_mul]
    congr 1
    calc Wᵀ * (gsMatQ B₁)ᵀ * (gsMatQ B₁ * W)
        = Wᵀ * ((gsMatQ B₁)ᵀ * gsMatQ B₁) * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * Matrix.diagonal (fun j : Fin k => gsSqQ B₁ j.val j.isLt) * W := by
          rw [gsMatQ_gram_eq_diagonal B₁ hdet₁]
  have hcb_ge : (∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt) * (W.submatrix f id).det ^ 2 ≤
      (bD (gramMat B₂) m : ℚ) := by
    rw [hB₂_gram, cauchy_binet_diag W (fun j : Fin k => gsSqQ B₁ j.val j.isLt)]
    exact Finset.single_le_sum
      (f := fun S : {S : Finset (Fin k) // S ∈ Finset.univ.powersetCard m} =>
        (∏ r : Fin m,
          gsSqQ B₁ (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2 r).val
            (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2 r).isLt) *
          (W.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.prop).2) id).det ^ 2)
      (fun S _ => mul_nonneg
        (Finset.prod_nonneg fun r _ => (bStar_props B₁ hdet₁ _ _).2.1.le) (sq_nonneg _))
      (Finset.mem_attach _ Sstar)
  have hprod_le_B₂ : ∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt ≤ (bD (gramMat B₂) m : ℚ) := by
    have hWsq : (1 : ℚ) ≤ (W.submatrix f id).det ^ 2 := by rw [hW_eq_Uk]; exact hUkq_det_sq_ge
    calc ∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt
        = (∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt) * 1 := (mul_one _).symm
      _ ≤ (∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt) * (W.submatrix f id).det ^ 2 :=
          mul_le_mul_of_nonneg_left hWsq
            (Finset.prod_nonneg fun r _ => (bStar_props B₁ hdet₁ _ _).2.1.le)
      _ ≤ (bD (gramMat B₂) m : ℚ) := hcb_ge
  -- Step 5: Apply `gsSqQ_ratio_chain` coordinatewise on `r ≤ (f r).val ≤ k - m + r`.
  have hα_nn : (0 : ℚ) ≤ α := by linarith
  have hterm_le : ∀ r : Fin m,
      gsSqQ B₁ r.val (by omega) ≤ α ^ (k - m) * gsSqQ B₁ (f r).val (f r).isLt := by
    intro r
    have hbd := orderEmb_bounds f r
    have hle : (⟨r.val, by omega⟩ : Fin k) ≤ f r := hbd.1
    have h1 := gsSqQ_ratio_chain B₁ hdet₁ hα hratio hle
    have hsub : (f r).val - r.val ≤ k - m := by omega
    have hpow_le : α ^ ((f r).val - r.val) ≤ α ^ (k - m) := pow_le_pow_right₀ hα hsub
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (bStar_props B₁ hdet₁ _ _).2.1.le)
  calc (bD (gramMat B₁) m : ℚ)
      = ∏ r : Fin m, gsSqQ B₁ r.val (by omega) := bD_eq_prod_gsSqQ B₁ hdet₁ hm
    _ ≤ ∏ r : Fin m, (α ^ (k - m) * gsSqQ B₁ (f r).val (f r).isLt) :=
        prod_le_prod_nonneg (fun r _ => (bStar_props B₁ hdet₁ _ _).2.1.le) (fun r _ => hterm_le r)
    _ = (∏ _r : Fin m, α ^ (k - m)) * (∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt) :=
        Finset.prod_mul_distrib
    _ = α ^ (m * (k - m)) * (∏ r : Fin m, gsSqQ B₁ (f r).val (f r).isLt) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (k - m) m]
    _ ≤ α ^ (m * (k - m)) * (bD (gramMat B₂) m : ℚ) :=
        mul_le_mul_of_nonneg_left hprod_le_B₂ (pow_nonneg hα_nn _)

/-- **Full LLL potential ratio bound (exact rational form, raised to the 6th power)**
directly over `SameRowLat` and the adjacent Gram–Schmidt ratio `α ≥ 1`:
`(lllPhi (gramMat B₁) : ℚ) ^ 6 ≤ α ^ (k * (k * k - 1)) * (lllPhi (gramMat B₂) : ℚ) ^ 6`. -/
theorem lllPhi_ratio_le_of_ratio {k : ℕ} {α : ℚ}
    (B₁ B₂ : Fin k → Fin k → ℤ)
    (hα : 1 ≤ α)
    (hdet₁ : (Matrix.of B₁).det ≠ 0)
    (hdet₂ : (Matrix.of B₂).det ≠ 0)
    (hlat : SameRowLat B₂ B₁)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B₁ a (by omega) ≤ α * gsSqQ B₁ (a + 1) (by omega)) :
    (lllPhi (gramMat B₁) : ℚ) ^ 6 ≤
      α ^ (k * (k * k - 1)) * (lllPhi (gramMat B₂) : ℚ) ^ 6 := by
  obtain ⟨U, hUdet, hUB⟩ := sameRowLat_exists_unimodular hdet₁ hdet₂ hlat
  have hprod : (lllPhi (gramMat B₁) : ℚ) ≤
      α ^ (∑ m ∈ Finset.Ico 1 k, m * (k - m)) * (lllPhi (gramMat B₂) : ℚ) := by
    unfold lllPhi
    rw [Int.cast_prod, Int.cast_prod]
    have hstep : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B₁) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, (α ^ (m * (k - m)) * (bD (gramMat B₂) m : ℚ)) := by
      refine prod_le_prod_nonneg (fun m hm => ?_) (fun m hm => ?_)
      · have hmk : m ≤ k := (Finset.mem_Ico.mp hm).2.le
        exact_mod_cast (bD_gram_pos B₁ hdet₁ hmk).le
      · have ⟨hm1, hmk⟩ := Finset.mem_Ico.mp hm
        exact bD_ratio_le_of_ratio B₁ B₂ U hα hdet₁ hratio hUdet hUB hm1 hmk
    calc ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B₁) m : ℚ)
        ≤ ∏ m ∈ Finset.Ico 1 k, (α ^ (m * (k - m)) * (bD (gramMat B₂) m : ℚ)) := hstep
      _ = (∏ m ∈ Finset.Ico 1 k, α ^ (m * (k - m))) *
            (∏ m ∈ Finset.Ico 1 k, (bD (gramMat B₂) m : ℚ)) :=
          Finset.prod_mul_distrib
      _ = α ^ (∑ m ∈ Finset.Ico 1 k, m * (k - m)) *
            (∏ m ∈ Finset.Ico 1 k, (bD (gramMat B₂) m : ℚ)) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hnn₁ : (0 : ℚ) ≤ (lllPhi (gramMat B₁) : ℚ) := by
    exact_mod_cast (lllPhi_pos B₁ hdet₁).le
  have hpow6 := pow_le_pow_left₀ hnn₁ hprod 6
  rw [mul_pow, ← pow_mul, mul_comm _ 6, sum_Ico_k_mul_n_sub_k k] at hpow6
  exact hpow6

end HermiteSVP.Gen.ProgressiveLLL
