import Submission.SublatticeCompose
import Submission.LLLReduced
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Duality & Interval-Composition Meta-Theorem (AEPS25 / Mordell / Slide)

Provides a clean, subroutine-agnostic interval composition framework over square integer
bases `B : Matrix (Fin n) (Fin n) ℤ` (columns generate the lattice, matching
`Challenge.lean`, `SublatticeCompose.lean`, and `LLLReduced.lean`):

1. **Prefix & window determinants:**
   `prefixDet B m = sublatticeDet (prefixColsRect B m hm)` and
   `windowDet B a c ha hc = prefixDet B c hc / prefixDet B a ha`, with
   `windowDet_mul` (`a ≤ p ≤ c → windowDet a c = windowDet a p * windowDet p c`) and
   `windowDet_sq_eq_prod_gsNormSq`.

2. **Unimodular window transforms (`UnimodularOnWindow B B' a c`):**
   Block-upper-triangular unimodular column operations on `[a, c)` that explicitly allow
   nonzero entries in rows `[0, a)` (i.e. size-reduction of `[a, c)` against `[0, a)`).
   Proves `.refl`, `.trans`, `.mono`, `.fullRank`, `prefixDet_eq_of_le`,
   `prefixDet_eq_of_ge`, and `windowDet_eq`.

3. **Symmetric interval composition meta-theorems:**
   - `compose_left_primal` (`a < q < p < c`): left/primal split `[a, c) → [a, p) → [a, q)`
     with loss `γ₂ * γ₁ ^ ((q - a) / (p - a))`.
   - `compose_right_dual` (`a < p < q < c`): right/dual split `[a, c) → [p, c) → [q, c)`
     with loss `γ₂ * γ₁ ^ ((c - q) / (c - p))`.
   - `leftDet_le_of_rightDet_ge` (exact `D_{a,c} = D_{a,p} * D_{p,c}` duality bridge).
   - `hermiteShortVector_of_interval_split_one` (`a = 0, c = n, q = 1 → HermiteShortVector`).
   - `mordell_two_step` (dual-short vector giving `D_{n-1,n} ≥ γ_n^(-1/2) D^{1/n}` ⇒
     `D_{0,n-1} ≤ √γ_n D^{(n-1)/n}`, composed via `compose_left_primal` with an `(n-1)`-SVP
     step to obtain `D_{0,1} ≤ √γ_{n-1} * (√γ_n)^{1/(n-1)} * D^{1/n}`).

4. **Canonical rectangular dual basis (`dualBasisR`):**
   `dualBasisR B = (B.map Int.cast) * ((Bᵀ * B).map Int.cast)⁻¹`, proving
   `Bᵀ * dualBasisR B = 1`, `(dualBasisR B)ᵀ * dualBasisR B = ((Bᵀ * B).map Int.cast)⁻¹`,
   and `Real.sqrt ((dualBasisR B)ᵀ * dualBasisR B).det = (sublatticeDet B)⁻¹`.

5. **RV64IM composition wrappers:**
   `compose_rv64_left_primal` and `compose_rv64_right_dual` built directly on
   `SublatticeCompose.compose_rv64_subroutines` (cycle bound `W₁ + W_glue + W₂`, shared
   scratch `max S₁ S₂`).
-/

set_option autoImplicit false

namespace HermiteSVP.Compose

open Matrix
open scoped BigOperators Matrix

/-! ## 1. Prefix and Window Determinants -/

/-- Determinant (covolume) of the lattice spanned by the first `m` columns of `B`. -/
noncomputable def prefixDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hm : m ≤ n) : ℝ :=
  sublatticeDet (prefixColsRect B m hm)

theorem prefixDet_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hm : m ≤ n) :
    0 ≤ prefixDet B m hm :=
  sublatticeDet_nonneg _

theorem prefixDet_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    prefixDet B 0 (Nat.zero_le n) = 1 := by
  unfold prefixDet sublatticeDet
  have hdet : ((prefixColsRect B 0 (Nat.zero_le n))ᵀ * prefixColsRect B 0 (Nat.zero_le n)).det = 1 :=
    Matrix.det_eq_one_of_card_eq_zero (by simp)
  rw [hdet]
  simp

theorem prefixDet_full {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    prefixDet B n le_rfl = |(B.det : ℝ)| := by
  have heq : prefixColsRect B n le_rfl = B := by
    ext i j
    simp [prefixColsRect]
  unfold prefixDet
  rw [heq]
  exact sublatticeDet_square B

theorem prefixDet_sq_eq_prod_gsNormSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hfr : FullRank B) (m : ℕ) (hm : m ≤ n) :
    prefixDet B m hm ^ 2 = ∏ j : Fin m, (gsNormSq B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : ℝ) := by
  have hfr_p : FullRank (prefixColsRect B m hm) := fullRank_prefixColsRect B hfr hm
  unfold prefixDet sublatticeDet
  rw [Real.sq_sqrt (by exact_mod_cast hfr_p.le)]
  have hgramQ : ((((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det : ℤ) : ℚ) =
      ∏ j : Fin m, gsNormSq (prefixColsRect B m hm) j :=
    gram_det_eq_prod_gsNormSq (prefixColsRect B m hm)
  have hgs : ∀ j : Fin m, gsNormSq (prefixColsRect B m hm) j =
      gsNormSq B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := fun j => by
    unfold gsNormSq
    rw [gsVec_prefixColsRect B hm j.val j.isLt]
  have hQ : ((((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det : ℤ) : ℚ) =
      ∏ j : Fin m, gsNormSq B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
    rw [hgramQ]
    exact Finset.prod_congr rfl fun j _ => hgs j
  have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
  simpa only [Rat.cast_intCast, Rat.cast_prod] using hR

theorem prefixDet_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B)
    (m : ℕ) (hm : m ≤ n) : 0 < prefixDet B m hm := by
  have hfr_p : FullRank (prefixColsRect B m hm) := fullRank_prefixColsRect B hfr hm
  unfold prefixDet sublatticeDet
  exact Real.sqrt_pos.mpr (by exact_mod_cast hfr_p)

/-- Covolume of the projected subquotient lattice on columns `[a, c)`. -/
noncomputable def windowDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) : ℝ :=
  prefixDet B c hc / prefixDet B a ha

theorem windowDet_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) : 0 ≤ windowDet B a c ha hc :=
  div_nonneg (prefixDet_nonneg B c hc) (prefixDet_nonneg B a ha)

theorem windowDet_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B)
    (a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) : 0 < windowDet B a c ha hc :=
  div_pos (prefixDet_pos B hfr c hc) (prefixDet_pos B hfr a ha)

theorem windowDet_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (c : ℕ) (hc : c ≤ n) :
    windowDet B 0 c (Nat.zero_le n) hc = prefixDet B c hc := by
  unfold windowDet
  rw [prefixDet_zero, div_one]

theorem windowDet_full {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    windowDet B 0 n (Nat.zero_le n) le_rfl = |(B.det : ℝ)| := by
  rw [windowDet_zero, prefixDet_full]

theorem windowDet_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B)
    {a p c : ℕ} (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n) :
    windowDet B a c ha hc = windowDet B a p ha hp * windowDet B p c hp hc := by
  unfold windowDet
  have hp_ne : prefixDet B p hp ≠ 0 := (prefixDet_pos B hfr p hp).ne'
  have ha_ne : prefixDet B a ha ≠ 0 := (prefixDet_pos B hfr a ha).ne'
  field_simp [ha_ne, hp_ne]

theorem windowDet_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hfr : FullRank B)
    (a : ℕ) (ha : a ≤ n) : windowDet B a a ha ha = 1 :=
  div_self (prefixDet_pos B hfr a ha).ne'

theorem windowDet_sq_eq_prod_gsNormSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hfr : FullRank B) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ n) :
    windowDet B a c (hac.trans hc) hc ^ 2 =
      ∏ j ∈ Finset.Ico a c,
        if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1 := by
  have hprod_fin : ∀ (m : ℕ) (hm : m ≤ n),
      ∏ j : Fin m, (gsNormSq B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : ℝ) =
        ∏ j ∈ Finset.range m, if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1 := by
    intro m hm
    symm
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by
      have hlt : j.val < n := Nat.lt_of_lt_of_le j.isLt hm
      exact dif_pos hlt
  unfold windowDet
  rw [div_pow, prefixDet_sq_eq_prod_gsNormSq B hfr c hc,
      prefixDet_sq_eq_prod_gsNormSq B hfr a (hac.trans hc),
      hprod_fin c hc, hprod_fin a (hac.trans hc)]
  have hsplit : (∏ j ∈ Finset.range a, if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1) *
      (∏ j ∈ Finset.Ico a c, if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1) =
      ∏ j ∈ Finset.range c, if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1 := by
    exact Finset.prod_range_mul_prod_Ico _ hac
  have hpos_a : (∏ j ∈ Finset.range a, if hj : j < n then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1) ≠ 0 := by
    rw [← hprod_fin a (hac.trans hc), ← prefixDet_sq_eq_prod_gsNormSq B hfr a (hac.trans hc)]
    exact pow_ne_zero 2 (prefixDet_pos B hfr a (hac.trans hc)).ne'
  rw [← hsplit, mul_div_cancel_left₀ _ hpos_a]

/-! ## 2. Unimodular Window Transforms -/

/-- `U` acts unimodularly on columns `[a, c)` while allowing nonzero entries in rows `[0, a)`
(so size-reduction of `[a, c)` against `[0, a)` is permitted). -/
structure IsWindowUnimodular (n a c : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop where
  id_outside : ∀ j : Fin n, ¬(a ≤ j.val ∧ j.val < c) → ∀ i : Fin n,
    U i j = if i = j then 1 else 0
  zero_below : ∀ j : Fin n, a ≤ j.val → j.val < c → ∀ i : Fin n, c ≤ i.val →
    U i j = 0
  det_abs_one : |U.det| = 1

theorem IsWindowUnimodular.one (n a c : ℕ) : IsWindowUnimodular n a c 1 where
  id_outside j _ i := by simp [Matrix.one_apply]
  zero_below j _ hjc i hci := by
    have hne : i ≠ j := fun h => by
      have := congrArg Fin.val h; omega
    simp [Matrix.one_apply, hne]
  det_abs_one := by simp [Matrix.det_one]

theorem IsWindowUnimodular.mul {n a c : ℕ} {U V : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsWindowUnimodular n a c U) (hV : IsWindowUnimodular n a c V) :
    IsWindowUnimodular n a c (U * V) where
  id_outside j hj i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hV.id_outside j hj j, if_pos rfl, mul_one]
      exact hU.id_outside j hj i
    · intro k _ hkj
      rw [hV.id_outside j hj k, if_neg hkj, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  zero_below j haj hjc i hci := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : c ≤ k.val
    · rw [hV.zero_below j haj hjc k hk, mul_zero]
    · by_cases hka : a ≤ k.val
      · rw [hU.zero_below k hka (by omega) i hci, zero_mul]
      · have hne : i ≠ k := fun h => by have := congrArg Fin.val h; omega
        rw [hU.id_outside k (by omega) i, if_neg hne, zero_mul]
  det_abs_one := by
    rw [Matrix.det_mul, abs_mul, hU.det_abs_one, hV.det_abs_one, one_mul]

theorem IsWindowUnimodular.mono {n a a' c' c : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (haa' : a ≤ a') (hcc' : c' ≤ c) (hU : IsWindowUnimodular n a' c' U) :
    IsWindowUnimodular n a c U where
  id_outside j hj i := hU.id_outside j (fun h => hj ⟨haa'.trans h.1, lt_of_lt_of_le h.2 hcc'⟩) i
  zero_below j haj hjc i hci := by
    by_cases hwin : a' ≤ j.val ∧ j.val < c'
    · exact hU.zero_below j hwin.1 hwin.2 i (hcc'.trans hci)
    · have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      rw [hU.id_outside j hwin i, if_neg hne]
  det_abs_one := hU.det_abs_one

theorem IsWindowUnimodular.det_ne_zero {n a c : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsWindowUnimodular n a c U) : U.det ≠ 0 := by
  intro h0
  have := hU.det_abs_one
  rw [h0, abs_zero] at this
  norm_num at this

/-- `B'` is obtained from `B` by a unimodular transform on window `[a, c)`. -/
def UnimodularOnWindow {n : ℕ} (B B' : Matrix (Fin n) (Fin n) ℤ) (a c : ℕ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsWindowUnimodular n a c U ∧ B' = B * U

theorem UnimodularOnWindow.refl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (a c : ℕ) :
    UnimodularOnWindow B B a c :=
  ⟨1, IsWindowUnimodular.one n a c, (Matrix.mul_one B).symm⟩

theorem UnimodularOnWindow.trans {n a c : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℤ}
    (h₁₂ : UnimodularOnWindow B₁ B₂ a c) (h₂₃ : UnimodularOnWindow B₂ B₃ a c) :
    UnimodularOnWindow B₁ B₃ a c := by
  obtain ⟨U, hU, rfl⟩ := h₁₂
  obtain ⟨V, hV, rfl⟩ := h₂₃
  exact ⟨U * V, hU.mul hV, Matrix.mul_assoc B₁ U V⟩

theorem UnimodularOnWindow.mono {n a a' c' c : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (haa' : a ≤ a') (hcc' : c' ≤ c) (h : UnimodularOnWindow B B' a' c') :
    UnimodularOnWindow B B' a c := by
  obtain ⟨U, hU, rfl⟩ := h
  exact ⟨U, hU.mono haa' hcc', rfl⟩

theorem UnimodularOnWindow.sublatticeOf {n a c : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : UnimodularOnWindow B B' a c) : SublatticeOf B' B := by
  obtain ⟨U, _, rfl⟩ := h
  exact ⟨U, rfl⟩

theorem UnimodularOnWindow.det_abs_eq {n a c : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : UnimodularOnWindow B B' a c) : |B'.det| = |B.det| := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [Matrix.det_mul, abs_mul, hU.det_abs_one, mul_one]

theorem UnimodularOnWindow.fullRank {n a c : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (h : UnimodularOnWindow B B' a c) (hfr : FullRank B) : FullRank B' := by
  rw [fullRank_iff_det_ne_zero] at hfr ⊢
  obtain ⟨U, hU, rfl⟩ := h
  rw [Matrix.det_mul]
  exact mul_ne_zero hfr hU.det_ne_zero

/-- For `m ≤ a`, the first `m` columns are untouched, so `prefixDet B' m = prefixDet B m`. -/
theorem UnimodularOnWindow.prefixDet_eq_of_le {n a c m : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (h : UnimodularOnWindow B B' a c)
    (hm : m ≤ n) (hma : m ≤ a) :
    prefixDet B' m hm = prefixDet B m hm := by
  obtain ⟨U, hU, rfl⟩ := h
  have hcol : prefixColsRect (B * U) m hm = prefixColsRect B m hm := by
    ext i j
    simp only [prefixColsRect, Matrix.of_apply, Matrix.mul_apply]
    have hjlt : j.val < a := Nat.lt_of_lt_of_le j.isLt hma
    have hnot : ¬(a ≤ (Fin.castLE hm j).val ∧ (Fin.castLE hm j).val < c) := by
      change ¬(a ≤ j.val ∧ j.val < c)
      omega
    rw [Finset.sum_eq_single (Fin.castLE hm j)]
    · rw [hU.id_outside (Fin.castLE hm j) hnot (Fin.castLE hm j), if_pos rfl, mul_one]
    · intro k _ hkj
      rw [hU.id_outside (Fin.castLE hm j) hnot k, if_neg hkj, mul_zero]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  unfold prefixDet
  rw [hcol]

/-- Helper: leading `m × m` block of a window-unimodular matrix with `c ≤ m` has `|det| = 1`. -/
private theorem isWindowUnimodular_prefix_det_abs_one {n a c m : ℕ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsWindowUnimodular n a c U)
    (hm : m ≤ n) (hcm : c ≤ m) :
    |(Matrix.of fun (i j : Fin m) =>
        U ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).det| = 1 := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hm))
  let Um : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    U ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let Ur : Matrix (Fin (n - m)) (Fin (n - m)) ℤ := 1
  let B0 : Matrix (Fin m) (Fin (n - m)) ℤ := 0
  have hblk : Matrix.reindex e.symm e.symm U = Matrix.fromBlocks Um B0 0 Ur := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Um, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        congr 1 <;> exact Fin.ext (by simp [finSumFinEquiv])
      | inr j =>
        simp only [B0, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hval : (e (Sum.inr j)).val = m + j.val := by simp [e, finSumFinEquiv]
        have hival : (e (Sum.inl i)).val = i.val := by simp [e, finSumFinEquiv]
        have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h => by
          have := congrArg Fin.val h; omega
        rw [hU.id_outside (e (Sum.inr j)) (by omega) (e (Sum.inl i)), if_neg hne]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hival : (e (Sum.inr i)).val = m + i.val := by simp [e, finSumFinEquiv]
        have hjval : (e (Sum.inl j)).val = j.val := by simp [e, finSumFinEquiv]
        by_cases hwin : a ≤ j.val ∧ j.val < c
        · exact hU.zero_below (e (Sum.inl j)) (by omega) (by omega) (e (Sum.inr i)) (by omega)
        · have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h => by
            have := congrArg Fin.val h; omega
          rw [hU.id_outside (e (Sum.inl j)) (by omega) (e (Sum.inr i)), if_neg hne]
      | inr j =>
        simp only [Ur, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        have hival : (e (Sum.inr i)).val = m + i.val := by simp [e, finSumFinEquiv]
        have hjval : (e (Sum.inr j)).val = m + j.val := by simp [e, finSumFinEquiv]
        rw [hU.id_outside (e (Sum.inr j)) (by omega) (e (Sum.inr i))]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := fun h => hij (Sum.inr.inj (e.injective h))
          simp [hij, hne]
  have hdet_eq : U.det = Um.det := by
    have h1 := Matrix.det_reindex_self e.symm U
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h1
    exact h1.symm
  rw [← hdet_eq]
  exact hU.det_abs_one

/-- For `c ≤ m`, columns `[0, m)` undergo a unimodular transform, so `prefixDet B' m = prefixDet B m`. -/
theorem UnimodularOnWindow.prefixDet_eq_of_ge {n a c m : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (h : UnimodularOnWindow B B' a c)
    (hm : m ≤ n) (hcm : c ≤ m) :
    prefixDet B' m hm = prefixDet B m hm := by
  obtain ⟨U, hU, rfl⟩ := h
  let Um : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    U ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  have hmul' : prefixColsRect (B * U) m hm = prefixColsRect B m hm * Um := by
    ext i j
    simp only [prefixColsRect, Um, Matrix.mul_apply, Matrix.of_apply]
    have hcj : (Fin.castLE hm j : Fin n) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := rfl
    rw [hcj]
    have hsplit : ∑ k : Fin n, B i k * U k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m),
          B i k * U k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hge : m ≤ k.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        exact hk
      by_cases hwin : a ≤ j.val ∧ j.val < c
      · rw [hU.zero_below ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ hwin.1 hwin.2 k (hcm.trans hge), mul_zero]
      · have hne : k ≠ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := fun he => by
          have := congrArg Fin.val he; dsimp at this; omega
        rw [hU.id_outside ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ hwin k, if_neg hne, mul_zero]
    rw [hsplit]
    symm
    refine Finset.sum_nbij (fun k : Fin m => (⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · intro x _ y _ hxy; exact Fin.ext (Fin.mk.inj hxy)
    · intro k hk
      have hlt : k.val < m := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro _ _; rfl
  have hdetU : |Um.det| = 1 := isWindowUnimodular_prefix_det_abs_one hU hm hcm
  have hdet_sq : Um.det ^ 2 = 1 := by
    have := congrArg (fun x : ℤ => x ^ 2) hdetU
    simpa [sq_abs] using this
  have hgram : ((prefixColsRect (B * U) m hm)ᵀ * prefixColsRect (B * U) m hm).det =
      ((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det := by
    rw [hmul', Matrix.transpose_mul]
    have hassoc : Umᵀ * (prefixColsRect B m hm)ᵀ * (prefixColsRect B m hm * Um) =
        Umᵀ * ((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm) * Um := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc Um.det * ((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det * Um.det
        = Um.det ^ 2 * ((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det := by ring
      _ = ((prefixColsRect B m hm)ᵀ * prefixColsRect B m hm).det := by rw [hdet_sq, one_mul]
  unfold prefixDet sublatticeDet
  rw [hgram]

theorem UnimodularOnWindow.windowDet_eq {n a c : ℕ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (h : UnimodularOnWindow B B' a c)
    (ha : a ≤ n) (hc : c ≤ n) :
    windowDet B' a c ha hc = windowDet B a c ha hc := by
  unfold windowDet
  rw [h.prefixDet_eq_of_ge hc le_rfl, h.prefixDet_eq_of_le ha le_rfl]

/-! ## 3. Symmetric Interval Composition Meta-Theorems (Primal/Left & Dual/Right) -/

/-- Left/primal split of window `[a, c)` at `p`: `D_{a, p} ≤ γ * D_{a, c}^((p - a)/(c - a))`. -/
structure IntervalSplitLeftSpec (n a c p : ℕ) (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n)
    (γ : ℝ) (bout : ℕ) (B B' : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimod : UnimodularOnWindow B B' a c
  fits : EntriesFit bout B'
  det_le : windowDet B' a p ha hp ≤
    γ * (windowDet B' a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a))

/-- Right/dual split of window `[a, c)` at `p`: `D_{p, c} ≤ γ * D_{a, c}^((c - p)/(c - a))`. -/
structure IntervalSplitRightSpec (n a c p : ℕ) (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n)
    (γ : ℝ) (bout : ℕ) (B B' : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimod : UnimodularOnWindow B B' a c
  fits : EntriesFit bout B'
  det_le : windowDet B' p c hp hc ≤
    γ * (windowDet B' a c ha hc) ^ (((c : ℝ) - p) / ((c : ℝ) - a))

/-- Relational left/primal interval-split algorithm. -/
def IntervalSplitLeftAlgo (n a c p : ℕ) (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n)
    (γ : ℝ) (bin bout : ℕ) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℤ, FullRank B → EntriesFit bin B →
    ∃ B' : Matrix (Fin n) (Fin n) ℤ, IntervalSplitLeftSpec n a c p ha hp hc γ bout B B'

/-- Relational right/dual interval-split algorithm. -/
def IntervalSplitRightAlgo (n a c p : ℕ) (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n)
    (γ : ℝ) (bin bout : ℕ) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℤ, FullRank B → EntriesFit bin B →
    ∃ B' : Matrix (Fin n) (Fin n) ℤ, IntervalSplitRightSpec n a c p ha hp hc γ bout B B'

/-- Duality bridge: a lower bound on the right window `D_{p, c}` gives an upper bound on the
left window `D_{a, p}` via `D_{a, c} = D_{a, p} * D_{p, c}`. -/
theorem leftDet_le_of_rightDet_ge {n a p c : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hfr : FullRank B) (hac : a < c) (ha : a ≤ n) (hp : p ≤ n) (hc : c ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (hright : γ⁻¹ * (windowDet B a c ha hc) ^ (((c : ℝ) - p) / ((c : ℝ) - a)) ≤
      windowDet B p c hp hc) :
    windowDet B a p ha hp ≤
      γ * (windowDet B a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a)) := by
  have hDac_pos : 0 < windowDet B a c ha hc := windowDet_pos B hfr a c ha hc
  have hmul := windowDet_mul B hfr ha hp hc
  have hca : (c : ℝ) - a ≠ 0 := (sub_pos.mpr (by exact_mod_cast hac)).ne'
  have hsum : ((p : ℝ) - a) / ((c : ℝ) - a) + ((c : ℝ) - p) / ((c : ℝ) - a) = 1 := by
    field_simp [hca]; ring
  have hpow : (windowDet B a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a)) *
      (windowDet B a c ha hc) ^ (((c : ℝ) - p) / ((c : ℝ) - a)) =
      windowDet B a c ha hc := by
    rw [← Real.rpow_add hDac_pos, hsum, Real.rpow_one]
  have hstep : windowDet B a p ha hp *
      (γ⁻¹ * (windowDet B a c ha hc) ^ (((c : ℝ) - p) / ((c : ℝ) - a))) ≤
      windowDet B a p ha hp * windowDet B p c hp hc :=
    mul_le_mul_of_nonneg_left hright (windowDet_pos B hfr a p ha hp).le
  rw [← hmul] at hstep
  conv_rhs at hstep => rw [← hpow]
  have hpr_pos : 0 < (windowDet B a c ha hc) ^ (((c : ℝ) - p) / ((c : ℝ) - a)) :=
    Real.rpow_pos_of_pos hDac_pos _
  have h1 : windowDet B a p ha hp * γ⁻¹ ≤
      (windowDet B a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a)) :=
    le_of_mul_le_mul_right (by rwa [← mul_assoc] at hstep) hpr_pos
  have h2 := mul_le_mul_of_nonneg_right h1 hγ.le
  calc windowDet B a p ha hp
      = windowDet B a p ha hp * γ⁻¹ * γ := by
        rw [mul_assoc, inv_mul_cancel₀ hγ.ne', mul_one]
    _ ≤ (windowDet B a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a)) * γ := h2
    _ = γ * (windowDet B a c ha hc) ^ (((p : ℝ) - a) / ((c : ℝ) - a)) := mul_comm _ _

/-- **Left/Primal Interval Composition:** `a < q < p < c`.
Composing `[a, c) → [a, p)` (loss `γ₁`) with `[a, p) → [a, q)` (loss `γ₂`) yields
`[a, c) → [a, q)` with loss `γ₂ * γ₁ ^ ((q - a) / (p - a))`. -/
theorem compose_left_primal {n a q p c : ℕ} {γ₁ γ₂ : ℝ} {b₁ b₂ b₃ : ℕ}
    (haq : a < q) (hqp : q < p) (hpc : p < c) (hcn : c ≤ n)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (A₁ : IntervalSplitLeftAlgo n a c p (by omega) (by omega) hcn γ₁ b₁ b₂)
    (A₂ : IntervalSplitLeftAlgo n a p q (by omega) (by omega) (by omega) γ₂ b₂ b₃) :
    IntervalSplitLeftAlgo n a c q (by omega) (by omega) hcn
      (γ₂ * γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a))) b₁ b₃ := by
  intro B₁ hfr₁ hfit₁
  obtain ⟨B₂, s₂⟩ := A₁ B₁ hfr₁ hfit₁
  have hfr₂ : FullRank B₂ := s₂.unimod.fullRank hfr₁
  obtain ⟨B₃, s₃⟩ := A₂ B₂ hfr₂ s₂.fits
  have hu₃_ac : UnimodularOnWindow B₂ B₃ a c := s₃.unimod.mono le_rfl (by omega)
  have hu_all : UnimodularOnWindow B₁ B₃ a c := s₂.unimod.trans hu₃_ac
  have hDap_eq : windowDet B₃ a p (by omega) (by omega) =
      windowDet B₂ a p (by omega) (by omega) :=
    s₃.unimod.windowDet_eq (by omega) (by omega)
  have hDac_eq : windowDet B₃ a c (by omega) hcn =
      windowDet B₂ a c (by omega) hcn :=
    hu₃_ac.windowDet_eq (by omega) hcn
  have hD₂_nn : 0 ≤ windowDet B₂ a p (by omega) (by omega) := windowDet_nonneg _ _ _ _ _
  have hDc_nn : 0 ≤ windowDet B₂ a c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hpa_pos : (0 : ℝ) < (p : ℝ) - a := sub_pos.mpr (by exact_mod_cast (by omega : a < p))
  have hz_nn : (0 : ℝ) ≤ ((q : ℝ) - a) / ((p : ℝ) - a) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast haq.le)) hpa_pos.le
  have hexp : (((p : ℝ) - a) / ((c : ℝ) - a)) * (((q : ℝ) - a) / ((p : ℝ) - a)) =
      ((q : ℝ) - a) / ((c : ℝ) - a) := by
    rw [div_mul_div_comm, mul_comm ((p : ℝ) - a) ((q : ℝ) - a)]
    exact mul_div_mul_right _ _ hpa_pos.ne'
  refine ⟨B₃, ⟨hu_all, s₃.fits, ?_⟩⟩
  rw [hDac_eq]
  have hstep : windowDet B₂ a p (by omega) (by omega) ^ (((q : ℝ) - a) / ((p : ℝ) - a)) ≤
      (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((p : ℝ) - a) / ((c : ℝ) - a))) ^
        (((q : ℝ) - a) / ((p : ℝ) - a)) :=
    Real.rpow_le_rpow hD₂_nn s₂.det_le hz_nn
  have hrhs : (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((p : ℝ) - a) / ((c : ℝ) - a))) ^
        (((q : ℝ) - a) / ((p : ℝ) - a)) =
      γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
        windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a)) := by
    rw [Real.mul_rpow hγ₁ (Real.rpow_nonneg hDc_nn _), ← Real.rpow_mul hDc_nn, hexp]
  calc windowDet B₃ a q (by omega) (by omega)
      ≤ γ₂ * windowDet B₃ a p (by omega) (by omega) ^ (((q : ℝ) - a) / ((p : ℝ) - a)) := s₃.det_le
    _ = γ₂ * windowDet B₂ a p (by omega) (by omega) ^ (((q : ℝ) - a) / ((p : ℝ) - a)) := by rw [hDap_eq]
    _ ≤ γ₂ * (γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
          windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a))) :=
        mul_le_mul_of_nonneg_left (hstep.trans hrhs.le) hγ₂
    _ = γ₂ * γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
          windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a)) := by ring

/-- **Right/Dual Interval Composition:** `a < p < q < c`.
Composing `[a, c) → [p, c)` (loss `γ₁`) with `[p, c) → [q, c)` (loss `γ₂`) yields
`[a, c) → [q, c)` with loss `γ₂ * γ₁ ^ ((c - q) / (c - p))`. -/
theorem compose_right_dual {n a p q c : ℕ} {γ₁ γ₂ : ℝ} {b₁ b₂ b₃ : ℕ}
    (hap : a < p) (hpq : p < q) (hqc : q < c) (hcn : c ≤ n)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (A₁ : IntervalSplitRightAlgo n a c p (by omega) (by omega) hcn γ₁ b₁ b₂)
    (A₂ : IntervalSplitRightAlgo n p c q (by omega) (by omega) hcn γ₂ b₂ b₃) :
    IntervalSplitRightAlgo n a c q (by omega) (by omega) hcn
      (γ₂ * γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p))) b₁ b₃ := by
  intro B₁ hfr₁ hfit₁
  obtain ⟨B₂, s₂⟩ := A₁ B₁ hfr₁ hfit₁
  have hfr₂ : FullRank B₂ := s₂.unimod.fullRank hfr₁
  obtain ⟨B₃, s₃⟩ := A₂ B₂ hfr₂ s₂.fits
  have hu₃_ac : UnimodularOnWindow B₂ B₃ a c := s₃.unimod.mono (by omega) le_rfl
  have hu_all : UnimodularOnWindow B₁ B₃ a c := s₂.unimod.trans hu₃_ac
  have hDpc_eq : windowDet B₃ p c (by omega) hcn =
      windowDet B₂ p c (by omega) hcn :=
    s₃.unimod.windowDet_eq (by omega) hcn
  have hDac_eq : windowDet B₃ a c (by omega) hcn =
      windowDet B₂ a c (by omega) hcn :=
    hu₃_ac.windowDet_eq (by omega) hcn
  have hD₂_nn : 0 ≤ windowDet B₂ p c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hDc_nn : 0 ≤ windowDet B₂ a c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hcp_pos : (0 : ℝ) < (c : ℝ) - p := sub_pos.mpr (by exact_mod_cast (by omega : p < c))
  have hz_nn : (0 : ℝ) ≤ ((c : ℝ) - q) / ((c : ℝ) - p) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hqc.le)) hcp_pos.le
  have hexp : (((c : ℝ) - p) / ((c : ℝ) - a)) * (((c : ℝ) - q) / ((c : ℝ) - p)) =
      ((c : ℝ) - q) / ((c : ℝ) - a) := by
    rw [div_mul_div_comm, mul_comm ((c : ℝ) - p) ((c : ℝ) - q)]
    exact mul_div_mul_right _ _ hcp_pos.ne'
  refine ⟨B₃, ⟨hu_all, s₃.fits, ?_⟩⟩
  rw [hDac_eq]
  have hstep : windowDet B₂ p c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - p)) ≤
      (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - p) / ((c : ℝ) - a))) ^
        (((c : ℝ) - q) / ((c : ℝ) - p)) :=
    Real.rpow_le_rpow hD₂_nn s₂.det_le hz_nn
  have hrhs : (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - p) / ((c : ℝ) - a))) ^
        (((c : ℝ) - q) / ((c : ℝ) - p)) =
      γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
        windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a)) := by
    rw [Real.mul_rpow hγ₁ (Real.rpow_nonneg hDc_nn _), ← Real.rpow_mul hDc_nn, hexp]
  calc windowDet B₃ q c (by omega) hcn
      ≤ γ₂ * windowDet B₃ p c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - p)) := s₃.det_le
    _ = γ₂ * windowDet B₂ p c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - p)) := by rw [hDpc_eq]
    _ ≤ γ₂ * (γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
          windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a))) :=
        mul_le_mul_of_nonneg_left (hstep.trans hrhs.le) hγ₂
    _ = γ₂ * γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
          windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a)) := by ring

/-- Bridge: a left split of `[0, n)` at `q = 1` with `γ ≤ a / b` yields a `HermiteShortVector`
(column `0` of `B'`). -/
theorem hermiteShortVector_of_interval_split_one {n a b bout : ℕ} {γ : ℝ}
    {B B' : Matrix (Fin n) (Fin n) ℤ} (hn : 1 ≤ n) (hfr : FullRank B)
    (hs : IntervalSplitLeftSpec n 0 n 1 (Nat.zero_le n) hn le_rfl γ bout B B')
    (hγ : γ ≤ (a : ℝ) / (b : ℝ)) :
    HermiteShortVector a b B (fun i => B' i ⟨0, hn⟩) := by
  let B₃ : Matrix (Fin n) (Fin 1) ℤ := prefixColsRect B' 1 hn
  have hsub : SublatticeOf B₃ B := by
    obtain ⟨U, _, rfl⟩ := hs.unimod
    refine ⟨Matrix.of fun i _ => U i ⟨0, hn⟩, ?_⟩
    ext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [B₃, prefixColsRect, Matrix.of_apply, Matrix.mul_apply]
    rfl
  have hfr₃ : FullRank B₃ := fullRank_prefixColsRect B' (hs.unimod.fullRank hfr) hn
  have hdet_eq : sublatticeDet B₃ = windowDet B' 0 1 (Nat.zero_le n) hn := by
    rw [windowDet_zero]; rfl
  have hfull : windowDet B' 0 n (Nat.zero_le n) le_rfl = |(B.det : ℝ)| := by
    rw [windowDet_full]
    exact_mod_cast hs.unimod.det_abs_eq
  have hb : sublatticeDet B₃ ≤ ((a : ℝ) / (b : ℝ)) * |(B.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
    have hd := hs.det_le
    rw [← hdet_eq, hfull] at hd
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_div] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hγ (Real.rpow_nonneg (abs_nonneg _) _))
  exact hermiteShortVector_of_rankOne B B₃ hsub hfr₃ hb

/-- **Mordell two-step bound** (`2 < n`):
If a dual-short vector step produces `D_{n-1, n} ≥ γ_n^(-1/2) * D^{1/n}` (equivalently
`D_{0, n-1} ≤ √γ_n * D^{(n-1)/n}`), and an `(n-1)`-dimensional SVP step on `[0, n - 1)`
produces `D_{0, 1} ≤ √γ_{n-1} * D_{0, n-1}^{1/(n-1)}`, then composing them via
`compose_left_primal` yields `D_{0, 1} ≤ √γ_{n-1} * (√γ_n)^{1/(n-1)} * D^{1/n}`. -/
theorem mordell_two_step {n : ℕ} {γ_n γ_prev : ℝ} {b₁ b₂ b₃ : ℕ}
    (hn : 2 < n) (hγn : 0 < γ_n)
    (hDual : ∀ B : Matrix (Fin n) (Fin n) ℤ, FullRank B → EntriesFit b₁ B →
      ∃ B₂ : Matrix (Fin n) (Fin n) ℤ, UnimodularOnWindow B B₂ 0 n ∧ EntriesFit b₂ B₂ ∧
        (Real.sqrt γ_n)⁻¹ * (windowDet B₂ 0 n (Nat.zero_le n) le_rfl) ^ ((1 : ℝ) / n) ≤
          windowDet B₂ (n - 1) n (by omega) le_rfl)
    (hSVP : IntervalSplitLeftAlgo n 0 (n - 1) 1 (Nat.zero_le n) (by omega) (by omega)
      (Real.sqrt γ_prev) b₂ b₃) :
    IntervalSplitLeftAlgo n 0 n 1 (Nat.zero_le n) (by omega) le_rfl
      (Real.sqrt γ_prev * (Real.sqrt γ_n) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))) b₁ b₃ := by
  have hA₁ : IntervalSplitLeftAlgo n 0 n (n - 1) (Nat.zero_le n) (by omega) le_rfl
      (Real.sqrt γ_n) b₁ b₂ := by
    intro B hfr hfit
    obtain ⟨B₂, hu, hf, hr⟩ := hDual B hfr hfit
    have hfr₂ := hu.fullRank hfr
    have hexp : (((n : ℝ) - ((n - 1 : ℕ) : ℝ)) / ((n : ℝ) - (0 : ℕ))) = (1 : ℝ) / n := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast, Nat.cast_zero, sub_zero]
      ring
    rw [← hexp] at hr
    exact ⟨B₂, ⟨hu, hf, leftDet_le_of_rightDet_ge hfr₂ (by omega) (Nat.zero_le n) (by omega) le_rfl
      (Real.sqrt_pos.mpr hγn) hr⟩⟩
  have hres := compose_left_primal (a := 0) (q := 1) (p := n - 1) (c := n)
    (by omega) (by omega) (by omega) le_rfl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hA₁ hSVP
  simpa only [Nat.cast_one, Nat.cast_zero, sub_zero] using hres

/-! ## 4. Canonical Rectangular Dual Basis (`det(L*) = det(L)⁻¹`) -/

/-- Canonical dual basis `B* = B * (Bᵀ * B)⁻¹` over `ℝ` for a full-rank rectangular `n × k` basis. -/
noncomputable def dualBasisR {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) : Matrix (Fin n) (Fin k) ℝ :=
  (B.map (Int.cast : ℤ → ℝ)) * (((Bᵀ * B).map (Int.cast : ℤ → ℝ))⁻¹)

private theorem gramR_isUnit_det {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hfr : FullRank B) :
    IsUnit ((Bᵀ * B).map (Int.cast : ℤ → ℝ)).det := by
  have hmap : ((Bᵀ * B).map (Int.cast : ℤ → ℝ)).det = (((Bᵀ * B).det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det (Bᵀ * B)).symm
  rw [hmap]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hfr.ne')

/-- Biorthogonality: `Bᵀ * B* = I_k`. -/
theorem transpose_mul_dualBasisR {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hfr : FullRank B) :
    (B.map (Int.cast : ℤ → ℝ))ᵀ * dualBasisR B = 1 := by
  unfold dualBasisR
  have hgram : (B.map (Int.cast : ℤ → ℝ))ᵀ * (B.map (Int.cast : ℤ → ℝ)) =
      (Bᵀ * B).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Matrix.mul_assoc, hgram]
  exact Matrix.mul_nonsing_inv _ (gramR_isUnit_det B hfr)

/-- Dual Gram matrix: `(B*)ᵀ * B* = (Bᵀ * B)⁻¹`. -/
theorem dualBasisR_gram {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hfr : FullRank B) :
    (dualBasisR B)ᵀ * dualBasisR B = ((Bᵀ * B).map (Int.cast : ℤ → ℝ))⁻¹ := by
  unfold dualBasisR
  set G : Matrix (Fin k) (Fin k) ℝ := (Bᵀ * B).map (Int.cast : ℤ → ℝ)
  have hsymm : Gᵀ = G := by
    ext i j
    simp [G, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hinv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  have hgram : (B.map (Int.cast : ℤ → ℝ))ᵀ * (B.map (Int.cast : ℤ → ℝ)) = G := by
    ext i j
    simp [G, Matrix.mul_apply, Matrix.transpose_apply]
  calc (B.map (Int.cast : ℤ → ℝ) * G⁻¹)ᵀ * (B.map (Int.cast : ℤ → ℝ) * G⁻¹)
      = (G⁻¹)ᵀ * ((B.map (Int.cast : ℤ → ℝ))ᵀ * (B.map (Int.cast : ℤ → ℝ))) * G⁻¹ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = G⁻¹ * G * G⁻¹ := by rw [hinv_symm, hgram]
    _ = G⁻¹ := by rw [Matrix.nonsing_inv_mul _ (gramR_isUnit_det B hfr), Matrix.one_mul]

/-- Fundamental duality determinant identity: **`det(L*) = det(L)⁻¹`**. -/
theorem dualBasisR_det {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℤ) (hfr : FullRank B) :
    Real.sqrt ((dualBasisR B)ᵀ * dualBasisR B).det = (sublatticeDet B)⁻¹ := by
  rw [dualBasisR_gram B hfr, Matrix.det_nonsing_inv]
  have hmap : ((Bᵀ * B).map (Int.cast : ℤ → ℝ)).det = (((Bᵀ * B).det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det (Bᵀ * B)).symm
  rw [hmap, Ring.inverse_eq_inv', Real.sqrt_inv]
  rfl

/-! ## 5. RV64IM Composition Wrappers (Shared Scratch, Additive Cycles) -/

/-- RV64IM sequential wrapper for `compose_left_primal`: cycles add (`W₁ + W_glue + W₂`)
and scratch is reused (`max S₁ S₂`). -/
theorem compose_rv64_left_primal {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    {n a q p c : ℕ} {γ₁ γ₂ : ℝ} {b₁ b₂ b₃ : ℕ}
    (haq : a < q) (hqp : q < p) (hpc : p < c) (hcn : c ≤ n)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (A₁ : Rv64Subroutine image regions (Matrix (Fin n) (Fin n) ℤ) (Matrix (Fin n) (Fin n) ℤ))
    (A₂ : Rv64Subroutine image regions (Matrix (Fin n) (Fin n) ℤ) (Matrix (Fin n) (Fin n) ℤ))
    (G : Rv64Glue A₁ A₂)
    (hbase : A₂.scratchBase = A₁.scratchBase) (hGS : G.S ≤ max A₁.S A₂.S)
    (mid : Set ℕ) (hmid₁ : A₁.out ⊆ mid) (hmidg : G.out ⊆ mid)
    (h₁ : ∀ B B₂, A₁.spec B B₂ →
      IntervalSplitLeftSpec n a c p (by omega) (by omega) hcn γ₁ b₂ B B₂)
    (h₂ : ∀ B₂ B₃, A₂.spec B₂ B₃ →
      IntervalSplitLeftSpec n a p q (by omega) (by omega) (by omega) γ₂ b₃ B₂ B₃) :
    let comp := compose_rv64_subroutines A₁ A₂ G hbase hGS mid hmid₁ hmidg
    comp.W = A₁.W + G.W + A₂.W ∧ comp.S = max A₁.S A₂.S ∧
    (∀ B B₃, FullRank B → EntriesFit b₁ B → comp.spec B B₃ →
      IntervalSplitLeftSpec n a c q (by omega) (by omega) hcn
        (γ₂ * γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a))) b₃ B B₃) := by
  refine ⟨rfl, rfl, ?_⟩
  intro B B₃ hfr _ ⟨B₂, sp₁, sp₂⟩
  have s₂ := h₁ B B₂ sp₁
  have s₃ := h₂ B₂ B₃ sp₂
  have hfr₂ : FullRank B₂ := s₂.unimod.fullRank hfr
  have hu₃_ac : UnimodularOnWindow B₂ B₃ a c := s₃.unimod.mono le_rfl (by omega)
  have hu_all : UnimodularOnWindow B B₃ a c := s₂.unimod.trans hu₃_ac
  have hDap_eq : windowDet B₃ a p (by omega) (by omega) =
      windowDet B₂ a p (by omega) (by omega) := s₃.unimod.windowDet_eq (by omega) (by omega)
  have hDac_eq : windowDet B₃ a c (by omega) hcn =
      windowDet B₂ a c (by omega) hcn := hu₃_ac.windowDet_eq (by omega) hcn
  have hD₂_nn : 0 ≤ windowDet B₂ a p (by omega) (by omega) := windowDet_nonneg _ _ _ _ _
  have hDc_nn : 0 ≤ windowDet B₂ a c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hpa_pos : (0 : ℝ) < (p : ℝ) - a := sub_pos.mpr (by exact_mod_cast (by omega : a < p))
  have hz_nn : (0 : ℝ) ≤ ((q : ℝ) - a) / ((p : ℝ) - a) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast haq.le)) hpa_pos.le
  have hexp : (((p : ℝ) - a) / ((c : ℝ) - a)) * (((q : ℝ) - a) / ((p : ℝ) - a)) =
      ((q : ℝ) - a) / ((c : ℝ) - a) := by
    rw [div_mul_div_comm, mul_comm ((p : ℝ) - a) ((q : ℝ) - a)]
    exact mul_div_mul_right _ _ hpa_pos.ne'
  refine ⟨hu_all, s₃.fits, ?_⟩
  rw [hDac_eq]
  have hstep := Real.rpow_le_rpow hD₂_nn s₂.det_le hz_nn
  have hrhs : (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((p : ℝ) - a) / ((c : ℝ) - a))) ^
        (((q : ℝ) - a) / ((p : ℝ) - a)) =
      γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
        windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a)) := by
    rw [Real.mul_rpow hγ₁ (Real.rpow_nonneg hDc_nn _), ← Real.rpow_mul hDc_nn, hexp]
  calc windowDet B₃ a q (by omega) (by omega)
      ≤ γ₂ * windowDet B₃ a p (by omega) (by omega) ^ (((q : ℝ) - a) / ((p : ℝ) - a)) := s₃.det_le
    _ = γ₂ * windowDet B₂ a p (by omega) (by omega) ^ (((q : ℝ) - a) / ((p : ℝ) - a)) := by rw [hDap_eq]
    _ ≤ γ₂ * (γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
          windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a))) :=
        mul_le_mul_of_nonneg_left (hstep.trans hrhs.le) hγ₂
    _ = γ₂ * γ₁ ^ (((q : ℝ) - a) / ((p : ℝ) - a)) *
          windowDet B₂ a c (by omega) hcn ^ (((q : ℝ) - a) / ((c : ℝ) - a)) := by ring

/-- RV64IM sequential wrapper for `compose_right_dual`: cycles add (`W₁ + W_glue + W₂`)
and scratch is reused (`max S₁ S₂`). -/
theorem compose_rv64_right_dual {image : Riscv.Image} {regions : Riscv.MemoryRegions}
    {n a p q c : ℕ} {γ₁ γ₂ : ℝ} {b₁ b₂ b₃ : ℕ}
    (hap : a < p) (hpq : p < q) (hqc : q < c) (hcn : c ≤ n)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (A₁ : Rv64Subroutine image regions (Matrix (Fin n) (Fin n) ℤ) (Matrix (Fin n) (Fin n) ℤ))
    (A₂ : Rv64Subroutine image regions (Matrix (Fin n) (Fin n) ℤ) (Matrix (Fin n) (Fin n) ℤ))
    (G : Rv64Glue A₁ A₂)
    (hbase : A₂.scratchBase = A₁.scratchBase) (hGS : G.S ≤ max A₁.S A₂.S)
    (mid : Set ℕ) (hmid₁ : A₁.out ⊆ mid) (hmidg : G.out ⊆ mid)
    (h₁ : ∀ B B₂, A₁.spec B B₂ →
      IntervalSplitRightSpec n a c p (by omega) (by omega) hcn γ₁ b₂ B B₂)
    (h₂ : ∀ B₂ B₃, A₂.spec B₂ B₃ →
      IntervalSplitRightSpec n p c q (by omega) (by omega) hcn γ₂ b₃ B₂ B₃) :
    let comp := compose_rv64_subroutines A₁ A₂ G hbase hGS mid hmid₁ hmidg
    comp.W = A₁.W + G.W + A₂.W ∧ comp.S = max A₁.S A₂.S ∧
    (∀ B B₃, FullRank B → EntriesFit b₁ B → comp.spec B B₃ →
      IntervalSplitRightSpec n a c q (by omega) (by omega) hcn
        (γ₂ * γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p))) b₃ B B₃) := by
  refine ⟨rfl, rfl, ?_⟩
  intro B B₃ hfr _ ⟨B₂, sp₁, sp₂⟩
  have s₂ := h₁ B B₂ sp₁
  have s₃ := h₂ B₂ B₃ sp₂
  have hfr₂ : FullRank B₂ := s₂.unimod.fullRank hfr
  have hu₃_ac : UnimodularOnWindow B₂ B₃ a c := s₃.unimod.mono (by omega) le_rfl
  have hu_all : UnimodularOnWindow B B₃ a c := s₂.unimod.trans hu₃_ac
  have hDpc_eq : windowDet B₃ p c (by omega) hcn =
      windowDet B₂ p c (by omega) hcn := s₃.unimod.windowDet_eq (by omega) hcn
  have hDac_eq : windowDet B₃ a c (by omega) hcn =
      windowDet B₂ a c (by omega) hcn := hu₃_ac.windowDet_eq (by omega) hcn
  have hD₂_nn : 0 ≤ windowDet B₂ p c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hDc_nn : 0 ≤ windowDet B₂ a c (by omega) hcn := windowDet_nonneg _ _ _ _ _
  have hcp_pos : (0 : ℝ) < (c : ℝ) - p := sub_pos.mpr (by exact_mod_cast (by omega : p < c))
  have hz_nn : (0 : ℝ) ≤ ((c : ℝ) - q) / ((c : ℝ) - p) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hqc.le)) hcp_pos.le
  have hexp : (((c : ℝ) - p) / ((c : ℝ) - a)) * (((c : ℝ) - q) / ((c : ℝ) - p)) =
      ((c : ℝ) - q) / ((c : ℝ) - a) := by
    rw [div_mul_div_comm, mul_comm ((c : ℝ) - p) ((c : ℝ) - q)]
    exact mul_div_mul_right _ _ hcp_pos.ne'
  refine ⟨hu_all, s₃.fits, ?_⟩
  rw [hDac_eq]
  have hstep := Real.rpow_le_rpow hD₂_nn s₂.det_le hz_nn
  have hrhs : (γ₁ * windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - p) / ((c : ℝ) - a))) ^
        (((c : ℝ) - q) / ((c : ℝ) - p)) =
      γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
        windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a)) := by
    rw [Real.mul_rpow hγ₁ (Real.rpow_nonneg hDc_nn _), ← Real.rpow_mul hDc_nn, hexp]
  calc windowDet B₃ q c (by omega) hcn
      ≤ γ₂ * windowDet B₃ p c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - p)) := s₃.det_le
    _ = γ₂ * windowDet B₂ p c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - p)) := by rw [hDpc_eq]
    _ ≤ γ₂ * (γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
          windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a))) :=
        mul_le_mul_of_nonneg_left (hstep.trans hrhs.le) hγ₂
    _ = γ₂ * γ₁ ^ (((c : ℝ) - q) / ((c : ℝ) - p)) *
          windowDet B₂ a c (by omega) hcn ^ (((c : ℝ) - q) / ((c : ℝ) - a)) := by ring

end HermiteSVP.Compose
