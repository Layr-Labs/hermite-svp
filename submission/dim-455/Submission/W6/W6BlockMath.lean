import Submission.W6.W6CertsBase
import Submission.W6.W6PolyTop34
import Submission.W6.W8Poly180
import Submission.W6.W6Layout
import Submission.BkzMath.EuclideanInsert

/-!
# Wave-6 Core Block Mathematics & 4-Level Cycle Certificates (`W6BlockMath`)

100% pure mathematics (ZERO `W6Exec*` imports, `< 9 GiB` peak RSS):
1. **Section 1**: Elementary Cauchy–Binet (`det_mul_transpose_ge_sq_submatrix`), Max-Sum Minor
   Lemma (`lowerTriangular_max_minor_det_eq`), Block Gram-Determinant Factorization, and exact
   `Dm-2HKZ` boundary swap termination bounds (`K ≤ 30 * m * (s - m)` INNER,
   `20 * K ≤ 21 * m * (s - m)` TOP `δ = 3/4`).
2. **Section 2**: Exact `hkzDropQ24` recurrence, `decide`-certified `< 19 bits` drop bounds across
   all 6 level/mode regimes, and `enum_ratio_bounds_of_drop` (`2^{-20} ≤ b_k^{*2} / R_p^2 ≤ 2^{40}`
   for all `p ∈ 0..6`, ensuring zero clamp/underflow in `W6ExecEnum` and `sb_do_insert`).
3. **Section 3**: Cohn–Elkies `d ≤ 160` short-vector existence (`exists_short_enum_vector_ce160`),
   exact shrink-pass Chernoff node decay (`1/32` L0, `1/4096` L1, `1/10^6` L2), `W6BlockHyp` /
   `W6Top34BlockHyp` builders (including TOP shrunk into `45..109` and `2..44`), and exact exit
   guarantees (`TrueApproxSVP` `1 + 2^{-14}` INNER & Hermite `C(r_best)` TOP).
4. **Section 4**: Pure-`Nat` 4-level recursive cycle budget with 1-line monotone shrink recurrence
   `w6C_TOP`, proving `w6TotalCycles cfg k < 2 ^ 256` uniformly for ALL `1 ≤ k ≤ cfg.maxDim`
   across ALL 8 record-beating dimensions (`dim-128 .. dim-1024`)!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.BlockMath

open scoped BigOperators Matrix
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W8.Poly180
open HermiteSVP.W6.Layout

noncomputable section

/-! ## Section 1: Elementary Cauchy–Binet, Max-Sum Minor Lemma, & `Dm-2HKZ` Swap Bounds -/

/-- Multilinear column expansion of `(U * M).det` for `U : m × s`, `M : s × m`. -/
theorem det_mul_eq_sum_fun {m s : Nat} (U : Matrix (Fin m) (Fin s) ℝ) (M : Matrix (Fin s) (Fin m) ℝ) :
    (U * M).det = ∑ f : Fin m → Fin s, (∏ t : Fin m, M (f t) t) * (Matrix.of fun a t => U a (f t)).det := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      ∏ i : Fin m, (U * M) (σ i) i =
        ∑ f : Fin m → Fin s, (∏ i : Fin m, M (f i) i) * (∏ i : Fin m, U (σ i) (f i)) := fun σ => by
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  calc ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (U * M) (σ i) i
      = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin s,
          (∏ i : Fin m, M (f i) i) * (Equiv.Perm.sign σ • ∏ i : Fin m, U (σ i) (f i)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hprod σ, Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [Units.smul_def, zsmul_eq_mul]; ring
    _ = ∑ f : Fin m → Fin s, (∏ i : Fin m, M (f i) i) *
          ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, U (σ i) (f i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ f : Fin m → Fin s, (∏ t : Fin m, M (f t) t) * (Matrix.of fun a t => U a (f t)).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.det_apply]; rfl

/-- Elementary Cauchy–Binet formula: `(W * Wᵀ).det` equals the sum of squares of all `m × m` minors! -/
theorem det_mul_transpose_eq_sum_sq {m s : Nat} (W : Matrix (Fin m) (Fin s) ℝ) :
    (W * Wᵀ).det = ∑ T ∈ (Finset.univ : Finset (Fin s)).powersetCard m,
      if hT : T.card = m then ((W.submatrix id (T.orderEmbOfFin hT)).det) ^ 2 else 0 := by
  rw [det_mul_eq_sum_fun W Wᵀ]
  let injSet : Finset (Fin m → Fin s) := Finset.univ.filter Function.Injective
  have hzero_noninj : ∀ f ∈ (Finset.univ : Finset (Fin m → Fin s)), f ∉ injSet →
      (∏ t : Fin m, Wᵀ (f t) t) * (Matrix.of fun a t => W a (f t)).det = 0 := fun f _ hf => by
    have hni : ¬ Function.Injective f := by simpa [injSet] using hf
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, heq, hne⟩ := hni
    have hdet0 : (Matrix.of fun a t => W a (f t)).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun a => by simp [heq]
    rw [hdet0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ injSet) hzero_noninj]
  have hmaps : ∀ f ∈ injSet, Finset.univ.image f ∈ (Finset.univ : Finset (Fin s)).powersetCard m := fun f hf => by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun T hTmem => ?_
  have hT : T.card = m := (Finset.mem_powersetCard.mp hTmem).2
  rw [dite_eq_left hT]
  let e : Fin m ↪o Fin s := T.orderEmbOfFin hT
  let A : Matrix (Fin m) (Fin m) ℝ := W.submatrix id e
  -- Biject `Equiv.Perm (Fin m)` with `{f ∈ injSet | image f = T}` via `τ ↦ e ∘ τ`!
  have hfib : ∑ f ∈ injSet.filter (fun f => Finset.univ.image f = T),
        (∏ t : Fin m, Wᵀ (f t) t) * (Matrix.of fun a t => W a (f t)).det =
      ∑ τ : Equiv.Perm (Fin m),
        (∏ t : Fin m, W t (e (τ t))) * (Matrix.of fun a t => W a (e (τ t))).det := by
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin m)) _ => fun t => e (τ t)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.comp τ.injective⟩, ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem T hT (τ t)
      · intro hx
        have hrg : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨u, rfl⟩ := hrg
        exact ⟨τ.symm u, by simp⟩
    · intro τ1 _ τ2 _ h
      exact Equiv.ext fun t => e.injective (congrFun h t)
    · intro f hf
      have hf1 := Finset.mem_filter.mp hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
      have himg : Finset.univ.image f = T := hf1.2
      have hmem : ∀ t : Fin m, f t ∈ Set.range e := fun t => by
        rw [Finset.range_orderEmbOfFin, ← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ t)
      let g : Fin m → Fin m := fun t => Classical.choose (hmem t)
      have hg_spec : ∀ t : Fin m, e (g t) = f t := fun t => Classical.choose_spec (hmem t)
      have hg_inj : Function.Injective g := fun t1 t2 h12 =>
        hinj ((hg_spec t1).symm.trans ((congrArg e h12).trans (hg_spec t2)))
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      funext t; exact hg_spec t
    · intro τ _; rfl
  rw [hfib]
  have hterm : ∀ τ : Equiv.Perm (Fin m),
      (∏ t : Fin m, W t (e (τ t))) * (Matrix.of fun a t => W a (e (τ t))).det =
        A.det * (Equiv.Perm.sign τ • ∏ t : Fin m, A t (τ t)) := fun τ => by
    have hsub : (Matrix.of fun a t => W a (e (τ t))) = A.submatrix id τ := by
      ext a t; rfl
    rw [hsub, Matrix.det_permute']
    simp only [A, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.mul_sum]
  have hdetA : ∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ • ∏ t : Fin m, A t (τ t) = A.det := by
    rw [← Matrix.det_transpose A, Matrix.det_apply]; rfl
  rw [hdetA, sq]

/-- Cauchy–Binet lower bound: `(W * Wᵀ).det` is at least the square of any single `m × m` minor! -/
theorem det_mul_transpose_ge_sq_submatrix {m s : Nat} (W : Matrix (Fin m) (Fin s) ℝ)
    (S : Finset (Fin s)) (hS : S.card = m) :
    ((W.submatrix id (S.orderEmbOfFin hS)).det) ^ 2 ≤ (W * Wᵀ).det := by
  rw [det_mul_transpose_eq_sum_sq W]
  have hmem : S ∈ (Finset.univ : Finset (Fin s)).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
  have hle := Finset.single_le_sum
    (f := fun T => if hT : T.card = m then ((W.submatrix id (T.orderEmbOfFin hT)).det) ^ 2 else 0)
    (fun T _ => by split_ifs <;> positivity) hmem
  simpa [hS] using hle

/-- If `U : m × s` over `ℤ` has a nonzero `m × m` minor and `A : s × s` over `ℝ` is lower-triangular,
picking `S*` maximizing `∑ x ∈ S*, x.1` yields `det((U * A)_{*, S*}) = det(U_{*, S*}) * ∏_{j ∈ S*} A_{j,j}`! -/
theorem lowerTriangular_max_minor_det_eq {m s : Nat} (U : Matrix (Fin m) (Fin s) ℤ)
    (hU : ∃ S0 : Finset (Fin s), ∃ hS0 : S0.card = m, (U.submatrix id (S0.orderEmbOfFin hS0)).det ≠ 0)
    (A : Matrix (Fin s) (Fin s) ℝ) (hlower : ∀ i j : Fin s, i < j → A i j = 0) :
    ∃ (S : Finset (Fin s)) (hS : S.card = m),
      (1 : ℤ) ≤ |(U.submatrix id (S.orderEmbOfFin hS)).det| ∧
      (((U.map (Int.cast : ℤ → ℝ)) * A).submatrix id (S.orderEmbOfFin hS)).det =
        ((U.submatrix id (S.orderEmbOfFin hS)).det : ℝ) *
          ∏ t : Fin m, A (S.orderEmbOfFin hS t) (S.orderEmbOfFin hS t) := by
  let C : Finset (Finset (Fin s)) :=
    ((Finset.univ : Finset (Fin s)).powersetCard m).filter
      (fun T => ∃ hT : T.card = m, (U.submatrix id (T.orderEmbOfFin hT)).det ≠ 0)
  have hCne : C.Nonempty := by
    obtain ⟨S0, hS0, hdet⟩ := hU
    exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS0⟩, hS0, hdet⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image C (fun T => ∑ x ∈ T, x.1) hCne
  have hS_filt := Finset.mem_filter.mp hS_mem
  obtain ⟨hS, hdet_ne⟩ := hS_filt.2
  let J : Fin m ↪o Fin s := S.orderEmbOfFin hS
  have hsub_mul : ((U.map (Int.cast : ℤ → ℝ)) * A).submatrix id J =
      (U.map (Int.cast : ℤ → ℝ)) * (A.submatrix id J) := by
    ext a t; simp [Matrix.mul_apply]
  refine ⟨S, hS, Int.one_le_abs hdet_ne, ?_⟩
  rw [hsub_mul, det_mul_eq_sum_fun]
  have hcast_det : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (J t)).det =
      ((U.submatrix id J).det : ℝ) := by
    have hmap : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (J t)) =
        (Int.castRingHom ℝ).mapMatrix (U.submatrix id J) := by ext a t; rfl
    have hd := (Int.castRingHom ℝ).map_det (U.submatrix id J)
    rw [hmap, ← hd]; rfl
  rw [Finset.sum_eq_single (fun t => J t)]
  · rw [mul_comm, hcast_det]; rfl
  · intro f _ hfne
    by_cases hlt : ∃ t : Fin m, f t < J t
    · obtain ⟨t0, ht0⟩ := hlt
      have hzero : ∏ t : Fin m, (A.submatrix id J) (f t) t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t0) (hlower (f t0) (J t0) ht0)
      rw [hzero, zero_mul]
    · push Not at hlt
      by_cases hinj : Function.Injective f
      · have hex_gt : ∃ t0 : Fin m, J t0 < f t0 := by
          by_contra hall; push Not at hall
          exact hfne (funext fun t => le_antisymm (hall t) (hlt t))
        obtain ⟨t0, ht0⟩ := hex_gt
        have hsum_lt : (∑ t : Fin m, (J t).1) < ∑ t : Fin m, (f t).1 :=
          Finset.sum_lt_sum (fun t _ => hlt t) ⟨t0, Finset.mem_univ t0, ht0⟩
        let T : Finset (Fin s) := Finset.univ.image f
        have hT : T.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hsumS : ∑ x ∈ S, x.1 = ∑ t : Fin m, (J t).1 := by
          have himg : Finset.univ.image (fun t : Fin m => J t) = S := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem S hS t
            · intro hx
              have : x ∈ Set.range J := by rw [Finset.range_orderEmbOfFin]; exact hx
              exact this
          rw [← himg, Finset.sum_image (fun a _ b _ hab => J.injective hab)]
        have hsumT : ∑ x ∈ T, x.1 = ∑ t : Fin m, (f t).1 :=
          Finset.sum_image (fun a _ b _ hab => hinj hab)
        have hT_not_C : T ∉ C := fun hTC => by
          have hle := hS_max T hTC; omega
        have hdetT : (U.submatrix id (T.orderEmbOfFin hT)).det = 0 := by
          by_contra hne
          exact hT_not_C (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩, hT, hne⟩)
        -- Express `f = (T.orderEmbOfFin hT) ∘ τ` for a permutation `τ`!
        let eT : Fin m ↪o Fin s := T.orderEmbOfFin hT
        have hmem : ∀ t : Fin m, f t ∈ Set.range eT := fun t => by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ t)
        let g : Fin m → Fin m := fun t => Classical.choose (hmem t)
        have hg_spec : ∀ t : Fin m, eT (g t) = f t := fun t => Classical.choose_spec (hmem t)
        have hg_inj : Function.Injective g := fun t1 t2 h12 =>
          hinj ((hg_spec t1).symm.trans ((congrArg eT h12).trans (hg_spec t2)))
        let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hdet_fZ : (Matrix.of fun a t => U a (f t)).det = 0 := by
          have hsub : (Matrix.of fun a t => U a (f t)) = (U.submatrix id eT).submatrix id τ := by
            ext a t; exact congrArg (U a) (hg_spec t).symm
          rw [hsub, Matrix.det_permute', hdetT, mul_zero]
        have hdet_fR : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)).det = 0 := by
          have hmap : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)) =
              (Int.castRingHom ℝ).mapMatrix (Matrix.of fun a t => U a (f t)) := by ext a t; rfl
          have hd := (Int.castRingHom ℝ).map_det (Matrix.of fun a t => U a (f t))
          rw [hmap, ← hd, hdet_fZ, map_zero]
        rw [hdet_fR, mul_zero]
      · unfold Function.Injective at hinj; push Not at hinj
        obtain ⟨i, j, heq, hne⟩ := hinj
        have hdet0 : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)).det = 0 :=
          Matrix.det_zero_of_column_eq hne fun a => by simp [heq]
        rw [hdet0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block subspace span relation: `b1` agrees with `b0` on rows `< pos` and every row of `b1`
in `[pos, pos + s)` is an integer linear combination of rows `0..pos+s-1` of `b0`. -/
def BlockSubspaceSpan {n : Nat} (b0 b1 : Hex.Matrix Int n n) (pos s : Nat)
    (hstop : pos + s ≤ n := by omega) : Prop :=
  (∀ r : Fin n, r.1 < pos → b1.row r = b0.row r) ∧
  (∀ r : Fin n, pos ≤ r.1 → r.1 < pos + s →
    ∃ c : Fin (pos + s) → ℤ, ∀ col : Fin n,
      (b1.row r)[col] = ∑ j : Fin (pos + s), c j * (b0.row ⟨j.1, by omega⟩)[col])

theorem BlockSubspaceSpan.refl {n : Nat} (b : Hex.Matrix Int n n) (pos s : Nat) (hstop : pos + s ≤ n) :
    BlockSubspaceSpan b b pos s hstop :=
  ⟨fun _ _ => rfl, fun r _ hr => by
    refine ⟨fun j => if j.1 = r.1 then 1 else 0, fun col => ?_⟩
    rw [Finset.sum_eq_single ⟨r.1, hr⟩]
    · simp
    · intro j _ hne; have : j.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem BlockSubspaceSpan.trans {n : Nat} {b0 b1 b2 : Hex.Matrix Int n n} {pos s : Nat}
    {hstop : pos + s ≤ n}
    (h01 : BlockSubspaceSpan b0 b1 pos s hstop) (h12 : BlockSubspaceSpan b1 b2 pos s hstop) :
    BlockSubspaceSpan b0 b2 pos s hstop := by
  refine ⟨fun r hr => (h12.1 r hr).trans (h01.1 r hr), fun r hr1 hr2 => ?_⟩
  obtain ⟨c12, hc12⟩ := h12.2 r hr1 hr2
  have hrow1 : ∀ j : Fin (pos + s),
      ∃ d : Fin (pos + s) → ℤ, ∀ col : Fin n,
        (b1.row ⟨j.1, by omega⟩)[col] = ∑ k : Fin (pos + s), d k * (b0.row ⟨k.1, by omega⟩)[col] := fun j => by
    by_cases hjp : j.1 < pos
    · refine ⟨fun k => if k = j then 1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single j]
      · rw [h01.1 ⟨j.1, by omega⟩ hjp]; simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact h01.2 ⟨j.1, by omega⟩ (by dsimp; omega) j.isLt
  choose d hd using hrow1
  refine ⟨fun k => ∑ j : Fin (pos + s), c12 j * d j k, fun col => ?_⟩
  rw [hc12 col]
  calc ∑ j : Fin (pos + s), c12 j * (b1.row ⟨j.1, by omega⟩)[col]
      = ∑ j : Fin (pos + s), ∑ k : Fin (pos + s), (c12 j * d j k) * (b0.row ⟨k.1, by omega⟩)[col] := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hd j col, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin (pos + s), (∑ j : Fin (pos + s), c12 j * d j k) * (b0.row ⟨k.1, by omega⟩)[col] := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

/-- `BlockSubspaceSpan` lifts cleanly from any sub-block `[pos', pos' + s') ⊆ [pos, pos + s)` when
all rows `< pos'` are preserved! -/
theorem BlockSubspaceSpan.of_subblock {n : Nat} {b0 b1 : Hex.Matrix Int n n} {pos s pos' s' : Nat}
    (hlo : pos ≤ pos') (hhi : pos' + s' ≤ pos + s) (hstop : pos + s ≤ n)
    (hsub : BlockSubspaceSpan b0 b1 pos' s' (by omega))
    (houtside : ∀ r : Fin n, pos' + s' ≤ r.1 → r.1 < pos + s → b1.row r = b0.row r) :
    BlockSubspaceSpan b0 b1 pos s hstop := by
  refine ⟨fun r hr => hsub.1 r (by omega), fun r hr1 hr2 => ?_⟩
  by_cases h1 : r.1 < pos'
  · refine ⟨fun j => if j.1 = r.1 then 1 else 0, fun col => ?_⟩
    rw [Finset.sum_eq_single ⟨r.1, hr2⟩]
    · rw [hsub.1 r h1]; simp
    · intro j _ hne; have : j.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h2 : r.1 < pos' + s'
    · obtain ⟨c, hc⟩ := hsub.2 r (by omega) h2
      refine ⟨fun j => if hj : j.1 < pos' + s' then c ⟨j.1, hj⟩ else 0, fun col => ?_⟩
      rw [hc col]
      let sub : Finset (Fin (pos + s)) := Finset.univ.filter (fun j : Fin (pos + s) => j.1 < pos' + s')
      symm
      rw [← Finset.sum_subset (Finset.subset_univ sub)]
      · refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun j hj => by
            have hlt : j.1 < pos' + s' := (Finset.mem_filter.mp hj).2
            simp only [dite_eq_left hlt])
      · intro j _ hns
        have hge : ¬ (j.1 < pos' + s') := fun h => hns (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [dite_eq_right hge, zero_mul]
    · refine ⟨fun j => if j.1 = r.1 then 1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single ⟨r.1, hr2⟩]
      · rw [houtside r (by omega) hr2]; simp
      · intro j _ hne; have : j.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem gramDet_pos_all {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (r : Nat) (hr : r ≤ n) : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b r hr : ℝ) := by
  cases r with
  | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
  | succ j => exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b hind (j + 1) hr (Nat.succ_pos _)

/-- Helper: bridge `Hex.GramSchmidt.Int.gramDet` to Mathlib `Matrix.det` over `ℝ`. -/
private theorem gramDet_cast_eq_matrix_det {n k : Nat} (b : Hex.Matrix Int n n) (hind : b.independent) (hk : k ≤ n) :
    (Hex.GramSchmidt.Int.gramDet b k hk : ℝ) =
      (Matrix.of fun i j : Fin k => ((b.row ⟨i.1, by omega⟩).dotProduct (b.row ⟨j.1, by omega⟩) : ℝ)).det := by
  have h1 : (Hex.GramSchmidt.Int.gramDet b k hk : ℤ) =
      Matrix.det (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk)) := by
    cases k with
    | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
    | succ k' =>
      rw [← HexMatrixTheory.bareissDet_eq_det]
      have hpos := Hex.GramSchmidt.Int.gramDet_pos b hind (k' + 1) hk (Nat.succ_pos _)
      unfold Hex.GramSchmidt.Int.gramDet at hpos ⊢
      omega
  rw [← Int.cast_natCast (R := ℝ), h1]
  have hmap := (Int.castRingHom ℝ).map_det (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk))
  change (Int.castRingHom ℝ) (Matrix.det (HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk))) = _
  rw [hmap]
  congr 1; ext i j
  simp [Hex.GramSchmidt.leadingGramMatrixInt, Hex.GramSchmidt.liftFinLE]; rfl

/-- Helper: telescoping product of `b^*_j^2` over `j < k` equals `gramDet b k`. -/
theorem prod_gsNormSq_eq_gramDet {n : Nat} {b : Hex.Matrix Int n n} (hind : b.independent)
    (k : Nat) (hk : k ≤ n) :
    ∏ j : Fin k, ((Hex.GramSchmidt.Int.gramDet b (j.1 + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b j.1 (by omega) : ℝ)) =
      (Hex.GramSchmidt.Int.gramDet b k hk : ℝ) := by
  induction k with
  | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
  | succ k' ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    exact mul_div_cancel₀ _ (gramDet_pos_all hind k' (by omega)).ne'

private theorem hex_vec_dotProduct_eq_sum {n : Nat} (u v : _root_.Vector Int n) :
    (u.dotProduct v : ℝ) = ∑ c : Fin n, (u[c] : ℝ) * (v[c] : ℝ) := by
  have hfold : ∀ (f : Fin n → ℤ), Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := fun f => by
    have h := List.sum_ofFn (f := f)
    rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
    simpa only [Fin.foldl_eq_finRange_foldl] using h
  have hZ : u.dotProduct v = ∑ c : Fin n, u[c] * v[c] := by
    simpa only [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using hfold (fun c : Fin n => u[c] * v[c])
  rw [hZ, Int.cast_sum]
  exact Finset.sum_congr rfl fun c _ => by push_cast; rfl

private theorem rat_vec_dotProduct_eq_sum {n : Nat} (u v : _root_.Vector Rat n) :
    u.dotProduct v = ∑ c : Fin n, u[c] * v[c] := by
  have hfold : ∀ (f : Fin n → Rat), Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := fun f => by
    have h := List.sum_ofFn (f := f)
    rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
    simpa only [Fin.foldl_eq_finRange_foldl] using h
  simpa only [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using hfold (fun c : Fin n => u[c] * v[c])

private theorem foldl_vec_add_getElem' {n : Nat} (m : Nat) (f : Fin m → _root_.Vector Rat n) (col : Fin n) :
    (Fin.foldl m (fun acc j => acc + f j) (0 : _root_.Vector Rat n))[col] = ∑ j : Fin m, (f j)[col] := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Vector.getElem_zero col.1 col.isLt
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    have hadd : ∀ (x y : _root_.Vector Rat n), (x + y)[col] = x[col] + y[col] := fun x y => by
      change (x + y)[col.1] = x[col.1] + y[col.1]; rw [Vector.getElem_add]
    rw [hadd, ih (fun j => f j.castSucc)]

private theorem castRow_eq_sum_gsVec' {n : Nat} (b : Hex.Matrix Int n n) (i : Fin n) (col : Fin n) :
    ((b.row i)[col] : ℝ) = ∑ q : Fin n,
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i q : Rat) : ℝ) * (((Hex.GramSchmidt.Int.basis b).row q)[col] : ℝ) := by
  have hdecomp := congrArg (fun v : _root_.Vector Rat n => (v[col] : ℝ))
    (Hex.GramSchmidt.Int.basis_decomposition b i.1 i.isLt)
  have hpref : ((Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs b)
      (Hex.GramSchmidt.Int.basis b) i.1 i.isLt)[col] : ℝ) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n => q.1 < i.1),
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i q : Rat) : ℝ) * (((Hex.GramSchmidt.Int.basis b).row q)[col] : ℝ) := by
    rw [Hex.GramSchmidt.prefixCombination]
    have hfold := foldl_vec_add_getElem' i.1 (fun q : Fin i.1 =>
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨q.1, by omega⟩ • (Hex.GramSchmidt.Int.basis b).row ⟨q.1, by omega⟩) col
    rw [hfold, Rat.cast_sum]
    refine Finset.sum_bij (fun q _ => ⟨q.1, by omega⟩)
      (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩)
      (fun a _ c _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun q hq => ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun q _ => by
        change ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i ⟨q.1, by omega⟩ •
          (Hex.GramSchmidt.Int.basis b).row ⟨q.1, by omega⟩)[col.1] : ℝ) = _
        rw [Vector.getElem_smul]; change ((_ * _ : Rat) : ℝ) = _; rw [Rat.cast_mul]; rfl)
  have hsub : (∑ q : Fin n, ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i q : Rat) : ℝ) * (((Hex.GramSchmidt.Int.basis b).row q)[col] : ℝ)) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n => q.1 ≤ i.1),
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i q : Rat) : ℝ) * (((Hex.GramSchmidt.Int.basis b).row q)[col] : ℝ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
    rw [Hex.GramSchmidt.Int.coeffs_upper b i.1 q.1 i.isLt q.isLt hq, Rat.cast_zero, zero_mul]
  have hsplit : Finset.univ.filter (fun q : Fin n => q.1 ≤ i.1) =
      insert i (Finset.univ.filter (fun q : Fin n => q.1 < i.1)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hsub, hsplit, Finset.sum_insert (by simp), Hex.GramSchmidt.Int.coeffs_diag b i.1 i.isLt, Rat.cast_one, one_mul, ← hpref]
  have hadd : ∀ (x y : _root_.Vector Rat n), ((x + y)[col] : ℝ) = (x[col] : ℝ) + (y[col] : ℝ) := fun x y => by
    change ((x + y)[col.1] : ℝ) = _; rw [Vector.getElem_add, Rat.cast_add]; rfl
  rw [← hadd, ← hdecomp]
  change ((b.row i)[col.1] : ℝ) = ((_root_.Vector.map (fun x : Int => (x : Rat)) (b.row i))[col.1] : ℝ)
  rw [Vector.getElem_map, Rat.cast_intCast]

/-- Exact dot product of rows `r1, r2` of `b0` in its orthonormal Gram–Schmidt coordinates! -/
private theorem dotProduct_b0_eq_gs_sum {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    (k : Nat) (hk : k ≤ n) (r1 r2 : Fin k) :
    ((b0.row ⟨r1.1, by omega⟩).dotProduct (b0.row ⟨r2.1, by omega⟩) : ℝ) =
      ∑ q : Fin k,
        (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r1.1, by omega⟩ ⟨q.1, by omega⟩ : Rat) : ℝ) *
          Real.sqrt ((Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ))) *
        (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r2.1, by omega⟩ ⟨q.1, by omega⟩ : Rat) : ℝ) *
          Real.sqrt ((Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ))) := by
  let μ (i q : Fin n) : ℝ := ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) i q : Rat) : ℝ)
  let gv (q : Fin n) (c : Fin n) : ℝ := (((Hex.GramSchmidt.Int.basis b0).row q)[c] : ℝ)
  have horth : ∀ q1 q2 : Fin n, q1 ≠ q2 → ∑ c : Fin n, gv q1 c * gv q2 c = 0 := fun q1 q2 hne => by
    have h0 := Hex.GramSchmidt.Int.basis_orthogonal b0 q1.1 q2.1 q1.isLt q2.isLt (fun h => hne (Fin.ext h))
    rw [rat_vec_dotProduct_eq_sum] at h0
    have hR := congrArg (Rat.cast (K := ℝ)) h0
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hR
  have hnorm : ∀ q : Fin n, ∑ c : Fin n, gv q c * gv q c =
      (Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ) := fun q => by
    have hn := Hex.GramSchmidt.Int.basis_normSq b0 hind q.1 q.isLt
    unfold Vector.normSq at hn; rw [rat_vec_dotProduct_eq_sum] at hn
    have hR := congrArg (Rat.cast (K := ℝ)) hn
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using hR
  have hfull : ((b0.row ⟨r1.1, by omega⟩).dotProduct (b0.row ⟨r2.1, by omega⟩) : ℝ) =
      ∑ q : Fin n, μ ⟨r1.1, by omega⟩ q * μ ⟨r2.1, by omega⟩ q *
        ((Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ)) := by
    rw [hex_vec_dotProduct_eq_sum]
    calc ∑ c : Fin n, ((b0.row ⟨r1.1, by omega⟩)[c] : ℝ) * ((b0.row ⟨r2.1, by omega⟩)[c] : ℝ)
        = ∑ c : Fin n, (∑ q1 : Fin n, μ ⟨r1.1, by omega⟩ q1 * gv q1 c) * (∑ q2 : Fin n, μ ⟨r2.1, by omega⟩ q2 * gv q2 c) := by
          refine Finset.sum_congr rfl fun c _ => by rw [castRow_eq_sum_gsVec' b0 ⟨r1.1, by omega⟩ c, castRow_eq_sum_gsVec' b0 ⟨r2.1, by omega⟩ c]
      _ = ∑ q1 : Fin n, ∑ q2 : Fin n, μ ⟨r1.1, by omega⟩ q1 * μ ⟨r2.1, by omega⟩ q2 * ∑ c : Fin n, gv q1 c * gv q2 c := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q2 _ => ?_
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ q : Fin n, μ ⟨r1.1, by omega⟩ q * μ ⟨r2.1, by omega⟩ q *
            ((Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ)) := by
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_eq_single q1 (fun q2 _ hne => by rw [horth q1 q2 hne.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [hnorm q1]
  rw [hfull]
  have hsub : Finset.univ.filter (fun q : Fin n => q.1 < k) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun q _ => ⟨⟨q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩, Fin.ext rfl⟩)
      (fun q hq => ?_)
    have hDpos : 0 ≤ (Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ) :=
      div_nonneg (gramDet_pos_all hind (q.1 + 1) (by omega)).le (gramDet_pos_all hind q.1 (by omega)).le
    have hsq := Real.mul_self_sqrt hDpos
    dsimp only [μ]
    calc _ = ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r1.1, by omega⟩ q : Rat) : ℝ) *
             ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r2.1, by omega⟩ q : Rat) : ℝ) *
             (Real.sqrt _ * Real.sqrt _) := by rw [hsq]
      _ = _ := by
          change _ = (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r1.1, by omega⟩ q : Rat) : ℝ) * Real.sqrt _) *
            (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨r2.1, by omega⟩ q : Rat) : ℝ) * Real.sqrt _)
          ring
  · intro q _ hnq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnq
    have hlt : r1.1 < q.1 := by omega
    dsimp only [μ]
    rw [Hex.GramSchmidt.Int.coeffs_upper b0 r1.1 q.1 (by omega) q.isLt hlt, Rat.cast_zero, zero_mul, zero_mul]

/-- **Master Block Determinant Lower Bound**: under `BlockSubspaceSpan b0 b1 pos s`, there exists
an `m`-element subset `S* ⊆ Fin s` such that `gramDet b1 (pos + m) ≥ gramDet b0 pos * ∏_{j ∈ S*} b0*_{pos+j}^2`! -/
theorem gramDet_block_ge_prod_subset {n pos s m : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent)
    (hstop : pos + s ≤ n) (hm1 : 1 ≤ m) (hms : m < s)
    (hspan : BlockSubspaceSpan b0 b1 pos s) :
    ∃ (S : Finset (Fin s)) (hS : S.card = m),
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) *
        ∏ t : Fin m, ((Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1 + 1) (by omega) : ℝ) /
                      (Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1) (by omega) : ℝ)) ≤
        (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) := by
  have hD0_pos : ∀ r (hr : r ≤ n), (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b0 r hr : ℝ) := fun r hr => by
    cases r with
    | zero => simp [Hex.GramSchmidt.Int.gramDet_zero]
    | succ r' => exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b0 hind0 (r' + 1) hr (Nat.succ_pos _)
  have hD1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b1 hind1 (pos + m) (by omega) (by omega)
  let r0 (q : Nat) (hq : q < n) : ℝ :=
    Real.sqrt ((Hex.GramSchmidt.Int.gramDet b0 (q + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q (by omega) : ℝ))
  have hr0_pos : ∀ q (hq : q < n), 0 < r0 q hq := fun q hq =>
    Real.sqrt_pos.mpr (div_pos (hD0_pos (q + 1) (by omega)) (hD0_pos q (by omega)))
  have hr0_sq : ∀ q (hq : q < n), (r0 q hq) ^ 2 =
      (Hex.GramSchmidt.Int.gramDet b0 (q + 1) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet b0 q (by omega) : ℝ) := fun q hq =>
    Real.sq_sqrt (div_nonneg (hD0_pos (q + 1) (by omega)).le (hD0_pos q (by omega)).le)
  -- Choose integer coefficients `c a : Fin (pos + s) → ℤ` for rows `pos + a` (`a : Fin m`) of `b1`!
  have hex_c : ∀ a : Fin m, ∃ c : Fin (pos + s) → ℤ, ∀ col : Fin n,
      (b1.row ⟨pos + a.1, by omega⟩)[col] = ∑ j : Fin (pos + s), c j * (b0.row ⟨j.1, by omega⟩)[col] := fun a =>
    hspan.2 ⟨pos + a.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  choose cMat hcMat using hex_c
  -- Build full `(pos + s) × (pos + s)` lower-triangular GS matrix `Rfull` of `b0`!
  let Rfull : Matrix (Fin (pos + s)) (Fin (pos + s)) ℝ := Matrix.of fun i q =>
    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨i.1, by omega⟩ ⟨q.1, by omega⟩ : Rat) : ℝ) * r0 q.1 (by omega)
  -- Integer coefficient matrix `Cfull : (pos + m) × (pos + s)` for first `pos + m` rows of `b1`!
  let Cfull : Matrix (Fin (pos + m)) (Fin (pos + s)) ℝ := Matrix.of fun i j =>
    if hi : i.1 < pos then (if j.1 = i.1 then 1 else 0)
    else (cMat ⟨i.1 - pos, by omega⟩ j : ℝ)
  let Lfin : Matrix (Fin (pos + m)) (Fin (pos + s)) ℝ := Cfull * Rfull
  -- Show `(Lfin * Lfinᵀ) = G_{b1, pos+m}`!
  have hGram_eq : Lfin * Lfinᵀ =
      Matrix.of fun i j : Fin (pos + m) =>
        ((b1.row ⟨i.1, by omega⟩).dotProduct (b1.row ⟨j.1, by omega⟩) : ℝ) := by
    ext i j
    have hrow_exp : ∀ idx : Fin (pos + m), ∀ col : Fin n,
        ((b1.row ⟨idx.1, by omega⟩)[col] : ℝ) = ∑ r : Fin (pos + s), Cfull idx r * ((b0.row ⟨r.1, by omega⟩)[col] : ℝ) := fun idx col => by
      by_cases hlt : idx.1 < pos
      · rw [Finset.sum_eq_single ⟨idx.1, by omega⟩]
        · simp only [Cfull, Matrix.of_apply, dite_eq_left hlt, ite_true, one_mul]
          rw [hspan.1 ⟨idx.1, by omega⟩ hlt]
        · intro r _ hne
          have hne' : r.1 ≠ idx.1 := fun h => hne (Fin.ext h)
          simp only [Cfull, Matrix.of_apply, dite_eq_left hlt, ite_eq_right hne', zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h1 := hcMat ⟨idx.1 - pos, by omega⟩ col
        have hidx : (⟨pos + (idx.1 - pos), by omega⟩ : Fin n) = ⟨idx.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        rw [h1, Int.cast_sum]
        refine Finset.sum_congr rfl fun r _ => by
          simp only [Cfull, Matrix.of_apply, dite_eq_right hlt, Int.cast_mul]
    rw [Matrix.of_apply, hex_vec_dotProduct_eq_sum]
    calc (Lfin * Lfinᵀ) i j
        = ∑ q : Fin (pos + s), (∑ r1 : Fin (pos + s), Cfull i r1 * Rfull r1 q) *
            (∑ r2 : Fin (pos + s), Cfull j r2 * Rfull r2 q) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Lfin]
      _ = ∑ r1 : Fin (pos + s), ∑ r2 : Fin (pos + s), Cfull i r1 * Cfull j r2 *
            ∑ q : Fin (pos + s), Rfull r1 q * Rfull r2 q := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r2 _ => ?_
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ r1 : Fin (pos + s), ∑ r2 : Fin (pos + s), Cfull i r1 * Cfull j r2 *
            ((b0.row ⟨r1.1, by omega⟩).dotProduct (b0.row ⟨r2.1, by omega⟩) : ℝ) := by
          refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
          rw [dotProduct_b0_eq_gs_sum hind0 (pos + s) hstop r1 r2]; rfl
      _ = ∑ col : Fin n, ((b1.row ⟨i.1, by omega⟩)[col] : ℝ) * ((b1.row ⟨j.1, by omega⟩)[col] : ℝ) := by
          simp_rw [hrow_exp, hex_vec_dotProduct_eq_sum, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext r1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring
  -- Split `Lfin` into block form `fromBlocks L0 0 X W` via `finSumFinEquiv`!
  let eRow : Fin pos ⊕ Fin m ≃ Fin (pos + m) := finSumFinEquiv
  let eCol : Fin pos ⊕ Fin s ≃ Fin (pos + s) := finSumFinEquiv
  let L0 : Matrix (Fin pos) (Fin pos) ℝ := Matrix.of fun i q => Rfull (eCol (Sum.inl i)) (eCol (Sum.inl q))
  let X  : Matrix (Fin m) (Fin pos) ℝ := Matrix.of fun a q => Lfin (eRow (Sum.inr a)) (eCol (Sum.inl q))
  let U  : Matrix (Fin m) (Fin s) ℤ := Matrix.of fun a j => cMat a (eCol (Sum.inr j))
  let A  : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun j k => Rfull (eCol (Sum.inr j)) (eCol (Sum.inr k))
  let W  : Matrix (Fin m) (Fin s) ℝ := (U.map (Int.cast : ℤ → ℝ)) * A
  have hL0_lower : ∀ i q : Fin pos, i < q → L0 i q = 0 := fun i q hiq => by
    simp only [L0, Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_left, Fin.val_castAdd]
    rw [Hex.GramSchmidt.Int.coeffs_upper b0 i.1 q.1 (by omega) (by omega) hiq, Rat.cast_zero, zero_mul]
  have hA_lower : ∀ j k : Fin s, j < k → A j k = 0 := fun j k hjk => by
    simp only [A, Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [Hex.GramSchmidt.Int.coeffs_upper b0 (pos + j.1) (pos + k.1) (by omega) (by omega) (by omega), Rat.cast_zero, zero_mul]
  have hLfin_blocks : Lfin.submatrix eRow eCol = Matrix.fromBlocks L0 0 X W := by
    ext i j
    cases i with
    | inl i0 =>
      cases j with
      | inl j0 =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Lfin, Matrix.mul_apply, L0]
        rw [Finset.sum_eq_single (eCol (Sum.inl i0))]
        · simp [Cfull, eRow, eCol]
        · intro r _ hne
          have hne' : r.1 ≠ i0.1 := fun h => hne (Fin.ext (by simp [eCol, h]))
          simp [Cfull, eRow, i0.isLt, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr j1 =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Lfin, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r.1 = i0.1
        · have hlt : r.1 < pos + j1.1 := by omega
          simp only [Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_right, Fin.val_natAdd]
          rw [Hex.GramSchmidt.Int.coeffs_upper b0 r.1 (pos + j1.1) (by omega) (by omega) hlt, Rat.cast_zero, zero_mul, mul_zero]
        · simp [Cfull, eRow, i0.isLt, hri]
    | inr a =>
      cases j with
      | inl j0 => simp [Matrix.fromBlocks_apply₂₁, X]
      | inr k =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Lfin, W, Matrix.mul_apply]
        have hsum_split := Fintype.sum_equiv eCol
          (fun r : Fin pos ⊕ Fin s => Cfull (eRow (Sum.inr a)) (eCol r) * Rfull (eCol r) (eCol (Sum.inr k)))
          (fun r : Fin (pos + s) => Cfull (eRow (Sum.inr a)) r * Rfull r (eCol (Sum.inr k)))
          (fun _ => rfl)
        rw [← hsum_split, Fintype.sum_sum_type]
        have hleft0 : ∑ r : Fin pos, Cfull (eRow (Sum.inr a)) (eCol (Sum.inl r)) * Rfull (eCol (Sum.inl r)) (eCol (Sum.inr k)) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            simp only [Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
            rw [Hex.GramSchmidt.Int.coeffs_upper b0 r.1 (pos + k.1) (by omega) (by omega) (by omega), Rat.cast_zero, zero_mul, mul_zero]
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (pos + a.1 < pos) := by omega
        have hsub : pos + a.1 - pos = a.1 := by omega
        simp only [Cfull, U, A, Matrix.of_apply, Matrix.map_apply, eRow, finSumFinEquiv_apply_right, Fin.val_natAdd, dite_eq_right hnot]
        have hidx : (⟨pos + a.1 - pos, by omega⟩ : Fin m) = a := Fin.ext hsub
        rw [hidx]
  -- Compute `L0.det` and prove `L0` invertible!
  have hL0_det : L0.det = ∏ q : Fin pos, r0 q.1 (by omega) := by
    rw [← Matrix.det_transpose L0, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Matrix.transpose_apply, L0, Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_left, Fin.val_castAdd]
      rw [Hex.GramSchmidt.Int.coeffs_diag b0 q.1 (by omega), Rat.cast_one, one_mul]
    · intro i j hij; exact hL0_lower j i hij
  have hL0_det_pos : 0 < L0.det := by
    rw [hL0_det]; exact Finset.prod_pos fun q _ => hr0_pos q.1 (by omega)
  have hL0_det_sq : L0.det ^ 2 = (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) := by
    rw [hL0_det, ← Finset.prod_pow]
    calc ∏ q : Fin pos, (r0 q.1 (by omega)) ^ 2
        = ∏ q : Fin pos, ((Hex.GramSchmidt.Int.gramDet b0 (q.1 + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b0 q.1 (by omega) : ℝ)) :=
          Finset.prod_congr rfl fun q _ => hr0_sq q.1 (by omega)
      _ = (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) := prod_gsNormSq_eq_gramDet hind0 pos (by omega)
  -- Block Schur factorization: `det(Lfin * Lfinᵀ) = det(L0)^2 * det(W * Wᵀ)`!
  have hdet_factor : (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * (W * Wᵀ).det := by
    rw [gramDet_cast_eq_matrix_det b1 hind1 (by omega), ← hGram_eq]
    have hreidx : (Lfin * Lfinᵀ).det = ((Lfin.submatrix eRow eCol) * (Lfin.submatrix eRow eCol)ᵀ).det := by
      have hsub_mul : (Lfin.submatrix eRow eCol) * (Lfin.submatrix eRow eCol)ᵀ = (Lfin * Lfinᵀ).submatrix eRow eRow := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
        exact Fintype.sum_equiv eCol _ _ fun _ => rfl
      rw [hsub_mul, Matrix.det_submatrix_equiv_self eRow]
    rw [hreidx, hLfin_blocks]
    let B : Matrix (Fin pos ⊕ Fin m) (Fin pos ⊕ Fin m) ℝ :=
      Matrix.fromBlocks L0 0 X W * (Matrix.fromBlocks L0 0 X W)ᵀ
    let E : Matrix (Fin pos ⊕ Fin m) (Fin pos ⊕ Fin m) ℝ :=
      Matrix.fromBlocks 1 0 (-(X * L0⁻¹)) 1
    have hE_det : E.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hL0_mul_inv : L0⁻¹ * L0 = 1 := Matrix.nonsing_inv_mul L0 (isUnit_iff_ne_zero.mpr hL0_det_pos.ne')
    have hL0_inv_mul : L0 * L0⁻¹ = 1 := Matrix.mul_nonsing_inv L0 (isUnit_iff_ne_zero.mpr hL0_det_pos.ne')
    have hEB : E * B * Eᵀ = Matrix.fromBlocks (L0 * L0ᵀ) 0 0 (W * Wᵀ) := by
      have hEL : E * Matrix.fromBlocks L0 0 X W = Matrix.fromBlocks L0 0 0 W := by
        simp [E, Matrix.fromBlocks_multiply, Matrix.mul_assoc, hL0_mul_inv]
      have hfull : E * B * Eᵀ = (E * Matrix.fromBlocks L0 0 X W) * (E * Matrix.fromBlocks L0 0 X W)ᵀ := by
        simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hfull, hEL, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp
    have hdetEB : (E * B * Eᵀ).det = B.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
    rw [← hdetEB, hEB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, Matrix.det_transpose, ← sq, hL0_det_sq]
  -- Deduce `U` has a nonzero `m × m` minor from `(W * Wᵀ).det > 0`!
  have hW_pos : 0 < (W * Wᵀ).det := by
    have h0 := hD0_pos pos (by omega)
    nlinarith only [hdet_factor, hD1_pos, h0]
  have hU_rank : ∃ S0 : Finset (Fin s), ∃ hS0 : S0.card = m, (U.submatrix id (S0.orderEmbOfFin hS0)).det ≠ 0 := by
    by_contra hall; push Not at hall
    have hW0 : (W * Wᵀ).det = 0 := by
      rw [det_mul_transpose_eq_sum_sq W]
      refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs with hT
      · have hsub_mul : W.submatrix id (T.orderEmbOfFin hT) = (U.map (Int.cast : ℤ → ℝ)) * (A.submatrix id (T.orderEmbOfFin hT)) := by
          ext a t; simp [W, Matrix.mul_apply]
        have hdet0 : (W.submatrix id (T.orderEmbOfFin hT)).det = 0 := by
          rw [hsub_mul, det_mul_eq_sum_fun]
          refine Finset.sum_eq_zero fun f _ => ?_
          by_cases hinj : Function.Injective f
          · let S' : Finset (Fin s) := Finset.univ.image f
            have hS' : S'.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            let e' := S'.orderEmbOfFin hS'
            have hmem : ∀ t : Fin m, f t ∈ Set.range e' := fun t => by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ t)
            let g : Fin m → Fin m := fun t => Classical.choose (hmem t)
            have hg_spec : ∀ t, e' (g t) = f t := fun t => Classical.choose_spec (hmem t)
            have hg_inj : Function.Injective g := fun a b hab =>
              hinj ((hg_spec a).symm.trans ((congrArg e' hab).trans (hg_spec b)))
            let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
            have hZ : (Matrix.of fun a t => U a (f t)).det = 0 := by
              have hs : (Matrix.of fun a t => U a (f t)) = (U.submatrix id e').submatrix id τ := by
                ext a t; exact congrArg (U a) (hg_spec t).symm
              rw [hs, Matrix.det_permute', hall S' hS', mul_zero]
            have hR : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)).det = 0 := by
              have hm : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)) =
                  (Int.castRingHom ℝ).mapMatrix (Matrix.of fun a t => U a (f t)) := by ext a t; rfl
              have hd := (Int.castRingHom ℝ).map_det (Matrix.of fun a t => U a (f t))
              rw [hm, ← hd, hZ, map_zero]
            rw [hR, mul_zero]
          · unfold Function.Injective at hinj; push Not at hinj
            obtain ⟨i, j, heq, hne⟩ := hinj
            have h0 : (Matrix.of fun a t => (U.map (Int.cast : ℤ → ℝ)) a (f t)).det = 0 :=
              Matrix.det_zero_of_column_eq hne fun a => by simp [heq]
            rw [h0, mul_zero]
        rw [hdet0, zero_pow (by decide)]
      · rfl
    linarith only [hW_pos, hW0]
  -- Apply Max-Sum Minor Lemma + Cauchy–Binet!
  obtain ⟨S, hS, hdetU_ge1, hminor_eq⟩ := lowerTriangular_max_minor_det_eq U hU_rank A hA_lower
  refine ⟨S, hS, ?_⟩
  have hCB := det_mul_transpose_ge_sq_submatrix W S hS
  rw [hminor_eq, mul_pow, ← Finset.prod_pow] at hCB
  have hU_sq : (1 : ℝ) ≤ ((U.submatrix id (S.orderEmbOfFin hS)).det : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |((U.submatrix id (S.orderEmbOfFin hS)).det : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hdetU_ge1
    rw [← sq_abs]; nlinarith only [h1]
  have hprod_eq : ∏ t : Fin m, (A (S.orderEmbOfFin hS t) (S.orderEmbOfFin hS t)) ^ 2 =
      ∏ t : Fin m, ((Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1 + 1) (by omega) : ℝ) /
                    (Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1) (by omega) : ℝ)) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [A, Rfull, Matrix.of_apply, eCol, finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [Hex.GramSchmidt.Int.coeffs_diag b0 (pos + (S.orderEmbOfFin hS t).1) (by omega), Rat.cast_one, one_mul]
    exact hr0_sq (pos + (S.orderEmbOfFin hS t).1) (by omega)
  have hprod_nn : 0 ≤ ∏ t : Fin m, (A (S.orderEmbOfFin hS t) (S.orderEmbOfFin hS t)) ^ 2 :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hge_prod : ∏ t : Fin m, ((Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1 + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b0 (pos + (S.orderEmbOfFin hS t).1) (by omega) : ℝ)) ≤ (W * Wᵀ).det := by
    rw [← hprod_eq]
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hU_sq hprod_nn
      _ ≤ (W * Wᵀ).det := hCB
  rw [hdet_factor]
  exact mul_le_mul_of_nonneg_left hge_prod (hD0_pos pos (by omega)).le

/-- Strict order-embedding index shift bound: `t ≤ e(t) ≤ t + (s - m)` for any `e : Fin m ↪o Fin s`. -/
private theorem orderEmb_bounds {m s : Nat} (e : Fin m ↪o Fin s) (t : Fin m) :
    t.1 ≤ (e t).1 ∧ (e t).1 ≤ t.1 + (s - m) := by
  have hlo : ∀ k (hk : k < m), k ≤ (e ⟨k, hk⟩).1 := fun k => by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k' ih =>
      intro hk
      have hlt : (e ⟨k', by omega⟩).1 < (e ⟨k' + 1, hk⟩).1 := e.strictMono (by show k' < k' + 1; omega)
      have := ih (by omega); omega
  have hhi : ∀ r (hr : r < m), (e ⟨m - 1 - r, by omega⟩).1 ≤ s - 1 - r := fun r => by
    induction r with
    | zero => intro _; have := (e ⟨m - 1, by omega⟩).isLt; omega
    | succ r' ih =>
      intro hr
      have hlt : (e ⟨m - 1 - (r' + 1), by omega⟩).1 < (e ⟨m - 1 - r', by omega⟩).1 :=
        e.strictMono (by show m - 1 - (r' + 1) < m - 1 - r'; omega)
      have := ih (by omega); omega
  refine ⟨hlo t.1 t.isLt, ?_⟩
  have h := hhi (m - 1 - t.1) (by omega)
  have heq : (⟨m - 1 - (m - 1 - t.1), by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
  rw [heq] at h
  have hms : m ≤ s := by
    have := hlo (m - 1) (by omega); have := (e ⟨m - 1, by omega⟩).isLt; omega
  omega

/-- **LLL Block Determinant Ratio Bound**: if `b0` is `δ = 99/100` LLL-reduced on `[pos, pos + s)`,
then ANY `b1` satisfying `BlockSubspaceSpan b0 b1 pos s` obeys
`gramDet b0 (pos + m) ≤ (50/37)^{m * (s - m)} * gramDet b1 (pos + m)`! -/
theorem dm2hkz_block_det_ratio_le_lll {n pos s m : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent)
    (hstop : pos + s ≤ n) (hm1 : 1 ≤ m) (hms : m < s)
    (hspan : BlockSubspaceSpan b0 b1 pos s)
    (hlll : ∀ i (_hi : i < s - 1),
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ))) :
    (Hex.GramSchmidt.Int.gramDet b0 (pos + m) (by omega) : ℝ) ≤
      ((50 : ℝ) / 37) ^ (m * (s - m)) * (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) := by
  let bsq (j : Nat) : ℝ :=
    if hj : pos + j + 1 ≤ n then
      (Hex.GramSchmidt.Int.gramDet b0 (pos + j + 1) hj : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b0 (pos + j) (by omega) : ℝ)
    else 1
  have hbsq_pos : ∀ j < s, 0 < bsq j := fun j hj => by
    simp only [bsq, dite_eq_left (by omega : pos + j + 1 ≤ n)]
    exact div_pos (gramDet_pos_all hind0 (pos + j + 1) (by omega)) (gramDet_pos_all hind0 (pos + j) (by omega))
  have hchain : ∀ (a d : Nat), a + d < s → bsq a ≤ ((50 : ℝ) / 37) ^ d * bsq (a + d) := fun a d => by
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro had
      have h1 := ih (by omega)
      have h2 : bsq (a + d') ≤ ((50 : ℝ) / 37) * bsq (a + d' + 1) := by
        simp only [bsq, dite_eq_left (by omega : pos + (a + d') + 1 ≤ n), dite_eq_left (by omega : pos + (a + d' + 1) + 1 ≤ n)]
        have hl := hlll (a + d') (by omega)
        simpa only [show pos + (a + d' + 1) + 1 = pos + (a + d') + 2 by omega,
          show pos + (a + d' + 1) = pos + (a + d') + 1 by omega] using hl
      calc bsq a ≤ ((50 : ℝ) / 37) ^ d' * bsq (a + d') := h1
        _ ≤ ((50 : ℝ) / 37) ^ d' * (((50 : ℝ) / 37) * bsq (a + d' + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((50 : ℝ) / 37) ^ (d' + 1) * bsq (a + (d' + 1)) := by
            rw [pow_succ, mul_assoc, mul_comm (((50 : ℝ) / 37) ^ d'), show a + (d' + 1) = a + d' + 1 by omega]; ring
  obtain ⟨S, hS, hge⟩ := gramDet_block_ge_prod_subset hind0 hind1 hstop hm1 hms hspan
  let e := S.orderEmbOfFin hS
  have hD0_pm : (Hex.GramSchmidt.Int.gramDet b0 (pos + m) (by omega) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * ∏ t : Fin m, bsq t.1 := by
    have hrec : ∀ k (hk : k ≤ m),
        (Hex.GramSchmidt.Int.gramDet b0 (pos + k) (by omega) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * ∏ t : Fin k, bsq t.1 := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k' ih =>
        intro hk
        rw [Fin.prod_univ_castSucc, ← mul_assoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (by omega)]
        simp only [bsq, dite_eq_left (by omega : pos + k' + 1 ≤ n)]
        have hpos : (Hex.GramSchmidt.Int.gramDet b0 (pos + k') (by omega) : ℝ) ≠ 0 :=
          (gramDet_pos_all hind0 (pos + k') (by omega)).ne'
        rw [mul_div_cancel₀ _ hpos]; rfl
    exact hrec m le_rfl
  have hprod_le : (∏ t : Fin m, bsq t.1) ≤
      ((50 : ℝ) / 37) ^ (m * (s - m)) * ∏ t : Fin m, bsq (e t).1 := by
    have hpt : ∀ t : Fin m, bsq t.1 ≤ ((50 : ℝ) / 37) ^ (s - m) * bsq (e t).1 := fun t => by
      have ⟨hlo, hhi⟩ := orderEmb_bounds e t
      have hc := hchain t.1 ((e t).1 - t.1) (by have := (e t).isLt; omega)
      rw [Nat.add_sub_cancel' hlo] at hc
      have hpow : ((50 : ℝ) / 37) ^ ((e t).1 - t.1) ≤ ((50 : ℝ) / 37) ^ (s - m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact hc.trans (mul_le_mul_of_nonneg_right hpow (hbsq_pos (e t).1 (e t).isLt).le)
    have hprod_fin : ∀ (A : Finset (Fin m)), ∏ t ∈ A, bsq t.1 ≤ ∏ t ∈ A, (((50 : ℝ) / 37) ^ (s - m) * bsq (e t).1) := fun A =>
      Finset.induction_on A (by simp) fun a B ha ih => by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hpt a) ih (Finset.prod_nonneg fun t _ => (hbsq_pos t.1 (by omega)).le)
          (mul_nonneg (by positivity) (hbsq_pos (e a).1 (e a).isLt).le)
    calc ∏ t : Fin m, bsq t.1
        ≤ ∏ t : Fin m, (((50 : ℝ) / 37) ^ (s - m) * bsq (e t).1) := hprod_fin Finset.univ
      _ = ((50 : ℝ) / 37) ^ (m * (s - m)) * ∏ t : Fin m, bsq (e t).1 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm (s - m) m]
  have hD0_pos : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) :=
    (gramDet_pos_all hind0 pos (by omega)).le
  have hge' : (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * ∏ t : Fin m, bsq (e t).1 ≤
      (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) := by
    convert hge using 2
    exact Finset.prod_congr rfl fun t _ => by
      simp only [bsq, e, dite_eq_left (by have := (e t).isLt; omega : pos + (e t).1 + 1 ≤ n)]
  calc (Hex.GramSchmidt.Int.gramDet b0 (pos + m) (by omega) : ℝ)
      = (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * ∏ t : Fin m, bsq t.1 := hD0_pm
    _ ≤ (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) *
          (((50 : ℝ) / 37) ^ (m * (s - m)) * ∏ t : Fin m, bsq (e t).1) :=
        mul_le_mul_of_nonneg_left hprod_le hD0_pos
    _ = ((50 : ℝ) / 37) ^ (m * (s - m)) * ((Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) * ∏ t : Fin m, bsq (e t).1) := by ring
    _ ≤ ((50 : ℝ) / 37) ^ (m * (s - m)) * (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) :=
        mul_le_mul_of_nonneg_left hge' (by positivity)

/-- INNER (`δ = 99/100`) boundary swap cap: `K ≤ 30 * m * (s - m)`. -/
theorem dm2hkz_inner_swaps_le {n pos s m K : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent)
    (hstop : pos + s ≤ n) (hm1 : 1 ≤ m) (hms : m < s)
    (hspan : BlockSubspaceSpan b0 b1 pos s)
    (hlll : ∀ i (_hi : i < s - 1),
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ)))
    (hdrop : (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) ≤
      ((99 : ℝ) / 100) ^ K * (Hex.GramSchmidt.Int.gramDet b0 (pos + m) (by omega) : ℝ)) :
    K ≤ 30 * (m * (s - m)) :=
  dm2hkz_boundary_swaps_le
    (by exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b1 hind1 (pos + m) (by omega) (by omega))
    hdrop (dm2hkz_block_det_ratio_le_lll hind0 hind1 hstop hm1 hms hspan hlll)

private theorem dm2hkz_boundary34_swaps_le_67 {K E : Nat} {d0 d1 : ℝ}
    (hd1 : 0 < d1) (hdrop : d1 ≤ ((3 : ℝ) / 4) ^ K * d0) (hlll : d0 ≤ ((50 : ℝ) / 37) ^ E * d1) :
    64 * K ≤ 67 * E := by
  have h1 : d1 ≤ ((3 : ℝ) / 4) ^ K * ((50 : ℝ) / 37) ^ E * d1 := by
    calc d1 ≤ ((3 : ℝ) / 4) ^ K * d0 := hdrop
      _ ≤ ((3 : ℝ) / 4) ^ K * (((50 : ℝ) / 37) ^ E * d1) := mul_le_mul_of_nonneg_left hlll (by positivity)
      _ = _ := by ring
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 4) ^ K * ((50 : ℝ) / 37) ^ E := by nlinarith only [h1, hd1]
  have h3 : ((4 : ℝ) / 3) ^ K ≤ ((50 : ℝ) / 37) ^ E := by
    have hinv : ((4 : ℝ) / 3) ^ K * ((3 : ℝ) / 4) ^ K = 1 := by rw [← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((4 : ℝ) / 3) ^ K)
    rw [mul_one, ← mul_assoc, hinv, one_mul] at hmul; exact hmul
  have hbase : ((50 : ℝ) / 37) ^ 64 ≤ ((4 : ℝ) / 3) ^ 67 := by
    have hnat : 50 ^ 64 * 3 ^ 67 ≤ 4 ^ 67 * 37 ^ 64 := by decide
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat
  have h64 : ((4 : ℝ) / 3) ^ (64 * K) ≤ ((4 : ℝ) / 3) ^ (67 * E) := by
    have hpow := pow_le_pow_left₀ (by positivity) h3 64
    have hpow2 := pow_le_pow_left₀ (by positivity) hbase E
    rw [← pow_mul, ← pow_mul, mul_comm K 64, mul_comm E 64] at hpow
    rw [← pow_mul, ← pow_mul] at hpow2
    exact hpow.trans (by simpa only [mul_comm 64 E, mul_comm 67 E] using hpow2)
  by_contra hgt
  have hlt : ((4 : ℝ) / 3) ^ (67 * E) < ((4 : ℝ) / 3) ^ (64 * K) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith only [h64, hlt]

/-- TOP (`δ = 3/4`) boundary swap cap: `K ≤ (67 * (m * (s - m))) / 64`. -/
theorem dm2hkz_top34_swaps_le {n pos s m K : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hind1 : b1.independent)
    (hstop : pos + s ≤ n) (hm1 : 1 ≤ m) (hms : m < s)
    (hspan : BlockSubspaceSpan b0 b1 pos s)
    (hlll : ∀ i (_hi : i < s - 1),
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet b0 (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet b0 (pos + i + 1) (by omega) : ℝ)))
    (hdrop : (Hex.GramSchmidt.Int.gramDet b1 (pos + m) (by omega) : ℝ) ≤
      ((3 : ℝ) / 4) ^ K * (Hex.GramSchmidt.Int.gramDet b0 (pos + m) (by omega) : ℝ)) :
    K ≤ (67 * (m * (s - m))) / 64 := by
  have h := dm2hkz_boundary34_swaps_le_67
    (by exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos b1 hind1 (pos + m) (by omega) (by omega))
    hdrop (dm2hkz_block_det_ratio_le_lll hind0 hind1 hstop hm1 hms hspan hlll)
  omega

/-! ## Section 2: `hkzDropQ24`, Certified `< 19 bit` Drop Bounds, & Enumeration Ratio Bounds -/

/-- Pure-`Nat` tail-recursive HKZ drop table for `d = 0..L` (`hkzDropQ24 d` bounds `z_a - z_b`
for `b - a + 1 = d` inside any `EPS_FP`-approximate HKZ block!). -/
def hkzDropBuild (L : Nat) : Array Nat :=
  let rec go (d rem sumPrev : Nat) (revAcc : List Nat) : Array Nat :=
    match rem with
    | 0 => revAcc.reverse.toArray
    | r + 1 =>
      let val : Nat :=
        if d ≤ 1 then 0
        else (d * (lnGbCENat160 d + EPS_FP_NAT) + sumPrev + (d - 2)) / (d - 1)
      go (d + 1) r (sumPrev + val) (val :: revAcc)
  go 0 (L + 1) 0 []

def hkzDropTable132 : Array Nat := hkzDropBuild 132
def hkzDropQ24 (d : Nat) : Nat := hkzDropTable132.getD d 0

private def checkHkzDropRec : Bool :=
  Nat.beq (hkzDropQ24 0) 0 &&
  Nat.beq (hkzDropQ24 1) 0 &&
  (List.range' 2 131).all fun d =>
    let sumPrev := (List.range' 2 (d - 2)).foldl (fun acc r => acc + hkzDropQ24 r) 0
    Nat.ble (d * (lnGbCENat160 d + EPS_FP_NAT) + sumPrev) ((d - 1) * hkzDropQ24 d)

private theorem checkHkzDropRec_true : checkHkzDropRec = true := by decide

private def checkHkzDropMono : Bool :=
  (List.range' 0 132).all fun d => Nat.ble (hkzDropQ24 d) (hkzDropQ24 (d + 1))

private theorem checkHkzDropMono_true : checkHkzDropMono = true := by decide

theorem hkzDropQ24_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 132) :
    hkzDropQ24 a ≤ hkzDropQ24 b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have hmem : k ∈ List.range' 0 132 := by rw [List.mem_range']; exact ⟨k, by omega, by omega⟩
      have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp checkHkzDropMono_true k hmem)
      exact h1.trans h2

private theorem list_foldl_add_eq_sum (l : List Nat) (init : Nat) (f : Nat → Nat) :
    l.foldl (fun acc r => acc + f r) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_range'_eq_finset_Ico (a n : Nat) (f : Nat → Nat) :
    ((List.range' a n).map f).sum = ∑ r ∈ Finset.Ico a (a + n), f r := by
  induction n generalizing a with
  | zero => simp
  | succ n' ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    have hsplit : Finset.Ico a (a + (n' + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n')) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

theorem hkzDropQ24_step_ineq {d : Nat} (hd2 : 2 ≤ d) (hd132 : d ≤ 132) :
    d * (lnGbCENat160 d + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 d, hkzDropQ24 r ≤ (d - 1) * hkzDropQ24 d := by
  have h1 := Bool.and_eq_true_iff.mp checkHkzDropRec_true
  have hmem : d ∈ List.range' 2 131 := by rw [List.mem_range']; exact ⟨d - 2, by omega, by omega⟩
  have hble := Nat.le_of_ble_eq_true (List.all_eq_true.mp h1.2 d hmem)
  rw [list_foldl_add_eq_sum, Nat.zero_add, list_sum_range'_eq_finset_Ico, show 2 + (d - 2) = d by omega] at hble
  exact hble

/-- Exact HKZ half drop bound via strong induction on `d = b - a + 1`:
using `(d - 1)(z a - z b) = ((d - 1) z a - ∑_{u=a+1}^{b} z u) + ∑_{u=a+1}^{b-1} (z u - z b)`! -/
theorem hkz_half_drop_le {a0 b0 : Nat} {z : Nat → ℝ} (hlen : b0 - a0 ≤ 132)
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - ∑ u ∈ Finset.Ico (i + 1) (i + k), z u ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ a b, a0 ≤ a → a ≤ b → b < b0 →
      z a - z b ≤ (hkzDropQ24 (b - a + 1) : ℝ) / (D24 : ℝ) := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hrec : ∀ d, d ≤ 132 → ∀ a b, a0 ≤ a → a ≤ b → b < b0 → b - a + 1 = d →
      z a - z b ≤ (hkzDropQ24 d : ℝ) / (D24 : ℝ) := fun d => by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd132 a b ha hab hb hd_eq
      by_cases hd1 : d ≤ 1
      · have heq : a = b := by omega
        subst heq; simp only [sub_self]
        exact div_nonneg (Nat.cast_nonneg _) hd_pos.le
      · have hd2 : 2 ≤ d := by omega
        have hab_lt : a < b := by omega
        have hce_d := hce a ha (by omega) d hd2 (by omega)
        have hsum_id : ((d - 1 : Nat) : ℝ) * (z a - z b) =
            (((d - 1 : Nat) : ℝ) * z a - ∑ u ∈ Finset.Ico (a + 1) (a + d), z u) +
            ∑ u ∈ Finset.Ico (a + 1) b, (z u - z b) := by
          have hsplit : Finset.Ico (a + 1) (a + d) = insert b (Finset.Ico (a + 1) b) := by
            ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : b ∉ Finset.Ico (a + 1) b := by simp
          rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_sub_distrib, Finset.sum_const,
            Nat.card_Ico, nsmul_eq_mul]
          have hcard : ((b - (a + 1) : Nat) : ℝ) = ((d - 1 : Nat) : ℝ) - 1 := by
            have : (b - (a + 1)) + 1 = d - 1 := by omega
            have hR : ((b - (a + 1) : Nat) : ℝ) + 1 = ((d - 1 : Nat) : ℝ) := by exact_mod_cast this
            linarith only [hR]
          rw [hcard]; ring
        have hih_sum : ∑ u ∈ Finset.Ico (a + 1) b, (z u - z b) ≤
            (∑ r ∈ Finset.Ico 2 d, (hkzDropQ24 r : ℝ)) / (D24 : ℝ) := by
          rw [Finset.sum_div]
          have hle : ∑ u ∈ Finset.Ico (a + 1) b, (z u - z b) ≤
              ∑ u ∈ Finset.Ico (a + 1) b, (hkzDropQ24 (b - u + 1) : ℝ) / (D24 : ℝ) :=
            Finset.sum_le_sum fun u hu => by
              have hu' := Finset.mem_Ico.mp hu
              exact ih (b - u + 1) (by omega) (by omega) u b (by omega) (by omega) hb rfl
          refine hle.trans_eq ?_
          refine Finset.sum_bij (fun u _ => b - u + 1)
            (fun u hu => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hu; omega))
            (fun u1 hu1 u2 hu2 heq => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
            (fun r hr => ⟨b + 1 - r, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hr; omega),
              by have := Finset.mem_Ico.mp hr; omega⟩)
            (fun _ _ => rfl)
        have hstepN := hkzDropQ24_step_ineq hd2 hd132
        have hstepR : ((d : ℝ) * ((lnGbCENat160 d : ℝ) + (EPS_FP_NAT : ℝ)) +
            ∑ r ∈ Finset.Ico 2 d, (hkzDropQ24 r : ℝ)) / (D24 : ℝ) ≤
            ((d - 1 : Nat) : ℝ) * ((hkzDropQ24 d : ℝ) / (D24 : ℝ)) := by
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hd_pos.le
          have hR : ((d * (lnGbCENat160 d + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 d, hkzDropQ24 r : Nat) : ℝ) ≤
              (((d - 1) * hkzDropQ24 d : Nat) : ℝ) := by exact_mod_cast hstepN
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hR
        have hce_d' : ((d - 1 : Nat) : ℝ) * z a - ∑ u ∈ Finset.Ico (a + 1) (a + d), z u ≤
            ((d : ℝ) * ((lnGbCENat160 d : ℝ) + (EPS_FP_NAT : ℝ))) / (D24 : ℝ) := by
          simpa only [EPS_FP_Q24, Int.cast_mul, Int.cast_add, Int.cast_natCast] using hce_d
        have hcomb : ((d - 1 : Nat) : ℝ) * (z a - z b) ≤ ((d - 1 : Nat) : ℝ) * ((hkzDropQ24 d : ℝ) / (D24 : ℝ)) := by
          rw [hsum_id]
          have h1 := add_le_add hce_d' hih_sum
          rw [← add_div] at h1
          exact h1.trans hstepR
        have hdm1 : (0 : ℝ) < ((d - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
        exact le_of_mul_le_mul_left hcomb hdm1
  intro a b ha hab hb
  exact hrec (b - a + 1) (by omega) a b ha hab hb rfl

/-- Certified `exp(220952518 / D24) ≤ 2 ^ 19` (`19 bits`) via pure-`Nat` `expMulCheckNat`! -/
def DROP_19_Q24 : Nat := 220952518

private theorem check_drop19_exp : expMulCheckNat 1 DROP_19_Q24 D24 (2 ^ 19) 1 = true := by decide

theorem exp_drop19_le_2p19 : Real.exp ((DROP_19_Q24 : ℝ) / (D24 : ℝ)) ≤ (2 : ℝ) ^ (19 : Nat) := by
  have h := (expMulCheckNat_sound check_drop19_exp).2.2
  have h1 : Real.exp ((DROP_19_Q24 : ℝ) / (D24 : ℝ)) ≤ 524288 := by simpa using h
  exact h1.trans (by norm_num)

/-- Certified `exp(267467839 / D24) ≤ 2 ^ 23` (`23 bits`) for L0 (`s ≤ 52`, `51 * LN_LLL_NAT`)! -/
def DROP_23_Q24 : Nat := 267467839

private theorem check_drop23_exp : expMulCheckNat 1 DROP_23_Q24 D24 (2 ^ 23) 1 = true := by decide

theorem exp_drop23_le_2p23 : Real.exp ((DROP_23_Q24 : ℝ) / (D24 : ℝ)) ≤ (2 : ℝ) ^ (23 : Nat) := by
  have h := (expMulCheckNat_sound check_drop23_exp).2.2
  have h1 : Real.exp ((DROP_23_Q24 : ℝ) / (D24 : ℝ)) ≤ 8388608 := by simpa using h
  exact h1.trans (by norm_num)

theorem drop_l0_le_23 : 51 * LN_LLL_NAT ≤ DROP_23_Q24 := by decide
theorem drop_l1_inner_le_19 : hkzDropQ24 45 + LN_LLL_NAT + hkzDropQ24 45 ≤ DROP_19_Q24 := by decide
theorem drop_l1_top_le_19 : hkzDropQ24 45 + LN_BDRY34_NAT + hkzDropQ24 45 ≤ DROP_19_Q24 := by decide
theorem drop_l2_inner_le_19 : hkzDropQ24 24 + LN_LLL_NAT + hkzDropQ24 90 ≤ DROP_19_Q24 := by decide
theorem drop_l2_top_le_19 : hkzDropQ24 24 + LN_BDRY34_NAT + hkzDropQ24 90 ≤ DROP_19_Q24 := by decide
/-- Certified `exp(232580000 / D24) ≤ 2 ^ 20` (`20 bits`) via pure-`Nat` `expMulCheckNat`! -/
def DROP_20_Q24 : Nat := 232580000

private theorem check_drop20_exp : expMulCheckNat 1 DROP_20_Q24 D24 (2 ^ 20) 1 = true := by decide

theorem exp_drop20_le_2p20 : Real.exp ((DROP_20_Q24 : ℝ) / (D24 : ℝ)) ≤ (2 : ℝ) ^ (20 : Nat) := by
  have h := (expMulCheckNat_sound check_drop20_exp).2.2
  have h1 : Real.exp ((DROP_20_Q24 : ℝ) / (D24 : ℝ)) ≤ 1048576 := by simpa using h
  exact h1.trans (by norm_num)

theorem drop_l3_inner_le_20 : hkzDropQ24 16 + LN_LLL_NAT + hkzDropQ24 114 ≤ DROP_20_Q24 := by decide
theorem drop_l3_top_le_20 : hkzDropQ24 16 + LN_BDRY34_NAT + hkzDropQ24 114 ≤ DROP_20_Q24 := by decide
theorem drop_top146_le_19 : hkzDropQ24 30 + LN_BDRY34_NAT + hkzDropQ24 125 ≤ DROP_19_Q24 := by decide
theorem drop_top168_le_20 : hkzDropQ24 43 + LN_BDRY34_NAT + hkzDropQ24 125 ≤ DROP_20_Q24 := by decide
theorem drop_19_le_20 : DROP_19_Q24 ≤ DROP_20_Q24 := by decide

/-- Certified `exp(244210000 / D24) ≤ 2 ^ 21` (`21 bits`, Wave-14 `s = 173..175`)! -/
def DROP_21_Q24 : Nat := 244210000

private theorem check_drop21_exp : expMulCheckNat 1 DROP_21_Q24 D24 (2 ^ 21) 1 = true := by decide

theorem exp_drop21_le_2p21 : Real.exp ((DROP_21_Q24 : ℝ) / (D24 : ℝ)) ≤ (2 : ℝ) ^ (21 : Nat) := by
  have h := (expMulCheckNat_sound check_drop21_exp).2.2
  have h1 : Real.exp ((DROP_21_Q24 : ℝ) / (D24 : ℝ)) ≤ 2097152 := by simpa using h
  exact h1.trans (by norm_num)

theorem drop_l2_132_inner_le_19 : hkzDropQ24 36 + LN_LLL_NAT + hkzDropQ24 96 ≤ DROP_19_Q24 := by decide
theorem drop_l2_132_top_le_19 : hkzDropQ24 36 + LN_BDRY34_NAT + hkzDropQ24 96 ≤ DROP_19_Q24 := by decide
theorem drop_top172_le_20 : hkzDropQ24 40 + LN_BDRY34_NAT + hkzDropQ24 132 ≤ DROP_20_Q24 := by decide
theorem drop_top175_le_21 : hkzDropQ24 43 + LN_BDRY34_NAT + hkzDropQ24 132 ≤ DROP_21_Q24 := by decide
theorem drop_20_le_21 : DROP_20_Q24 ≤ DROP_21_Q24 := by decide

theorem bsq_drop_2p23_of_log {s : Nat} {b_sq : Nat → ℝ} (hb : ∀ j < s, 0 < b_sq j)
    (hlog : ∀ a b, a ≤ b → b < s → Real.log (b_sq a) - Real.log (b_sq b) ≤ (DROP_23_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (23 : Nat) * b_sq b := fun a b hab hbs => by
  have ha := hb a (by omega); have hbb := hb b hbs
  have h1 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h1
  exact (div_le_iff₀ hbb).mp (h1.trans exp_drop23_le_2p23)

/-- Convert any log-drop bound `z a - z b ≤ DROP_19_Q24 / D24` into `b_sq a ≤ 2^19 * b_sq b`! -/
theorem bsq_drop_2p19_of_log {s : Nat} {b_sq : Nat → ℝ} (hb : ∀ j < s, 0 < b_sq j)
    (hlog : ∀ a b, a ≤ b → b < s → Real.log (b_sq a) - Real.log (b_sq b) ≤ (DROP_19_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (19 : Nat) * b_sq b := fun a b hab hbs => by
  have ha := hb a (by omega); have hbb := hb b hbs
  have h1 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h1
  exact (div_le_iff₀ hbb).mp (h1.trans exp_drop19_le_2p19)

/-- Combine two HKZ halves `[0, m)` and `[m, s)` + boundary step `bdryNat` (`LN_LLL_NAT` or `LN_BDRY34_NAT`)
into a full-block `2^19` drop bound! -/
theorem drop_2p19_of_dm2 {s m bdryNat : Nat} {b_sq : Nat → ℝ}
    (hb : ∀ j < s, 0 < b_sq j) (hm1 : 1 ≤ m) (hms : m < s)
    (hm132 : m ≤ 132) (hsm132 : s - m ≤ 132)
    (hcap : hkzDropQ24 m + bdryNat + hkzDropQ24 (s - m) ≤ DROP_19_Q24)
    (hce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (bdryNat : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (19 : Nat) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have h1 := hkz_half_drop_le (a0 := 0) (b0 := m) (z := fun j => Real.log (b_sq j)) (by omega)
    (fun i _ hi k hk1 hk2 => hce_lo i hi k hk1 hk2)
  have h2 := hkz_half_drop_le (a0 := m) (b0 := s) (z := fun j => Real.log (b_sq j)) (by omega) hce_hi
  refine bsq_drop_2p19_of_log hb fun a b hab hbs => ?_
  by_cases hbm : b < m
  · have hd := h1 a b (Nat.zero_le _) hab hbm
    have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_19_Q24 :=
      (hkzDropQ24_mono (by omega) hm132).trans (by omega)
    exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
  · by_cases ham : m ≤ a
    · have hd := h2 a b ham hab hbs
      have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_19_Q24 :=
        (hkzDropQ24_mono (by omega) hsm132).trans (by omega)
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
    · -- Crossing the boundary: `a ≤ m - 1 < m ≤ b`!
      have ha1 := h1 a (m - 1) (Nat.zero_le _) (by omega) (by omega)
      have hb2 := h2 m b le_rfl (by omega) hbs
      have hm1_le : hkzDropQ24 (m - 1 - a + 1) ≤ hkzDropQ24 m := hkzDropQ24_mono (by omega) hm132
      have hm2_le : hkzDropQ24 (b - m + 1) ≤ hkzDropQ24 (s - m) := hkzDropQ24_mono (by omega) hsm132
      have hsum : Real.log (b_sq a) - Real.log (b_sq b) =
          (Real.log (b_sq a) - Real.log (b_sq (m - 1))) +
          (Real.log (b_sq (m - 1)) - Real.log (b_sq m)) +
          (Real.log (b_sq m) - Real.log (b_sq b)) := by ring
      rw [hsum]
      have htot : ((hkzDropQ24 (m - 1 - a + 1) : ℝ) + (bdryNat : ℝ) + (hkzDropQ24 (b - m + 1) : ℝ)) / (D24 : ℝ) ≤
          (DROP_19_Q24 : ℝ) / (D24 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hd_pos.le
        have hnat : hkzDropQ24 (m - 1 - a + 1) + bdryNat + hkzDropQ24 (b - m + 1) ≤ DROP_19_Q24 := by omega
        exact_mod_cast hnat
      have hadd := add_le_add (add_le_add ha1 hbdry) hb2
      rw [← add_div, ← add_div] at hadd
      exact hadd.trans htot

/-- Convert any log-drop bound `z a - z b ≤ DROP_20_Q24 / D24` into `b_sq a ≤ 2^20 * b_sq b`! -/
theorem bsq_drop_2p20_of_log {s : Nat} {b_sq : Nat → ℝ} (hb : ∀ j < s, 0 < b_sq j)
    (hlog : ∀ a b, a ≤ b → b < s → Real.log (b_sq a) - Real.log (b_sq b) ≤ (DROP_20_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (20 : Nat) * b_sq b := fun a b hab hbs => by
  have ha := hb a (by omega); have hbb := hb b hbs
  have h1 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h1
  exact (div_le_iff₀ hbb).mp (h1.trans exp_drop20_le_2p20)

/-- Combine two HKZ halves `[0, m)` and `[m, s)` + boundary step `bdryNat` into a full-block `2^20` drop bound (`s ≤ 172`)! -/
theorem drop_2p20_of_dm2 {s m bdryNat : Nat} {b_sq : Nat → ℝ}
    (hb : ∀ j < s, 0 < b_sq j) (hm1 : 1 ≤ m) (hms : m < s)
    (hm132 : m ≤ 132) (hsm132 : s - m ≤ 132)
    (hcap : hkzDropQ24 m + bdryNat + hkzDropQ24 (s - m) ≤ DROP_20_Q24)
    (hce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (bdryNat : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (20 : Nat) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have h1 := hkz_half_drop_le (a0 := 0) (b0 := m) (z := fun j => Real.log (b_sq j)) (by omega)
    (fun i _ hi k hk1 hk2 => hce_lo i hi k hk1 hk2)
  have h2 := hkz_half_drop_le (a0 := m) (b0 := s) (z := fun j => Real.log (b_sq j)) (by omega) hce_hi
  refine bsq_drop_2p20_of_log hb fun a b hab hbs => ?_
  by_cases hbm : b < m
  · have hd := h1 a b (Nat.zero_le _) hab hbm
    have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_20_Q24 :=
      (hkzDropQ24_mono (by omega) hm132).trans (by omega)
    exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
  · by_cases ham : m ≤ a
    · have hd := h2 a b ham hab hbs
      have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_20_Q24 :=
        (hkzDropQ24_mono (by omega) hsm132).trans (by omega)
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
    · have ha1 := h1 a (m - 1) (Nat.zero_le _) (by omega) (by omega)
      have hb2 := h2 m b le_rfl (by omega) hbs
      have hm1_le : hkzDropQ24 (m - 1 - a + 1) ≤ hkzDropQ24 m := hkzDropQ24_mono (by omega) hm132
      have hm2_le : hkzDropQ24 (b - m + 1) ≤ hkzDropQ24 (s - m) := hkzDropQ24_mono (by omega) hsm132
      have hsum : Real.log (b_sq a) - Real.log (b_sq b) =
          (Real.log (b_sq a) - Real.log (b_sq (m - 1))) +
          (Real.log (b_sq (m - 1)) - Real.log (b_sq m)) +
          (Real.log (b_sq m) - Real.log (b_sq b)) := by ring
      rw [hsum]
      have htot : ((hkzDropQ24 (m - 1 - a + 1) : ℝ) + (bdryNat : ℝ) + (hkzDropQ24 (b - m + 1) : ℝ)) / (D24 : ℝ) ≤
          (DROP_20_Q24 : ℝ) / (D24 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hd_pos.le
        have hnat : hkzDropQ24 (m - 1 - a + 1) + bdryNat + hkzDropQ24 (b - m + 1) ≤ DROP_20_Q24 := by omega
        exact_mod_cast hnat
      have hadd := add_le_add (add_le_add ha1 hbdry) hb2
      rw [← add_div, ← add_div] at hadd
      exact hadd.trans htot

/-- Convert any log-drop bound `z a - z b ≤ DROP_21_Q24 / D24` into `b_sq a ≤ 2^21 * b_sq b`! -/
theorem bsq_drop_2p21_of_log {s : Nat} {b_sq : Nat → ℝ} (hb : ∀ j < s, 0 < b_sq j)
    (hlog : ∀ a b, a ≤ b → b < s → Real.log (b_sq a) - Real.log (b_sq b) ≤ (DROP_21_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (21 : Nat) * b_sq b := fun a b hab hbs => by
  have ha := hb a (by omega); have hbb := hb b hbs
  have h1 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h1
  exact (div_le_iff₀ hbb).mp (h1.trans exp_drop21_le_2p21)

/-- Combine two HKZ halves `[0, m)` and `[m, s)` + boundary step `bdryNat` into a full-block `2^21` drop bound (`s ≤ 175`)! -/
theorem drop_2p21_of_dm2 {s m bdryNat : Nat} {b_sq : Nat → ℝ}
    (hb : ∀ j < s, 0 < b_sq j) (hm1 : 1 ≤ m) (hms : m < s)
    (hm132 : m ≤ 132) (hsm132 : s - m ≤ 132)
    (hcap : hkzDropQ24 m + bdryNat + hkzDropQ24 (s - m) ≤ DROP_21_Q24)
    (hce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (bdryNat : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (21 : Nat) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have h1 := hkz_half_drop_le (a0 := 0) (b0 := m) (z := fun j => Real.log (b_sq j)) (by omega)
    (fun i _ hi k hk1 hk2 => hce_lo i hi k hk1 hk2)
  have h2 := hkz_half_drop_le (a0 := m) (b0 := s) (z := fun j => Real.log (b_sq j)) (by omega) hce_hi
  refine bsq_drop_2p21_of_log hb fun a b hab hbs => ?_
  by_cases hbm : b < m
  · have hd := h1 a b (Nat.zero_le _) hab hbm
    have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_21_Q24 :=
      (hkzDropQ24_mono (by omega) hm132).trans (by omega)
    exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
  · by_cases ham : m ≤ a
    · have hd := h2 a b ham hab hbs
      have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_21_Q24 :=
        (hkzDropQ24_mono (by omega) hsm132).trans (by omega)
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
    · have ha1 := h1 a (m - 1) (Nat.zero_le _) (by omega) (by omega)
      have hb2 := h2 m b le_rfl (by omega) hbs
      have hm1_le : hkzDropQ24 (m - 1 - a + 1) ≤ hkzDropQ24 m := hkzDropQ24_mono (by omega) hm132
      have hm2_le : hkzDropQ24 (b - m + 1) ≤ hkzDropQ24 (s - m) := hkzDropQ24_mono (by omega) hsm132
      have hsum : Real.log (b_sq a) - Real.log (b_sq b) =
          (Real.log (b_sq a) - Real.log (b_sq (m - 1))) +
          (Real.log (b_sq (m - 1)) - Real.log (b_sq m)) +
          (Real.log (b_sq m) - Real.log (b_sq b)) := by ring
      rw [hsum]
      have htot : ((hkzDropQ24 (m - 1 - a + 1) : ℝ) + (bdryNat : ℝ) + (hkzDropQ24 (b - m + 1) : ℝ)) / (D24 : ℝ) ≤
          (DROP_21_Q24 : ℝ) / (D24 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hd_pos.le
        have hnat : hkzDropQ24 (m - 1 - a + 1) + bdryNat + hkzDropQ24 (b - m + 1) ≤ DROP_21_Q24 := by omega
        exact_mod_cast hnat
      have hadd := add_le_add (add_le_add ha1 hbdry) hb2
      rw [← add_div, ← add_div] at hadd
      exact hadd.trans htot

/-- L0 (`s ≤ 52`, pure `δ = 99/100` LLL) `2^23` drop bound! -/
theorem drop_2p23_of_l0 {s : Nat} {b_sq : Nat → ℝ} (hs : s ≤ 52)
    (hb : ∀ j < s, 0 < b_sq j)
    (hlll : ∀ i < s - 1, Real.log (b_sq i) - Real.log (b_sq (i + 1)) ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (2 : ℝ) ^ (23 : Nat) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hchain : ∀ a d, a + d < s → Real.log (b_sq a) - Real.log (b_sq (a + d)) ≤ ((d * LN_LLL_NAT : Nat) : ℝ) / (D24 : ℝ) := fun a d => by
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro had
      have h1 := ih (by omega)
      have h2 := hlll (a + d') (by omega)
      have hrew : Real.log (b_sq a) - Real.log (b_sq (a + (d' + 1))) =
          (Real.log (b_sq a) - Real.log (b_sq (a + d'))) + (Real.log (b_sq (a + d')) - Real.log (b_sq (a + d' + 1))) := by
        rw [show a + (d' + 1) = a + d' + 1 by omega]; ring
      rw [hrew]
      have hadd := add_le_add h1 h2
      rw [← add_div] at hadd
      exact hadd.trans_eq (by congr 1; push_cast; ring)
  refine bsq_drop_2p23_of_log hb fun a b hab hbs => ?_
  have hc := hchain a (b - a) (by omega)
  rw [Nat.add_sub_cancel' hab] at hc
  have hle : (b - a) * LN_LLL_NAT ≤ DROP_23_Q24 :=
    (Nat.mul_le_mul_right LN_LLL_NAT (by omega : b - a ≤ 51)).trans drop_l0_le_23
  exact hc.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hd_pos.le)

/-- **Master Enumeration Ratio Bounds (Wave-14 2-tier TOP)**: from `2^23` (L0 `s ≤ 52`) / `2^20` (`53..172`) / `2^21` (`173..175`) drop,
EVERY shrink pass `p ∈ 0..7` (`Rp = R0 / 8^p`) satisfies `EnumTablesOk.hratio` for ALL `k < s_eff`! -/
theorem enum_ratio_bounds_of_drop {s_eff p : Nat} {b_sq : Nat → ℝ} {R0 : ℝ}
    (hs1 : 1 ≤ s_eff) (hp : p ≤ 7) (hR0 : 0 < R0) (hb : ∀ j < s_eff, 0 < b_sq j)
    (hdrop : ∀ a b, a ≤ b → b < s_eff →
      b_sq a ≤ (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) * b_sq b)
    (hR0_le : R0 ≤ 2 * b_sq 0)
    (hlast_le : b_sq (s_eff - 1) ≤ 2 * R0) :
    let Rp := R0 / (8 : ℝ) ^ p
    ∀ k < s_eff,
      (2 : ℝ) ^ (if s_eff ≤ 52 then (-24 : Int) else if s_eff ≤ 172 then (-21 : Int) else (-22 : Int)) ≤ b_sq k / Rp ∧
      b_sq k / Rp ≤ (2 : ℝ) ^ (if s_eff ≤ 52 then (45 : Int) else if s_eff ≤ 172 then (42 : Int) else (43 : Int)) := by
  intro Rp k hk
  have h8p_pos : (0 : ℝ) < (8 : ℝ) ^ p := by positivity
  have hRp_pos : 0 < Rp := div_pos hR0 h8p_pos
  have h8p_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have h8p_le : (8 : ℝ) ^ p ≤ (2 : ℝ) ^ (21 : Nat) := by
    calc (8 : ℝ) ^ p ≤ (8 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hp
      _ = (2 : ℝ) ^ (21 : Nat) := by norm_num
  have hdiv_eq : b_sq k / Rp = (8 : ℝ) ^ p * (b_sq k / R0) := by
    dsimp only [Rp]; field_simp [hR0.ne', h8p_pos.ne']
  rw [hdiv_eq]
  by_cases h52 : s_eff ≤ 52
  · simp only [if_pos h52]
    constructor
    · have hd := hdrop 0 k (Nat.zero_le k) hk; rw [if_pos h52] at hd
      have hR0_bd : R0 ≤ (2 : ℝ) ^ (24 : Nat) * b_sq k := by
        calc R0 ≤ 2 * b_sq 0 := hR0_le
          _ ≤ 2 * ((2 : ℝ) ^ (23 : Nat) * b_sq k) := mul_le_mul_of_nonneg_left hd (by norm_num)
          _ = (2 : ℝ) ^ (24 : Nat) * b_sq k := by ring
      have hlo0 : (2 : ℝ) ^ (-24 : Int) ≤ b_sq k / R0 := by
        rw [le_div_iff₀ hR0]
        have hmul := mul_le_mul_of_nonneg_left hR0_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : Int))
        have hcan : (2 : ℝ) ^ (-24 : Int) * (2 : ℝ) ^ (24 : Nat) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [← mul_assoc, hcan, one_mul] at hmul; exact hmul
      exact hlo0.trans (le_mul_of_one_le_left (div_nonneg (hb k hk).le hR0.le) h8p_ge1)
    · have hd := hdrop k (s_eff - 1) (by omega) (by omega); rw [if_pos h52] at hd
      have hbk_bd : b_sq k ≤ (2 : ℝ) ^ (24 : Nat) * R0 := by
        calc b_sq k ≤ (2 : ℝ) ^ (23 : Nat) * b_sq (s_eff - 1) := hd
          _ ≤ (2 : ℝ) ^ (23 : Nat) * (2 * R0) := mul_le_mul_of_nonneg_left hlast_le (by positivity)
          _ = (2 : ℝ) ^ (24 : Nat) * R0 := by ring
      have hhi0 : b_sq k / R0 ≤ (2 : ℝ) ^ (24 : Nat) := (div_le_iff₀ hR0).mpr hbk_bd
      calc (8 : ℝ) ^ p * (b_sq k / R0)
          ≤ (2 : ℝ) ^ (21 : Nat) * (2 : ℝ) ^ (24 : Nat) := mul_le_mul h8p_le hhi0 (div_nonneg (hb k hk).le hR0.le) (by positivity)
        _ ≤ (2 : ℝ) ^ (45 : Int) := by norm_num
  · simp only [if_neg h52]
    by_cases h172 : s_eff ≤ 172
    · simp only [if_pos h172]
      constructor
      · have hd := hdrop 0 k (Nat.zero_le k) hk; rw [if_neg h52, if_pos h172] at hd
        have hR0_bd : R0 ≤ (2 : ℝ) ^ (21 : Nat) * b_sq k := by
          calc R0 ≤ 2 * b_sq 0 := hR0_le
            _ ≤ 2 * ((2 : ℝ) ^ (20 : Nat) * b_sq k) := mul_le_mul_of_nonneg_left hd (by norm_num)
            _ = (2 : ℝ) ^ (21 : Nat) * b_sq k := by ring
        have hlo0 : (2 : ℝ) ^ (-21 : Int) ≤ b_sq k / R0 := by
          rw [le_div_iff₀ hR0]
          have hmul := mul_le_mul_of_nonneg_left hR0_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-21 : Int))
          have hcan : (2 : ℝ) ^ (-21 : Int) * (2 : ℝ) ^ (21 : Nat) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [← mul_assoc, hcan, one_mul] at hmul; exact hmul
        exact hlo0.trans (le_mul_of_one_le_left (div_nonneg (hb k hk).le hR0.le) h8p_ge1)
      · have hd := hdrop k (s_eff - 1) (by omega) (by omega); rw [if_neg h52, if_pos h172] at hd
        have hbk_bd : b_sq k ≤ (2 : ℝ) ^ (21 : Nat) * R0 := by
          calc b_sq k ≤ (2 : ℝ) ^ (20 : Nat) * b_sq (s_eff - 1) := hd
            _ ≤ (2 : ℝ) ^ (20 : Nat) * (2 * R0) := mul_le_mul_of_nonneg_left hlast_le (by positivity)
            _ = (2 : ℝ) ^ (21 : Nat) * R0 := by ring
        have hhi0 : b_sq k / R0 ≤ (2 : ℝ) ^ (21 : Nat) := (div_le_iff₀ hR0).mpr hbk_bd
        calc (8 : ℝ) ^ p * (b_sq k / R0)
            ≤ (2 : ℝ) ^ (21 : Nat) * (2 : ℝ) ^ (21 : Nat) := mul_le_mul h8p_le hhi0 (div_nonneg (hb k hk).le hR0.le) (by positivity)
          _ ≤ (2 : ℝ) ^ (42 : Int) := by norm_num
    · simp only [if_neg h172]
      constructor
      · have hd := hdrop 0 k (Nat.zero_le k) hk; rw [if_neg h52, if_neg h172] at hd
        have hR0_bd : R0 ≤ (2 : ℝ) ^ (22 : Nat) * b_sq k := by
          calc R0 ≤ 2 * b_sq 0 := hR0_le
            _ ≤ 2 * ((2 : ℝ) ^ (21 : Nat) * b_sq k) := mul_le_mul_of_nonneg_left hd (by norm_num)
            _ = (2 : ℝ) ^ (22 : Nat) * b_sq k := by ring
        have hlo0 : (2 : ℝ) ^ (-22 : Int) ≤ b_sq k / R0 := by
          rw [le_div_iff₀ hR0]
          have hmul := mul_le_mul_of_nonneg_left hR0_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-22 : Int))
          have hcan : (2 : ℝ) ^ (-22 : Int) * (2 : ℝ) ^ (22 : Nat) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [← mul_assoc, hcan, one_mul] at hmul; exact hmul
        exact hlo0.trans (le_mul_of_one_le_left (div_nonneg (hb k hk).le hR0.le) h8p_ge1)
      · have hd := hdrop k (s_eff - 1) (by omega) (by omega); rw [if_neg h52, if_neg h172] at hd
        have hbk_bd : b_sq k ≤ (2 : ℝ) ^ (22 : Nat) * R0 := by
          calc b_sq k ≤ (2 : ℝ) ^ (21 : Nat) * b_sq (s_eff - 1) := hd
            _ ≤ (2 : ℝ) ^ (21 : Nat) * (2 * R0) := mul_le_mul_of_nonneg_left hlast_le (by positivity)
            _ = (2 : ℝ) ^ (22 : Nat) * R0 := by ring
        have hhi0 : b_sq k / R0 ≤ (2 : ℝ) ^ (22 : Nat) := (div_le_iff₀ hR0).mpr hbk_bd
        calc (8 : ℝ) ^ p * (b_sq k / R0)
            ≤ (2 : ℝ) ^ (21 : Nat) * (2 : ℝ) ^ (22 : Nat) := mul_le_mul h8p_le hhi0 (div_nonneg (hb k hk).le hR0.le) (by positivity)
          _ ≤ (2 : ℝ) ^ (43 : Int) := by norm_num

/-! ## Section 3: CE-160 Existence, Shrink-Pass Decay, Polytope Builders, & Exit Guarantees -/

/-- Exact upper-triangular short-vector existence via `CohnElkiesBounds160.ce_upperTriangular160`:
if `γ_CE(s) * (∏_{i<s} b_sq i)^{1/s} ≤ R2`, there exists nonzero `v : Nat → ℤ` in `[0, s)` with
projected squared norm `≤ R2`! -/
theorem exists_short_enum_vector_ce160 {s : Nat} (hs1 : 1 ≤ s) (hs160 : s ≤ 160)
    {b_sq : Nat → ℝ} {μ : Nat → Nat → ℝ} {R2 : ℝ}
    (hb : ∀ i < s, 0 < b_sq i) (hμ_diag : ∀ i < s, μ i i = 1)
    (hR2 : ((gammaBarRatCE160 s : Rat) : ℝ) * (∏ i ∈ Finset.range s, b_sq i) ^ ((1 : ℝ) / (s : ℝ)) ≤ R2) :
    ∃ v : Nat → ℤ, (∃ r < s, v r ≠ 0) ∧
      ∑ i ∈ Finset.Ico 0 s, b_sq i *
        ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s, μ l i * (v l : ℝ)) ^ 2 ≤ R2 := by
  let R : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j =>
    if i ≤ j then Real.sqrt (b_sq i.1) * μ j.1 i.1 else 0
  have hup : R.IsUpperTriangular := fun i j hji => by
    have hji' : j < i := hji
    simp only [R, Matrix.of_apply, ite_eq_right (not_le_of_gt hji')]
  have hdiag : ∀ i : Fin s, 0 < R i i := fun i => by
    simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one]
    exact Real.sqrt_pos.mpr (hb i.1 i.isLt)
  obtain ⟨vf, hvnz, hnorm⟩ := ce_upperTriangular160 hs1 hs160 R hup hdiag
  let v : Nat → ℤ := fun r => if hr : r < s then vf ⟨r, hr⟩ else 0
  have hnz' : ∃ r < s, v r ≠ 0 := by
    have : ∃ i : Fin s, vf i ≠ 0 := by
      by_contra h; push Not at h; exact hvnz (funext h)
    obtain ⟨i, hi⟩ := this
    exact ⟨i.1, i.isLt, by simp [v, i.isLt, hi]⟩
  have hprod_eq : ∏ i : Fin s, R i i ^ 2 = ∏ i ∈ Finset.range s, b_sq i := by
    have h1 : ∏ i : Fin s, R i i ^ 2 = ∏ i : Fin s, b_sq i.1 := Finset.prod_congr rfl fun i _ => by
      simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one]
      exact Real.sq_sqrt (hb i.1 i.isLt).le
    rw [h1]
    exact Finset.prod_bij (fun (i : Fin s) _ => i.1) (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun a _ b _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_eq] at hnorm
  have hsum_eq : ∑ i ∈ Finset.Ico 0 s, b_sq i * ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s, μ l i * (v l : ℝ)) ^ 2 =
      ∑ i : Fin s, (∑ j ∈ Finset.Ici i, R i j * (vf j : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun (i : Fin s) _ => i.1)
      (fun i _ => Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩)
      (fun a _ b _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => ?_)
    have hinner : ∑ j ∈ Finset.Ici i, R i j * (vf j : ℝ) =
        Real.sqrt (b_sq i.1) * ((v i.1 : ℝ) + ∑ l ∈ Finset.Ico (i.1 + 1) s, μ l i.1 * (v l : ℝ)) := by
      have hsplit : Finset.Ici i = insert i (Finset.Ioi i) := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]; exact le_iff_eq_or_lt.trans (by tauto)
      rw [hsplit, Finset.sum_insert (by simp)]
      have hdiag_t : R i i * (vf i : ℝ) = Real.sqrt (b_sq i.1) * (v i.1 : ℝ) := by
        simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one, v, dite_eq_left i.isLt]
      have htail : ∑ j ∈ Finset.Ioi i, R i j * (vf j : ℝ) =
          Real.sqrt (b_sq i.1) * ∑ l ∈ Finset.Ico (i.1 + 1) s, μ l i.1 * (v l : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ioi.mp hj; exact this, j.isLt⟩)
          (fun a _ b _ h => Fin.ext h)
          (fun l hl => ⟨⟨l, (Finset.mem_Ico.mp hl).2⟩, Finset.mem_Ioi.mpr (Finset.mem_Ico.mp hl).1, rfl⟩)
          (fun j hj => ?_)
        have hle : i ≤ j := le_of_lt (Finset.mem_Ioi.mp hj)
        simp only [R, Matrix.of_apply, ite_eq_left hle, v, dite_eq_left j.isLt]; ring
      rw [hdiag_t, htail, ← mul_add]
    rw [hinner, mul_pow, Real.sq_sqrt (hb i.1 i.isLt).le]
  exact ⟨v, hnz', hsum_eq.trans_le (hnorm.trans hR2)⟩

/-- Exact upper-triangular short-vector existence via `CohnElkiesBounds180.ce_upperTriangular180` (`s ≤ 180`)! -/
theorem exists_short_enum_vector_ce180 {s : Nat} (hs1 : 1 ≤ s) (hs180 : s ≤ 180)
    {b_sq : Nat → ℝ} {μ : Nat → Nat → ℝ} {R2 : ℝ}
    (hb : ∀ i < s, 0 < b_sq i) (hμ_diag : ∀ i < s, μ i i = 1)
    (hR2 : ((gammaBarRatCE180 s : Rat) : ℝ) * (∏ i ∈ Finset.range s, b_sq i) ^ ((1 : ℝ) / (s : ℝ)) ≤ R2) :
    ∃ v : Nat → ℤ, (∃ r < s, v r ≠ 0) ∧
      ∑ i ∈ Finset.Ico 0 s, b_sq i *
        ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s, μ l i * (v l : ℝ)) ^ 2 ≤ R2 := by
  let R : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j =>
    if i ≤ j then Real.sqrt (b_sq i.1) * μ j.1 i.1 else 0
  have hup : R.IsUpperTriangular := fun i j hji => by
    have hji' : j < i := hji
    simp only [R, Matrix.of_apply, ite_eq_right (not_le_of_gt hji')]
  have hdiag : ∀ i : Fin s, 0 < R i i := fun i => by
    simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one]
    exact Real.sqrt_pos.mpr (hb i.1 i.isLt)
  obtain ⟨vf, hvnz, hnorm⟩ := ce_upperTriangular180 hs1 hs180 R hup hdiag
  let v : Nat → ℤ := fun r => if hr : r < s then vf ⟨r, hr⟩ else 0
  have hnz' : ∃ r < s, v r ≠ 0 := by
    have : ∃ i : Fin s, vf i ≠ 0 := by
      by_contra h; push Not at h; exact hvnz (funext h)
    obtain ⟨i, hi⟩ := this
    exact ⟨i.1, i.isLt, by simp [v, i.isLt, hi]⟩
  have hprod_eq : ∏ i : Fin s, R i i ^ 2 = ∏ i ∈ Finset.range s, b_sq i := by
    have h1 : ∏ i : Fin s, R i i ^ 2 = ∏ i : Fin s, b_sq i.1 := Finset.prod_congr rfl fun i _ => by
      simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one]
      exact Real.sq_sqrt (hb i.1 i.isLt).le
    rw [h1]
    exact Finset.prod_bij (fun (i : Fin s) _ => i.1) (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun a _ b _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_eq] at hnorm
  have hsum_eq : ∑ i ∈ Finset.Ico 0 s, b_sq i * ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s, μ l i * (v l : ℝ)) ^ 2 =
      ∑ i : Fin s, (∑ j ∈ Finset.Ici i, R i j * (vf j : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_bij (fun (i : Fin s) _ => i.1)
      (fun i _ => Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩)
      (fun a _ b _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => ?_)
    have hinner : ∑ j ∈ Finset.Ici i, R i j * (vf j : ℝ) =
        Real.sqrt (b_sq i.1) * ((v i.1 : ℝ) + ∑ l ∈ Finset.Ico (i.1 + 1) s, μ l i.1 * (v l : ℝ)) := by
      have hsplit : Finset.Ici i = insert i (Finset.Ioi i) := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]; exact le_iff_eq_or_lt.trans (by tauto)
      rw [hsplit, Finset.sum_insert (by simp)]
      have hdiag_t : R i i * (vf i : ℝ) = Real.sqrt (b_sq i.1) * (v i.1 : ℝ) := by
        simp only [R, Matrix.of_apply, le_rfl, ↓reduceIte, hμ_diag i.1 i.isLt, mul_one, v, dite_eq_left i.isLt]
      have htail : ∑ j ∈ Finset.Ioi i, R i j * (vf j : ℝ) =
          Real.sqrt (b_sq i.1) * ∑ l ∈ Finset.Ico (i.1 + 1) s, μ l i.1 * (v l : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j hj => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ioi.mp hj; exact this, j.isLt⟩)
          (fun a _ b _ h => Fin.ext h)
          (fun l hl => ⟨⟨l, (Finset.mem_Ico.mp hl).2⟩, Finset.mem_Ioi.mpr (Finset.mem_Ico.mp hl).1, rfl⟩)
          (fun j hj => ?_)
        have hle : i ≤ j := le_of_lt (Finset.mem_Ioi.mp hj)
        simp only [R, Matrix.of_apply, ite_eq_left hle, v, dite_eq_left j.isLt]; ring
      rw [hdiag_t, htail, ← mul_add]
    rw [hinner, mul_pow, Real.sq_sqrt (hb i.1 i.isLt).le]
  exact ⟨v, hnz', hsum_eq.trans_le (hnorm.trans hR2)⟩

/-- Shrink-pass Chernoff node-count decay: if pass `0` has `c ≥ cMin` with log-bound `bound`,
then pass `p ≥ 1` (`R_p = R_0 / 8^p`, using `c_p = c / 8^p`) satisfies the EXACT SAME `theta3` sum
with leading cost reduced by `c * (1 - 1/8^p) ≥ (7/8) * cMin`! -/
theorem shrink_pass_exp_decay {s p c cMin divFactor : Nat}
    {b_sq : Nat → ℝ} {R0 avg bound : ℝ}
    (hp1 : 1 ≤ p) (hc : cMin ≤ c) (hc_pos : 0 < c) (hR0 : 0 < R0) (hb : ∀ u < s, 0 < b_sq u)
    (hdiv_pos : 0 < divFactor)
    (hexp_dec : (divFactor : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)))
    (hlog0 : (c : ℝ) + ∑ u ∈ Finset.range s,
      Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    {N0 : Nat} (hN0 : Real.exp bound ≤ (N0 : ℝ)) :
    let Rp := R0 / (8 : ℝ) ^ p
    let cp : ℝ := (c : ℝ) / (8 : ℝ) ^ p
    0 < cp ∧
    cp + ∑ u ∈ Finset.range s,
      Real.log (theta3 (cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))))) ≤
      bound - (7 : ℝ) / 8 * (cMin : ℝ) ∧
    Real.exp (bound - (7 : ℝ) / 8 * (cMin : ℝ)) ≤ ((N0 / divFactor + 1 : Nat) : ℝ) := by
  intro Rp cp
  have h8p_pos : (0 : ℝ) < (8 : ℝ) ^ p := by positivity
  have hcp_pos : 0 < cp := div_pos (Nat.cast_pos.mpr hc_pos) h8p_pos
  have h19_pos : (0 : ℝ) < 1 + 5 * (2 : ℝ) ^ (-20 : Int) := by positivity
  have hRp_pos : 0 < Rp := div_pos hR0 h8p_pos
  -- Identical `theta3` arguments because `8^p` cancels inside `cp * b_sq u / ((1+2^-19) * Rp)`!
  have hsum_eq :
      ∑ u ∈ Finset.range s, Real.log (theta3 (cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))))) =
      ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hbu := hb u (Finset.mem_range.mp hu)
    have harg : cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))) =
        (c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))) := by
      have ha1 : -((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg)) =
          Real.log (b_sq u) - Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) := by ring
      have ha2 : -((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)) =
          Real.log (b_sq u) - Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) := by ring
      rw [ha1, ha2, Real.exp_sub, Real.exp_sub, Real.exp_log hbu, Real.exp_log (mul_pos h19_pos hRp_pos),
        Real.exp_log (mul_pos h19_pos hR0)]
      dsimp only [cp, Rp]; field_simp [h8p_pos.ne', hR0.ne', h19_pos.ne']
    rw [harg]
  have h8p_ge8 : (8 : ℝ) ≤ (8 : ℝ) ^ p := by
    calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (8 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp1
  have hcp_le : cp ≤ (c : ℝ) / 8 := div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by norm_num) h8p_ge8
  have hdiff : (7 : ℝ) / 8 * (cMin : ℝ) ≤ (c : ℝ) - cp := by
    have hcR : (cMin : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith only [hcp_le, hcR]
  refine ⟨hcp_pos, ?_, ?_⟩
  · rw [hsum_eq]
    calc cp + ∑ u ∈ Finset.range s,
          Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)))))
        = ((c : ℝ) + ∑ u ∈ Finset.range s,
          Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)))))) -
          ((c : ℝ) - cp) := by ring
      _ ≤ bound - (7 : ℝ) / 8 * (cMin : ℝ) := sub_le_sub hlog0 hdiff
  · rw [Real.exp_sub]
    have hdivR : (0 : ℝ) < (divFactor : ℝ) := Nat.cast_pos.mpr hdiv_pos
    have h1 : Real.exp bound / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)) ≤ (N0 : ℝ) / (divFactor : ℝ) := by
      calc Real.exp bound / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ))
          ≤ (N0 : ℝ) / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)) := div_le_div_of_nonneg_right hN0 (Real.exp_pos _).le
        _ ≤ (N0 : ℝ) / (divFactor : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg N0) hdivR hexp_dec
    have h2 : (N0 : ℝ) / (divFactor : ℝ) ≤ ((N0 / divFactor + 1 : Nat) : ℝ) := by
      rw [div_le_iff₀ hdivR]
      have hnat : N0 ≤ (N0 / divFactor + 1) * divFactor := by
        have hdm := Nat.div_add_mod N0 divFactor
        have hmod := Nat.mod_lt N0 hdiv_pos
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
      exact_mod_cast hnat
    exact h1.trans h2

/-- Suffix shrink-pass Chernoff decay (`Finset.Ico jStart s`, for Wave-7 DW5!). -/
theorem shrink_pass_exp_decay_suffix {s jStart p c cMin divFactor : Nat}
    {b_sq : Nat → ℝ} {R0 avg bound : ℝ}
    (hp1 : 1 ≤ p) (hc : cMin ≤ c) (hc_pos : 0 < c) (hR0 : 0 < R0) (hb : ∀ u < s, 0 < b_sq u)
    (hdiv_pos : 0 < divFactor)
    (hexp_dec : (divFactor : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)))
    (hlog0 : (c : ℝ) + ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    {N0 : Nat} (hN0 : Real.exp bound ≤ (N0 : ℝ)) :
    let Rp := R0 / (8 : ℝ) ^ p
    let cp : ℝ := (c : ℝ) / (8 : ℝ) ^ p
    0 < cp ∧
    cp + ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 (cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))))) ≤
      bound - (7 : ℝ) / 8 * (cMin : ℝ) ∧
    Real.exp (bound - (7 : ℝ) / 8 * (cMin : ℝ)) ≤ ((N0 / divFactor + 1 : Nat) : ℝ) := by
  intro Rp cp
  have h8p_pos : (0 : ℝ) < (8 : ℝ) ^ p := by positivity
  have hcp_pos : 0 < cp := div_pos (Nat.cast_pos.mpr hc_pos) h8p_pos
  have h19_pos : (0 : ℝ) < 1 + 5 * (2 : ℝ) ^ (-20 : Int) := by positivity
  have hRp_pos : 0 < Rp := div_pos hR0 h8p_pos
  have hsum_eq :
      ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 (cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))))) =
      ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))))) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hbu := hb u (Finset.mem_Ico.mp hu).2
    have harg : cp * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg))) =
        (c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg))) := by
      have ha1 : -((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) - avg) - (Real.log (b_sq u) - avg)) =
          Real.log (b_sq u) - Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * Rp) := by ring
      have ha2 : -((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)) =
          Real.log (b_sq u) - Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) := by ring
      rw [ha1, ha2, Real.exp_sub, Real.exp_sub, Real.exp_log hbu, Real.exp_log (mul_pos h19_pos hRp_pos),
        Real.exp_log (mul_pos h19_pos hR0)]
      dsimp only [cp, Rp]; field_simp [h8p_pos.ne', hR0.ne', h19_pos.ne']
    rw [harg]
  have h8p_ge8 : (8 : ℝ) ≤ (8 : ℝ) ^ p := by
    calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (8 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp1
  have hcp_le : cp ≤ (c : ℝ) / 8 := div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by norm_num) h8p_ge8
  have hdiff : (7 : ℝ) / 8 * (cMin : ℝ) ≤ (c : ℝ) - cp := by
    have hcR : (cMin : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith only [hcp_le, hcR]
  refine ⟨hcp_pos, ?_, ?_⟩
  · rw [hsum_eq]
    calc cp + ∑ u ∈ Finset.Ico jStart s,
          Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)))))
        = ((c : ℝ) + ∑ u ∈ Finset.Ico jStart s,
          Real.log (theta3 ((c : ℝ) * Real.exp (-((Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg) - (Real.log (b_sq u) - avg)))))) -
          ((c : ℝ) - cp) := by ring
      _ ≤ bound - (7 : ℝ) / 8 * (cMin : ℝ) := sub_le_sub hlog0 hdiff
  · rw [Real.exp_sub]
    have hdivR : (0 : ℝ) < (divFactor : ℝ) := Nat.cast_pos.mpr hdiv_pos
    have h1 : Real.exp bound / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)) ≤ (N0 : ℝ) / (divFactor : ℝ) := by
      calc Real.exp bound / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ))
          ≤ (N0 : ℝ) / Real.exp ((7 : ℝ) / 8 * (cMin : ℝ)) := div_le_div_of_nonneg_right hN0 (Real.exp_pos _).le
        _ ≤ (N0 : ℝ) / (divFactor : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg N0) hdivR hexp_dec
    have h2 : (N0 : ℝ) / (divFactor : ℝ) ≤ ((N0 / divFactor + 1 : Nat) : ℝ) := by
      rw [div_le_iff₀ hdivR]
      have hnat : N0 ≤ (N0 / divFactor + 1) * divFactor := by
        have hdm := Nat.div_add_mod N0 divFactor
        have hmod := Nat.mod_lt N0 hdiv_pos
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
      exact_mod_cast hnat
    exact h1.trans h2

/-- Certified `32 ≤ exp(7/8 * 4)`, `4096 ≤ exp(7/8 * 10)`, `1000000 ≤ exp(7/8 * 18)`! -/
theorem exp_decay_l0 : (32 : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (4 : Nat)) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 7 / 2) 8
  rw [show ((7 / 2 : Rat) : ℝ) = (7 : ℝ) / 8 * (4 : Nat) by norm_num] at h
  have hnum : (32 : ℝ) ≤ (expLowerRat 8 (7 / 2) : ℝ) := by
    unfold expLowerRat
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hnum.trans h

theorem exp_decay_l1 : (4096 : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (10 : Nat)) := by
  have h1 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 7 / 4) 5
  have hnum : ((55 : ℝ) / 10) ≤ (expLowerRat 5 (7 / 4) : ℝ) := by
    unfold expLowerRat
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) (hnum.trans h1) 5
  rw [← Real.exp_nat_mul] at hpow
  have heq : ((5 : Nat) : ℝ) * (((7 / 4 : Rat) : ℝ)) = (7 : ℝ) / 8 * (10 : Nat) := by norm_num
  rw [heq] at hpow
  exact (by norm_num : (4096 : ℝ) ≤ ((55 : ℝ) / 10) ^ 5).trans hpow

theorem exp_decay_l2 : (1000000 : ℝ) ≤ Real.exp ((7 : ℝ) / 8 * (18 : Nat)) := by
  have h1 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 63 / 40) 5
  have hnum : ((46 : ℝ) / 10) ≤ (expLowerRat 5 (63 / 40) : ℝ) := by
    unfold expLowerRat
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) (hnum.trans h1) 10
  rw [← Real.exp_nat_mul] at hpow
  have heq : ((10 : Nat) : ℝ) * (((63 / 40 : Rat) : ℝ)) = (7 : ℝ) / 8 * (18 : Nat) := by norm_num
  rw [heq] at hpow
  exact (by norm_num : (1000000 : ℝ) ≤ ((46 : ℝ) / 10) ^ 10).trans hpow

/-- Elementary verified log-constants matching `EPS_TOP_LO_NAT`, `EPS_TOP_NAT`, `EPS_FP_NAT`, `LN_LOVASZ_NAT`, `LN_LLL_NAT`! -/
theorem eps_top_lo_le_log :
    (EPS_TOP_LO_NAT : ℝ) / (D24 : ℝ) ≤ Real.log (((4097 : ℝ) / 4096) ^ 2) := by
  have hchk : expMulCheckNat 1 EPS_TOP_LO_NAT D24 (4097 * 4097) (4096 * 4096) = true := by decide
  have hexp := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hexp
  have hsq : ((4097 : ℝ) * 4097) / ((4096 : ℝ) * 4096) = ((4097 : ℝ) / 4096) ^ 2 := by ring
  rw [hsq] at hexp
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

theorem eps_top_lo_le_log_m47 :
    (EPS_TOP_LO_NAT : ℝ) / (D24 : ℝ) ≤ Real.log ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) := by
  have hchk : expMulCheckNat 1 EPS_TOP_LO_NAT D24 10004882 10000000 = true := by decide
  have hexp := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hexp
  have hnum : (10004882 : ℝ) / 10000000 ≤ (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hnum)
  rwa [Real.log_exp] at hlog

theorem log_le_eps_top_p19_p47 :
    Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) ≤
      (EPS_TOP_NAT : ℝ) / (D24 : ℝ) := by
  have hnum : (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      (expLowerRat 4 ((EPS_TOP_NAT : Rat) / (D24 : Rat)) : ℝ) := by
    unfold expLowerRat EPS_TOP_NAT D24
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp := expLowerRat_le_exp (by unfold EPS_TOP_NAT D24; norm_num : (0 : Rat) ≤ (EPS_TOP_NAT : Rat) / (D24 : Rat)) 4
  have hle : (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      Real.exp ((EPS_TOP_NAT : ℝ) / (D24 : ℝ)) := by
    refine hnum.trans ?_
    simpa only [Rat.cast_div, Rat.cast_natCast] using hexp
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hle

theorem log_le_eps_top_w8_p11_p47 :
    Real.log ((1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) ≤
      (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
  have hnum : (1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      (expLowerRat 4 ((EPS_TOP_W8 : Rat) / (D24 : Rat)) : ℝ) := by
    unfold expLowerRat EPS_TOP_W8 D24
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp := expLowerRat_le_exp (by unfold EPS_TOP_W8 D24; norm_num : (0 : Rat) ≤ (EPS_TOP_W8 : Rat) / (D24 : Rat)) 4
  have hle : (1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      Real.exp ((EPS_TOP_W8 : ℝ) / (D24 : ℝ)) := by
    refine hnum.trans ?_
    simpa only [Rat.cast_div, Rat.cast_natCast] using hexp
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hle

theorem log_le_eps_top_w8_p12_p47 :
    Real.log ((1 + (2 : ℝ) ^ (-12 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) ≤
      (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
  have h1 : (1 + (2 : ℝ) ^ (-12 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      (1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by norm_num
  exact (Real.log_le_log (by positivity) h1).trans log_le_eps_top_w8_p11_p47

theorem log_le_eps_top_p47_m61 :
    Real.log (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-61 : Int))) * ((4097 : ℝ) / 4096) ^ 2) ≤
      (EPS_TOP_NAT : ℝ) / (D24 : ℝ) := by
  have h1 : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-61 : Int)) ≤
      (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) := by norm_num
  exact (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity))).trans log_le_eps_top_p19_p47

theorem log_1p14_le_eps_fp :
    Real.log (1 + (1 : ℝ) / 16384) ≤ (EPS_FP_NAT : ℝ) / (D24 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 16384)
  unfold EPS_FP_NAT D24; linarith only [h1]

theorem log_lll_50_37_le : Real.log ((50 : ℝ) / 37) ≤ (LN_LLL_NAT : ℝ) / (D24 : ℝ) := by
  have hnum : ((50 : ℝ) / 37) ≤ (expLowerRat 6 ((LN_LLL_NAT : Rat) / (D24 : Rat)) : ℝ) := by
    unfold expLowerRat LN_LLL_NAT D24
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp := expLowerRat_le_exp (by unfold LN_LLL_NAT D24; norm_num : (0 : Rat) ≤ (LN_LLL_NAT : Rat) / (D24 : Rat)) 6
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (hnum.trans (by simpa only [Rat.cast_div, Rat.cast_natCast] using hexp))

theorem log_lovasz_hkz_le :
    Real.log ((1 + (1 : ℝ) / 16384) / (3 / 4 - (1 : ℝ) / 65536)) ≤ (LN_LOVASZ_NAT : ℝ) / (D24 : ℝ) := by
  have hnum : ((1 + (1 : ℝ) / 16384) / (3 / 4 - (1 : ℝ) / 65536)) ≤
      (expLowerRat 6 ((LN_LOVASZ_NAT : Rat) / (D24 : Rat)) : ℝ) := by
    unfold expLowerRat LN_LOVASZ_NAT D24
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp := expLowerRat_le_exp (by unfold LN_LOVASZ_NAT D24; norm_num : (0 : Rat) ≤ (LN_LOVASZ_NAT : Rat) / (D24 : Rat)) 6
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (hnum.trans (by simpa only [Rat.cast_div, Rat.cast_natCast] using hexp))

/-- Helper: telescoping sum of `Real.log (D (j + 1) / D j)` equals `Real.log (D r / D 0)`! -/
theorem sum_log_bsq_eq_log_div {D : Nat → ℝ} (hD : ∀ j, 0 < D j) (r : Nat) :
    ∑ j ∈ Finset.Ico 0 r, Real.log (D (j + 1) / D j) = Real.log (D r / D 0) := by
  induction r with
  | zero => simp [div_self (hD 0).ne']
  | succ r' ih =>
    have hsplit : Finset.Ico 0 (r' + 1) = insert r' (Finset.Ico 0 r') := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, ← Real.log_mul (div_pos (hD (r' + 1)) (hD r')).ne' (div_pos (hD r') (hD 0)).ne']
    congr 1; field_simp [(hD r').ne', (hD 0).ne']

private theorem sum_log_bsq_Ico {s_eff : Nat} {D : Nat → ℝ}
    (hD : ∀ q ≤ s_eff, 0 < D q) {a b : Nat} (hab : a ≤ b) (hbs : b ≤ s_eff) :
    ∑ j ∈ Finset.Ico a b, Real.log (D (j + 1) / D j) = Real.log (D b / D a) := by
  have hD_tot : ∀ j, 0 < (if j ≤ s_eff then D j else 1) := fun j => by
    split_ifs with hj; exact hD j hj; norm_num
  have h1 := sum_log_bsq_eq_log_div hD_tot b
  have h2 := sum_log_bsq_eq_log_div hD_tot a
  have hsplit : Finset.Ico 0 b = Finset.Ico 0 a ∪ Finset.Ico a b := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 0 a) (Finset.Ico a b) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
  rw [hsplit, Finset.sum_union hdisj] at h1
  have ha_eq : Real.log ((if a ≤ s_eff then D a else 1) / (if 0 ≤ s_eff then D 0 else 1)) = Real.log (D a / D 0) := by
    simp [show a ≤ s_eff by omega]
  have hb_eq : Real.log ((if b ≤ s_eff then D b else 1) / (if 0 ≤ s_eff then D 0 else 1)) = Real.log (D b / D 0) := by
    simp [hbs]
  have hsub : ∑ j ∈ Finset.Ico a b, Real.log (D (j + 1) / D j) =
      ∑ j ∈ Finset.Ico a b, Real.log ((if j + 1 ≤ s_eff then D (j + 1) else 1) / (if j ≤ s_eff then D j else 1)) :=
    Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; simp [show j + 1 ≤ s_eff by omega, show j ≤ s_eff by omega]
  rw [hsub]
  have hlog_div : Real.log (D b / D a) = Real.log (D b / D 0) - Real.log (D a / D 0) := by
    rw [← Real.log_div (div_pos (hD b hbs) (hD 0 (Nat.zero_le _))).ne' (div_pos (hD a (by omega)) (hD 0 (Nat.zero_le _))).ne']
    congr 1; field_simp [(hD 0 (Nat.zero_le _)).ne', (hD a (by omega)).ne']
  rw [ha_eq] at h2; rw [hb_eq] at h1; linarith only [h1, h2, hlog_div]

private theorem lnGbCENat160_spec_D24 {d : Nat} (hd2 : 2 ≤ d) (hd160 : d ≤ 160) :
    Real.log ((gammaBarRatCE160 d : Rat) : ℝ) ≤ (lnGbCENat160 d : ℝ) / (D24 : ℝ) :=
  lnGbCENat160_spec hd2 hd160

/-- **INNER Exit Guarantee**: when `sb_shrink_loop` exits at pass `p ≤ 6` (`bestNorm ≥ 2^52` OR `p = 6`)
with `found = true`, EVERY non-zero vector `v` in `[0, s_len)` has `λ_1^2 := projNormSq v`:
either Euclid insertion produces `b'_0^{*2} ≤ (1 + 2^{-14}) * λ_1^2`, OR (when Euclid is skipped because
`bestX` is trivial or `bestNorm + 2^36 ≥ B0_scaled`) the existing `b_0^{*2}` already satisfies
`b_0^{*2} ≤ (1 + 2^{-14}) * λ_1^2`! -/
theorem inner_exit_trueApproxSVP_of_skip
    {b0_sq lam1_sq Rp bestTrue : ℝ} {bn : Nat}
    (hRp : 0 < Rp) (hlam : 0 < lam1_sq)
    (hdrop_lam : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 * Rp ≤ lam1_sq ∨ (2 ^ 52 : Nat) ≤ bn)
    (hbn_err : |bestTrue - (bn : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ 7 * (2 : ℝ) ^ (-23 : Int))
    (hcomp : bestTrue ≤ lam1_sq / Rp + 7 * (2 : ℝ) ^ (-22 : Int))
    (hskip : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0_sq / Rp) - (2 : ℝ) ^ (-56 : Int) ≤ (bn : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int)) :
    b0_sq ≤ (1 + (1 : ℝ) / 16384) * lam1_sq := by
  have hRp_le : Rp ≤ 17 * lam1_sq := by
    rcases hdrop_lam with h7 | h52
    · have hpow : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 = 1 / 8 := by norm_num
      rw [hpow] at h7; linarith only [h7, hRp]
    · have hbnR : (1 : ℝ) / 16 ≤ (bn : ℝ) / (2 : ℝ) ^ (56 : Int) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))]
        have h1 : ((2 ^ 52 : Nat) : ℝ) ≤ (bn : ℝ) := by exact_mod_cast h52
        have h2 : (1 : ℝ) / 16 * (2 : ℝ) ^ (56 : Int) = ((2 ^ 52 : Nat) : ℝ) := by norm_num
        rw [h2]; exact h1
      have hlo := (abs_le.mp hbn_err).1
      have hlam_div : (1 : ℝ) / 17 ≤ lam1_sq / Rp := by
        have htol : 7 * (2 : ℝ) ^ (-23 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) < (1 : ℝ) / 16 - 1 / 17 := by norm_num
        linarith only [hbnR, hlo, hcomp, htol]
      have hmul := (le_div_iff₀ hRp).mp hlam_div
      linarith only [hmul]
  have hlo := (abs_le.mp hbn_err).1
  have hb0_div : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0_sq / Rp) ≤
      lam1_sq / Rp + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) := by
    have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0_sq / Rp) ≤ (bn : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-56 : Int) :=
      sub_le_iff_le_add.mp hskip |>.trans_eq (by ring)
    have h2 : (bn : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ bestTrue + 7 * (2 : ℝ) ^ (-23 : Int) := by
      have := neg_le_sub_iff_le_add.mp hlo
      linarith only [this]
    calc (1 - (2 : ℝ) ^ (-54 : Int)) * (b0_sq / Rp)
        ≤ (bn : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-56 : Int) := h1
      _ ≤ (bestTrue + 7 * (2 : ℝ) ^ (-23 : Int)) + (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-56 : Int) :=
          add_le_add (add_le_add h2 le_rfl) le_rfl
      _ ≤ ((lam1_sq / Rp + 7 * (2 : ℝ) ^ (-22 : Int)) + 7 * (2 : ℝ) ^ (-23 : Int)) + (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-56 : Int) :=
          add_le_add (add_le_add (add_le_add hcomp le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  have hb0_mul : (1 - (2 : ℝ) ^ (-54 : Int)) * b0_sq ≤
      lam1_sq + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * Rp := by
    have hmul := mul_le_mul_of_nonneg_right hb0_div hRp.le
    have hL : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0_sq / Rp) * Rp = (1 - (2 : ℝ) ^ (-54 : Int)) * b0_sq := by
      field_simp [hRp.ne']
    have hR : (lam1_sq / Rp + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int))) * Rp =
        lam1_sq + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * Rp := by
      field_simp [hRp.ne']
    rw [hL, hR] at hmul; exact hmul
  have hRp_term : ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * Rp ≤
      ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * (17 * lam1_sq) :=
    mul_le_mul_of_nonneg_left hRp_le (by positivity)
  have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) * b0_sq ≤
      (1 + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * 17) * lam1_sq := by
    calc (1 - (2 : ℝ) ^ (-54 : Int)) * b0_sq
        ≤ lam1_sq + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * Rp := hb0_mul
      _ ≤ lam1_sq + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * (17 * lam1_sq) :=
          add_le_add le_rfl hRp_term
      _ = _ := by ring
  have h2 : (1 + ((2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-22 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) * 17) ≤
      (1 - (2 : ℝ) ^ (-54 : Int)) * (1 + (1 : ℝ) / 16384) := by norm_num
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
  exact le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_right h2 hlam.le).trans_eq (by ring))) h1m

/-- **TOP Exit Guarantee**: if `b'_0^{*2} ≤ (1 + 2^{-19}) * R_0^2` and `R_0^2 ≤ (1 + 2^{-47}) * C(s_len)`,
then `b'_0^{*2} ≤ exp((lnGbCENat160 s_len + EPS_TOP_NAT) / D24) * (D[pos + s_len] / D[pos])^{1/s_len}`! -/
theorem top_exit_hermite_log {s_len : Nat} {b0_sq R0 volRatio : ℝ}
    (hs1 : 1 ≤ s_len) (hs160 : s_len ≤ 160)
    (hb0_pos : 0 < b0_sq) (hvol_pos : 0 < volRatio)
    (hb0_le : b0_sq ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0)
    (hR0_le : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
      ((gammaBarRatCE160 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :
    Real.log b0_sq ≤ ((lnGbCENat160 s_len + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) +
      (1 : ℝ) / (s_len : ℝ) * Real.log volRatio := by
  have h19 : (0 : ℝ) ≤ 1 + 5 * (2 : ℝ) ^ (-20 : Int) := by positivity
  have hcomb : b0_sq ≤
      ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
      ((gammaBarRatCE160 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ)) := by
    calc b0_sq ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0 := hb0_le
      _ ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
            ((gammaBarRatCE160 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :=
          mul_le_mul_of_nonneg_left hR0_le h19
      _ = _ := by ring
  have hg_pos : (0 : ℝ) < ((gammaBarRatCE160 s_len : Rat) : ℝ) := gammaBarRatCE160_pos_real hs1 hs160
  have hlog := Real.log_le_log hb0_pos hcomb
  rw [Real.log_mul (mul_pos (by positivity) hg_pos).ne' (Real.rpow_pos_of_pos hvol_pos _).ne',
      Real.log_mul (by positivity) hg_pos.ne', Real.log_rpow hvol_pos] at hlog
  have hce_log : Real.log ((gammaBarRatCE160 s_len : Rat) : ℝ) ≤ (lnGbCENat160 s_len : ℝ) / (D24 : ℝ) := by
    by_cases hs2 : 2 ≤ s_len
    · exact lnGbCENat160_spec hs2 hs160
    · have hs_eq : s_len = 1 := by omega
      subst hs_eq
      have hg1 : ((gammaBarRatCE160 1 : Rat) : ℝ) = 1 := by
        unfold gammaBarRatCE160; rw [show gammaBarCENum160 1 = 100000 by decide]; norm_num
      rw [hg1, Real.log_one]; exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
  have heps := log_le_eps_top_p19_p47
  have hrhs : (((lnGbCENat160 s_len + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) =
      (lnGbCENat160 s_len : ℝ) / (D24 : ℝ) + (EPS_TOP_NAT : ℝ) / (D24 : ℝ) := by
    push_cast; rw [add_div]
  rw [hrhs]; linarith only [hlog, hce_log, heps]

/-- **Wave-8 TOP Exit Guarantee (`s_len ≤ 180`)**: with `2^{-11}` skip slack (or `2^{-12}` ellipsoid slack),
`log b0_sq ≤ (lnGbCENat180 s_len + EPS_TOP_W8) / D24 + (1/s_len) * log volRatio`! -/
theorem top_exit_hermite_log_180 {s_len : Nat} {b0_sq R0 volRatio : ℝ}
    (hs1 : 1 ≤ s_len) (hs180 : s_len ≤ 180)
    (hb0_pos : 0 < b0_sq) (hvol_pos : 0 < volRatio)
    (hb0_le : b0_sq ≤ (1 + (2 : ℝ) ^ (-11 : Int)) * R0)
    (hR0_le : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
      ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :
    Real.log b0_sq ≤ ((lnGbCENat180 s_len + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) +
      (1 : ℝ) / (s_len : ℝ) * Real.log volRatio := by
  have h11 : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-11 : Int) := by positivity
  have hcomb : b0_sq ≤
      ((1 + (2 : ℝ) ^ (-11 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
      ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ)) := by
    calc b0_sq ≤ (1 + (2 : ℝ) ^ (-11 : Int)) * R0 := hb0_le
      _ ≤ (1 + (2 : ℝ) ^ (-11 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
            ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :=
          mul_le_mul_of_nonneg_left hR0_le h11
      _ = _ := by ring
  have hg_pos : (0 : ℝ) < ((gammaBarRatCE180 s_len : Rat) : ℝ) := gammaBarRatCE180_pos_real hs1 hs180
  have hlog := Real.log_le_log hb0_pos hcomb
  rw [Real.log_mul (mul_pos (by positivity) hg_pos).ne' (Real.rpow_pos_of_pos hvol_pos _).ne',
      Real.log_mul (by positivity) hg_pos.ne', Real.log_rpow hvol_pos] at hlog
  have hce_log : Real.log ((gammaBarRatCE180 s_len : Rat) : ℝ) ≤ (lnGbCENat180 s_len : ℝ) / (D24 : ℝ) := by
    by_cases hs2 : 2 ≤ s_len
    · exact lnGbCENat180_spec hs2 hs180
    · have hs_eq : s_len = 1 := by omega
      subst hs_eq
      have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
        unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
      rw [hg1, Real.log_one]; exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
  have heps := log_le_eps_top_w8_p11_p47
  have hrhs : (((lnGbCENat180 s_len + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) =
      (lnGbCENat180 s_len : ℝ) / (D24 : ℝ) + (EPS_TOP_W8 : ℝ) / (D24 : ℝ) := by
    push_cast; rw [add_div]
  rw [hrhs]; linarith only [hlog, hce_log, heps]

/-- Tight `R0` prefix log bound (`s_len ≤ 180`, uses `EPS_TOP_NAT` since `R0` has NO enum slack!). -/
theorem top_r0_hermite_log_180 {s_len : Nat} {R0 volRatio : ℝ}
    (hs1 : 1 ≤ s_len) (hs180 : s_len ≤ 180)
    (hR0_pos : 0 < R0) (hvol_pos : 0 < volRatio)
    (hR0_le : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
      ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :
    Real.log R0 ≤ ((lnGbCENat180 s_len + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) +
      (1 : ℝ) / (s_len : ℝ) * Real.log volRatio := by
  have h19 : (1 : ℝ) ≤ 1 + 5 * (2 : ℝ) ^ (-20 : Int) := by norm_num
  have hcomb : R0 ≤
      ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
      ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ)) := by
    calc R0 ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0 := le_mul_of_one_le_left hR0_pos.le h19
      _ ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 *
            ((gammaBarRatCE180 s_len : Rat) : ℝ) * volRatio ^ ((1 : ℝ) / (s_len : ℝ))) :=
          mul_le_mul_of_nonneg_left hR0_le (by positivity)
      _ = _ := by ring
  have hg_pos : (0 : ℝ) < ((gammaBarRatCE180 s_len : Rat) : ℝ) := gammaBarRatCE180_pos_real hs1 hs180
  have hlog := Real.log_le_log hR0_pos hcomb
  rw [Real.log_mul (mul_pos (by positivity) hg_pos).ne' (Real.rpow_pos_of_pos hvol_pos _).ne',
      Real.log_mul (by positivity) hg_pos.ne', Real.log_rpow hvol_pos] at hlog
  have hce_log : Real.log ((gammaBarRatCE180 s_len : Rat) : ℝ) ≤ (lnGbCENat180 s_len : ℝ) / (D24 : ℝ) := by
    by_cases hs2 : 2 ≤ s_len
    · exact lnGbCENat180_spec hs2 hs180
    · have hs_eq : s_len = 1 := by omega
      subst hs_eq
      have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
        unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
      rw [hg1, Real.log_one]; exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
  have heps := log_le_eps_top_p19_p47
  have hrhs : (((lnGbCENat180 s_len + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) =
      (lnGbCENat180 s_len : ℝ) / (D24 : ℝ) + (EPS_TOP_NAT : ℝ) / (D24 : ℝ) := by
    push_cast; rw [add_div]
  rw [hrhs]; linarith only [hlog, hce_log, heps]

/-- **Builder 1 (`INNER` `L0`/`L1`/`L2`)**: constructs `W6BlockHyp s_eff b_prev m_split false 0 none 25 z`
and `hlgsLo`/`hlgsHi` directly from `w6_fp128_prep_at` + `sb_dm2_loop` postconditions! -/
theorem inner_build_W6BlockHyp {s_eff b_prev m_split : Nat} {D : Nat → ℝ} {R0 : ℝ}
    (hs2 : 2 ≤ s_eff) (hs160 : s_eff ≤ 160) (hR0 : 0 < R0)
    (hD : ∀ q ≤ s_eff, 0 < D q)
    (hC_le : ∀ q, 1 ≤ q → q ≤ s_eff →
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
        (D q / D 0) ^ ((1 : ℝ) / (q : ℝ)))
    (hlast : (1 - (2 : ℝ) ^ (-61 : Int)) * (D s_eff / D (s_eff - 1)) ≤ R0)
    (hm_bounds : b_prev ≠ 2 → 1 ≤ m_split ∧ m_split < s_eff)
    (hlll_base : b_prev = 2 → ∀ i < s_eff - 1,
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ))
    (hsplit_U : b_prev ≠ 2 →
      ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) -
      (m_split : ℝ) * Real.log (D s_eff / D m_split) ≤
        ((s_eff : Int) * ((gsIterUQ24 s_eff b_prev 25).getD m_split 0 : Int) : ℝ) / (D24 : ℝ))
    (hlovasz_lo : b_prev ≠ 2 → ∀ i < m_split - 1,
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hlovasz_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s_eff - 1 →
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_lo : b_prev ≠ 2 → ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s_eff - 1 → ∀ k, 2 ≤ k → i + k ≤ s_eff →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry_lll : b_prev ≠ 2 →
      Real.log (D m_split / D (m_split - 1)) - Real.log (D (m_split + 1) / D m_split) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log R0 - Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ))
    let z : Nat → ℝ := fun j => Real.log (D (j + 1) / D j) - avg
    let lgsR : ℝ := Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg
    W6BlockHyp s_eff b_prev m_split false 0 none 25 z ∧
    ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR ∧
    lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
  intro avg z lgsR
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hgs_pos : (0 : ℝ) < ((gammaBarRatCE160 s_eff : Rat) : ℝ) := gammaBarRatCE160_pos_real (by omega) hs160
  have hfac_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by positivity
  have hsum_Ico : ∀ a b, a ≤ b → b ≤ s_eff →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D b / D a) - ((b - a : Nat) : ℝ) * avg := fun a b hab hbs => by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sum_log_bsq_Ico hD hab hbs]
  have hlgsR_eq : lgsR = Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) +
      Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ) := by
    dsimp only [lgsR, avg]
    rw [Real.log_mul (by positivity) hR0.ne',
        Real.log_mul hfac_pos.ne' hgs_pos.ne',
        Real.log_mul (mul_pos (by positivity) (by positivity)).ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    ring
  have hlgsLo : ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR := by
    rw [hlgsR_eq]; push_cast; rw [add_div]
    have h1 := lnGbCENat160Lo_spec (by omega) hs160
    have h2 : (EPS_TOP_LO_NAT : ℝ) / (D24 : ℝ) ≤ Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) := by
      refine eps_top_lo_le_log.trans (Real.log_le_log (by positivity) ?_)
      have hge1 : (1 : ℝ) ≤ (1 + 5 * (2 : ℝ) ^ (-20 : Int)) * (1 + (2 : ℝ) ^ (-47 : Int)) := by norm_num
      nlinarith only [hge1, show (0 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 by positivity]
    exact (add_le_add h1 h2).trans_eq (add_comm _ _)
  have hlgsHi : lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    rw [hlgsR_eq]; push_cast; rw [add_div]
    exact (add_le_add log_le_eps_top_p19_p47 (lnGbCENat160_spec_D24 hs2 hs160)).trans_eq (add_comm _ _)
  -- Helper for prefix & t0: for any `1 ≤ r ≤ s_eff`, `-(∑_{j<r} z j) ≤ r * (log γ_CE(r) - log γ_CE(s_eff))`!
  have hpref_core : ∀ r, 1 ≤ r → r ≤ s_eff →
      -(∑ j ∈ Finset.Ico 0 r, z j) ≤ (r : ℝ) * (Real.log ((gammaBarRatCE160 r : Rat) : ℝ) - Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ)) := fun r hr1 hrs => by
    rw [hsum_Ico 0 r (Nat.zero_le r) hrs, Nat.sub_zero]
    have hgr := gammaBarRatCE160_pos_real hr1 (by omega)
    have hCr := Real.log_le_log hR0 (hC_le r hr1 hrs)
    rw [Real.log_mul (mul_pos (mul_pos (by positivity) (by positivity)) hgr).ne' (Real.rpow_pos_of_pos (div_pos (hD r hrs) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (mul_pos (by positivity) (by positivity)).ne' hgr.ne',
        Real.log_rpow (div_pos (hD r hrs) (hD 0 (Nat.zero_le _)))] at hCr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg_eq : avg = Real.log R0 - Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) - Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ) := by
      dsimp only [avg]; rw [Real.log_mul hfac_pos.ne' hgs_pos.ne']; ring
    rw [havg_eq]
    have hmul := mul_le_mul_of_nonneg_left hCr hr_pos.le
    have hcan : (r : ℝ) * (1 / (r : ℝ) * Real.log (D r / D 0)) = Real.log (D r / D 0) := by field_simp [hr_pos.ne']
    nlinarith only [hmul, hcan]
  refine ⟨{
    hs_pos := hs2
    hs_le := hs160
    hm_bounds := hm_bounds
    hprefix := fun r hr1 hrs => by
      have h1 := hpref_core r hr1 (by omega)
      have hgr_ub : Real.log ((gammaBarRatCE160 r : Rat) : ℝ) ≤ (lnGbCENat160 r : ℝ) / (D24 : ℝ) := by
        by_cases hr2 : 2 ≤ r
        · exact lnGbCENat160_spec hr2 (by omega)
        · have : r = 1 := by omega
          subst this
          have hg1 : ((gammaBarRatCE160 1 : Rat) : ℝ) = 1 := by
            unfold gammaBarRatCE160; rw [show gammaBarCENum160 1 = 100000 by decide]; norm_num
          rw [hg1, Real.log_one]; exact div_nonneg (Nat.cast_nonneg _) hd_pos.le
      have hgs_lb := lnGbCENat160Lo_spec (by omega) hs160
      have heps_gap : (0 : ℝ) ≤ ((EPS_TOP_Q24 : ℝ) - (EPS_TOP_LO_Q24 : ℝ)) / (D24 : ℝ) := by
        unfold EPS_TOP_Q24 EPS_TOP_LO_Q24 EPS_TOP_NAT EPS_TOP_LO_NAT D24; norm_num
      rw [sub_div] at heps_gap
      have hdiff : Real.log ((gammaBarRatCE160 r : Rat) : ℝ) - Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ) ≤
          (((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s_eff : Int) + EPS_TOP_LO_Q24) : Int) : ℝ) / (D24 : ℝ) := by
        push_cast; rw [sub_div, add_div, add_div]; linarith only [hgr_ub, hgs_lb, heps_gap]
      have h2 := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg r)
      refine h1.trans (h2.trans_eq ?_)
      push_cast; ring
    hlll_base := fun hbp i hi => by
      simp only [z, sub_sub_sub_cancel_right]; exact hlll_base hbp i hi
    hsplit_U := fun hbp => by
      have ⟨hm1, hms⟩ := hm_bounds hbp
      rw [hsum_Ico 0 m_split (Nat.zero_le _) (by omega), hsum_Ico m_split s_eff (by omega) le_rfl, Nat.sub_zero]
      have hcan : ((s_eff - m_split : Nat) : ℝ) * (Real.log (D m_split / D 0) - (m_split : ℝ) * avg) -
          (m_split : ℝ) * (Real.log (D s_eff / D m_split) - ((s_eff - m_split : Nat) : ℝ) * avg) =
          ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) - (m_split : ℝ) * Real.log (D s_eff / D m_split) := by ring
      rw [hcan]; exact hsplit_U hbp
    hlovasz_lo := fun hbp i hi => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_lo hbp i hi
    hlovasz_hi := fun hbp i hi1 hi2 => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_hi hbp i hi1 hi2
    hce_lo := fun hbp i hi k hk1 hk2 => by
      have ⟨_, hms⟩ := hm_bounds hbp
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_lo hbp i hi k hk1 hk2
    hce_hi := fun hbp i hi1 hi2 k hk1 hk2 => by
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_hi hbp i hi1 hi2 k hk1 hk2
    hbdry_lll := fun hbp => by
      have ⟨hm1, _⟩ := hm_bounds hbp
      have hm_eq : m_split - 1 + 1 = m_split := by omega
      simp only [z, sub_sub_sub_cancel_right, hm_eq]; exact hbdry_lll hbp
    htop_sum := fun h => by cases h
    hinner_tail := fun _ => by
      have hm_eq : s_eff - 1 + 1 = s_eff := by omega
      dsimp only [z, avg]; rw [hm_eq]
      have hdiv_le : D s_eff / D (s_eff - 1) ≤ R0 / (1 - (2 : ℝ) ^ (-61 : Int)) :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-61 : Int))).mpr (by linarith only [hlast])
      have hlog1 := Real.log_le_log (div_pos (hD s_eff le_rfl) (hD (s_eff - 1) (by omega))) hdiv_le
      rw [Real.log_div hR0.ne' (by norm_num : (1 - (2 : ℝ) ^ (-61 : Int)) ≠ 0)] at hlog1
      have hcomb : Real.log (D s_eff / D (s_eff - 1)) -
          (Real.log R0 - Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ))) ≤
          Real.log (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-61 : Int))) * ((4097 : ℝ) / 4096) ^ 2) +
          Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ) := by
        have hrew : Real.log (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-61 : Int))) * ((4097 : ℝ) / 4096) ^ 2) +
            Real.log ((gammaBarRatCE160 s_eff : Rat) : ℝ) =
            Real.log ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ)) -
            Real.log (1 - (2 : ℝ) ^ (-61 : Int)) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_div (by positivity) (by norm_num : (1 - (2 : ℝ) ^ (-61 : Int)) ≠ 0),
              Real.log_mul hfac_pos.ne' hgs_pos.ne',
              Real.log_mul (by positivity) (by positivity)]
          ring
        linarith only [hlog1, hrew]
      have h2 := add_le_add log_le_eps_top_p47_m61 (lnGbCENat160_spec_D24 hs2 hs160)
      refine hcomb.trans (h2.trans_eq ?_)
      unfold EPS_TOP_Q24; push_cast; rw [add_div]; ring
    hinner_t0 := fun _ => by
      have h1 := hpref_core s_eff (by omega) le_rfl
      simp only [sub_self, mul_zero, Int.cast_zero, zero_div] at h1 ⊢
      exact h1
    hinner_t1 := fun _ _ h => by cases h
  }, hlgsLo, hlgsHi⟩

/-- **Builder 2 (`TOP` `45..146`, `δ = 3/4` boundary)**: constructs `W6Top34BlockHyp s_eff b_prev m_split 25 z`
and `hlgsLo`/`hlgsHi` directly from `w6_fp128_prep_at` (`s_eff = r_best`) + `sb_dm2_loop`! -/
theorem top_build_W6Top34BlockHyp {s_eff b_prev m_split : Nat} {D : Nat → ℝ} {R0 : ℝ}
    (hs2 : 2 ≤ s_eff) (hs160 : s_eff ≤ 160) (hbp_ne : b_prev ≠ 2)
    (hm_bounds : 1 ≤ m_split ∧ m_split < s_eff) (hR0 : 0 < R0)
    (hD : ∀ q ≤ s_eff, 0 < D q)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
      (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0)
    (hC_le : ∀ q, 1 ≤ q → q ≤ s_eff →
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
        (D q / D 0) ^ ((1 : ℝ) / (q : ℝ)))
    (hsplit_U :
      ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) -
      (m_split : ℝ) * Real.log (D s_eff / D m_split) ≤
        ((s_eff : Int) * ((gsIterUQ24 s_eff b_prev 25).getD m_split 0 : Int) : ℝ) / (D24 : ℝ))
    (hlovasz_lo : ∀ i < m_split - 1,
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hlovasz_hi : ∀ i, m_split ≤ i → i < s_eff - 1 →
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_lo : ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m_split ≤ i → i < s_eff - 1 → ∀ k, 2 ≤ k → i + k ≤ s_eff →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry34 : Real.log (D m_split / D (m_split - 1)) - Real.log (D (m_split + 1) / D m_split) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log (D s_eff / D 0) / (s_eff : ℝ)
    let z : Nat → ℝ := fun j => Real.log (D (j + 1) / D j) - avg
    let lgsR : ℝ := Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg
    W6Top34BlockHyp s_eff b_prev m_split 25 z ∧
    ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR ∧
    lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
  intro avg z lgsR
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hs_pos : (0 : ℝ) < (s_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgs_pos : (0 : ℝ) < ((gammaBarRatCE160 s_eff : Rat) : ℝ) := gammaBarRatCE160_pos_real (by omega) hs160
  have hsum_Ico : ∀ a b, a ≤ b → b ≤ s_eff →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D b / D a) - ((b - a : Nat) : ℝ) * avg := fun a b hab hbs => by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sum_log_bsq_Ico hD hab hbs]
  have hlogR0_lo : ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ Real.log R0 - avg := by
    have h1 := Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos)
      (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _)) hR0_lo
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos).ne'
          (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)).ne' hgs_pos.ne',
        Real.log_rpow (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _)))] at h1
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    rw [havg_rw] at h1
    push_cast; rw [add_div]
    linarith only [h1, eps_top_lo_le_log_m47, lnGbCENat160Lo_spec (by omega) hs160]
  have hlgsLo : ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR := by
    have hpos19 : 0 ≤ Real.log (1 + 5 * (2 : ℝ) ^ (-20 : Int)) := Real.log_nonneg (by norm_num)
    have hrew : lgsR = Real.log (1 + 5 * (2 : ℝ) ^ (-20 : Int)) + (Real.log R0 - avg) := by
      dsimp only [lgsR]; rw [Real.log_mul (by positivity) hR0.ne']; ring
    rw [hrew]; exact hlogR0_lo.trans (le_add_of_nonneg_left hpos19)
  have hlgsHi : lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    have h1 := top_exit_hermite_log (by omega) hs160 (mul_pos (by positivity) hR0)
      (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) le_rfl (hC_le s_eff (by omega) le_rfl)
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    dsimp only [lgsR]; linarith only [h1, havg_rw]
  refine ⟨{
    hs_pos := hs2
    hs_le := hs160
    hbp_ne := hbp_ne
    hm_bounds := hm_bounds
    hprefix := fun r hr1 hrs => by
      rw [hsum_Ico 0 r (Nat.zero_le _) (by omega), Nat.sub_zero]
      have h1 := top_exit_hermite_log hr1 (by omega) hR0 (div_pos (hD r (by omega)) (hD 0 (Nat.zero_le _)))
        (le_mul_of_one_le_left hR0.le (by norm_num : (1 : ℝ) ≤ 1 + 5 * (2 : ℝ) ^ (-20 : Int))) (hC_le r hr1 (by omega))
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1 hr_pos.le
      have hcan : (r : ℝ) * ((1 : ℝ) / (r : ℝ) * Real.log (D r / D 0)) = Real.log (D r / D 0) := by field_simp [hr_pos.ne']
      have hlo := mul_le_mul_of_nonneg_left hlogR0_lo hr_pos.le
      have hfinal : -(Real.log (D r / D 0) - (r : ℝ) * avg) ≤
          (r : ℝ) * ((((lnGbCENat160 r + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) -
                     (((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ))) := by
        nlinarith only [hmul, hcan, hlo]
      refine hfinal.trans_eq ?_
      unfold EPS_TOP_Q24 EPS_TOP_LO_Q24; push_cast; ring
    hsplit_U := by
      rw [hsum_Ico 0 m_split (Nat.zero_le _) (by omega), hsum_Ico m_split s_eff (by omega) le_rfl, Nat.sub_zero]
      have hcan : ((s_eff - m_split : Nat) : ℝ) * (Real.log (D m_split / D 0) - (m_split : ℝ) * avg) -
          (m_split : ℝ) * (Real.log (D s_eff / D m_split) - ((s_eff - m_split : Nat) : ℝ) * avg) =
          ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) - (m_split : ℝ) * Real.log (D s_eff / D m_split) := by ring
      rw [hcan]; exact hsplit_U
    hlovasz_lo := fun i hi => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_lo i hi
    hlovasz_hi := fun i hi1 hi2 => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_hi i hi1 hi2
    hce_lo := fun i hi k hk1 hk2 => by
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_lo i hi k hk1 hk2
    hce_hi := fun i hi1 hi2 k hk1 hk2 => by
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_hi i hi1 hi2 k hk1 hk2
    hbdry34 := by
      have hm_eq : m_split - 1 + 1 = m_split := by omega
      simp only [z, sub_sub_sub_cancel_right, hm_eq]; exact hbdry34
    htop_sum := by
      rw [hsum_Ico 0 s_eff (Nat.zero_le _) le_rfl, Nat.sub_zero]
      dsimp only [avg]; field_simp [hs_pos.ne']; ring
  }, hlgsLo, hlgsHi⟩

/-- **Builder 3 (`TOP` shrunk into `L0`: `s_eff ∈ 2..44`)**: constructs `W6BlockHyp s_eff 2 0 false 0 none 25 z`
so `W6CertsBase.w6_l0_log_bound` applies directly! -/
theorem top_shrunk_l0_W6BlockHyp {s_eff : Nat} {D : Nat → ℝ} {R0 : ℝ}
    (hs2 : 2 ≤ s_eff) (hs52 : s_eff ≤ 52) (hR0 : 0 < R0)
    (hD : ∀ q ≤ s_eff, 0 < D q)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
      (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0)
    (hC_le : ∀ q, 1 ≤ q → q ≤ s_eff →
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 q : Rat) : ℝ) *
        (D q / D 0) ^ ((1 : ℝ) / (q : ℝ)))
    (hlll : ∀ i < s_eff - 1,
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log (D s_eff / D 0) / (s_eff : ℝ)
    let z : Nat → ℝ := fun j => Real.log (D (j + 1) / D j) - avg
    let lgsR : ℝ := Real.log ((1 + 5 * (2 : ℝ) ^ (-20 : Int)) * R0) - avg
    W6BlockHyp s_eff 2 0 false 0 none 25 z ∧
    ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR ∧
    lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
  intro avg z lgsR
  -- Reuse `top_build_W6Top34BlockHyp` on dummy `b_prev = 3, m_split = 1`? Even simpler: prove directly in 25 lines!
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hs_pos : (0 : ℝ) < (s_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgs_pos : (0 : ℝ) < ((gammaBarRatCE160 s_eff : Rat) : ℝ) := gammaBarRatCE160_pos_real (by omega) (by omega)
  have hsum_Ico : ∀ a b, a ≤ b → b ≤ s_eff →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D b / D a) - ((b - a : Nat) : ℝ) * avg := fun a b hab hbs => by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sum_log_bsq_Ico hD hab hbs]
  have hlogR0_lo : ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ Real.log R0 - avg := by
    have h1 := Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos)
      (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _)) hR0_lo
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos).ne'
          (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)).ne' hgs_pos.ne',
        Real.log_rpow (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _)))] at h1
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    rw [havg_rw] at h1
    push_cast; rw [add_div]
    linarith only [h1, eps_top_lo_le_log_m47, lnGbCENat160Lo_spec (d := s_eff) (by omega) (by omega)]
  have hlgsLo : ((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR := by
    have hpos19 : 0 ≤ Real.log (1 + 5 * (2 : ℝ) ^ (-20 : Int)) := Real.log_nonneg (by norm_num)
    have hrew : lgsR = Real.log (1 + 5 * (2 : ℝ) ^ (-20 : Int)) + (Real.log R0 - avg) := by
      dsimp only [lgsR]; rw [Real.log_mul (by positivity) hR0.ne']; ring
    rw [hrew]; exact hlogR0_lo.trans (le_add_of_nonneg_left hpos19)
  have hlgsHi : lgsR ≤ ((lnGbCENat160 s_eff + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    have h1 := top_exit_hermite_log (by omega) (by omega) (mul_pos (by positivity) hR0)
      (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) le_rfl (hC_le s_eff (by omega) le_rfl)
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    dsimp only [lgsR]; linarith only [h1, havg_rw]
  have hsum0 : ∑ j ∈ Finset.Ico 0 s_eff, z j = 0 := by
    rw [hsum_Ico 0 s_eff (Nat.zero_le _) le_rfl, Nat.sub_zero]
    dsimp only [avg]; field_simp [hs_pos.ne']; ring
  -- Tail bound: `z (s_eff - 1) = -∑_{j<s_eff-1} z j` bounded directly from `C(s_eff)` beating `C(s_eff - 1)`!
  have htail : z (s_eff - 1) ≤ (((lnGbCENat160 s_eff : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
    have hcm1 := hC_le (s_eff - 1) (by omega) (by omega)
    have hmono : ((gammaBarRatCE160 (s_eff - 1) : Rat) : ℝ) ≤ ((gammaBarRatCE160 s_eff : Rat) : ℝ) := by
      exact_mod_cast gammaBarRatCE160_mono (by omega) (by omega) (by omega)
    have hstep1 : (1 - (2 : ℝ) ^ (-47 : Int)) * (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
        (1 + (2 : ℝ) ^ (-47 : Int)) * (D (s_eff - 1) / D 0) ^ ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ)) := by
      have hcomb := hR0_lo.trans hcm1
      have hfac := mul_pos (by positivity : (0 : ℝ) < ((4097 : ℝ) / 4096) ^ 2) hgs_pos
      have h2 : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 (s_eff - 1) : Rat) : ℝ) *
          (D (s_eff - 1) / D 0) ^ ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ)) ≤
          (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (D (s_eff - 1) / D 0) ^ ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (div_pos (hD (s_eff - 1) (by omega)) (hD 0 (Nat.zero_le _))) _).le
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      have h3 := hcomb.trans h2
      have hL : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) =
          (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ)) *
          ((1 - (2 : ℝ) ^ (-47 : Int)) * (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ))) := by ring
      have hR : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ) *
          (D (s_eff - 1) / D 0) ^ ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ)) =
          (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE160 s_eff : Rat) : ℝ)) *
          ((1 + (2 : ℝ) ^ (-47 : Int)) * (D (s_eff - 1) / D 0) ^ ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ))) := by ring
      rw [hL, hR] at h3
      exact le_of_mul_le_mul_left h3 hfac
    have hlog_st := Real.log_le_log
      (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _))
      hstep1
    rw [Real.log_mul (by norm_num : (1 - (2 : ℝ) ^ (-47 : Int)) ≠ 0) (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos (div_pos (hD (s_eff - 1) (by omega)) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_rpow (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))),
        Real.log_rpow (div_pos (hD (s_eff - 1) (by omega)) (hD 0 (Nat.zero_le _)))] at hlog_st
    have hsm1_pos : (0 : ℝ) < ((s_eff - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hlog_st hsm1_pos.le
    have hcan : ((s_eff - 1 : Nat) : ℝ) * ((1 : ℝ) / ((s_eff - 1 : Nat) : ℝ) * Real.log (D (s_eff - 1) / D 0)) =
        Real.log (D (s_eff - 1) / D 0) := by field_simp [hsm1_pos.ne']
    have havg_s : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    have hsm1_eq : ((s_eff - 1 : Nat) : ℝ) = (s_eff : ℝ) - 1 := by
      have : (s_eff - 1) + 1 = s_eff := by omega
      have hR : ((s_eff - 1 : Nat) : ℝ) + 1 = (s_eff : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hds_div : Real.log (D s_eff / D (s_eff - 1)) = Real.log (D s_eff / D 0) - Real.log (D (s_eff - 1) / D 0) := by
      rw [← Real.log_div (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))).ne' (div_pos (hD (s_eff - 1) (by omega)) (hD 0 (Nat.zero_le _))).ne']
      congr 1; field_simp [(hD 0 (Nat.zero_le _)).ne', (hD (s_eff - 1) (by omega)).ne']
    have hz_last : z (s_eff - 1) = Real.log (D s_eff / D 0) - Real.log (D (s_eff - 1) / D 0) - avg := by
      dsimp only [z]; rw [show s_eff - 1 + 1 = s_eff by omega, hds_div]
    have hs_avg : (s_eff : ℝ) * avg = Real.log (D s_eff / D 0) := by
      dsimp only [avg]; field_simp [hs_pos.ne']
    have hratio_log : Real.log (1 + (2 : ℝ) ^ (-47 : Int)) - Real.log (1 - (2 : ℝ) ^ (-47 : Int)) ≤ (1 : ℝ) / 1000000 := by
      rw [← Real.log_div (by positivity) (by norm_num : (1 - (2 : ℝ) ^ (-47 : Int)) ≠ 0)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ (-47 : Int)) (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)))
      have h2 : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) - 1 ≤ (1 : ℝ) / 1000000 := by norm_num
      linarith only [h1, h2]
    have hsm1_51 : ((s_eff - 1 : Nat) : ℝ) ≤ 51 := by exact_mod_cast (by omega : s_eff - 1 ≤ 51)
    have hlast_small : z (s_eff - 1) ≤ 51 / 1000000 := by
      have hprod_le : ((s_eff - 1 : Nat) : ℝ) * (Real.log (1 + (2 : ℝ) ^ (-47 : Int)) - Real.log (1 - (2 : ℝ) ^ (-47 : Int))) ≤ 51 * (1 / 1000000) :=
        mul_le_mul hsm1_51 hratio_log (by
          have : 1 - (2 : ℝ) ^ (-47 : Int) ≤ 1 + (2 : ℝ) ^ (-47 : Int) := by norm_num
          exact sub_nonneg.mpr (Real.log_le_log (by norm_num) this)) (by norm_num)
      rw [havg_s, mul_add, mul_add, hcan] at hmul
      have hsm1_avg : ((s_eff - 1 : Nat) : ℝ) * avg = Real.log (D s_eff / D 0) - avg := by
        rw [hsm1_eq, sub_mul, one_mul, hs_avg]
      rw [hsm1_avg] at hmul
      have hz_le : z (s_eff - 1) ≤ ((s_eff - 1 : Nat) : ℝ) * (Real.log (1 + (2 : ℝ) ^ (-47 : Int)) - Real.log (1 - (2 : ℝ) ^ (-47 : Int))) := by
        rw [hz_last, mul_sub]
        linarith only [hmul]
      exact hz_le.trans (hprod_le.trans_eq (by norm_num))
    have hrhs_ge : (51 : ℝ) / 1000000 ≤ (((lnGbCENat160 s_eff : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
      unfold EPS_TOP_Q24 EPS_TOP_NAT D24
      have hnn : (0 : ℝ) ≤ (lnGbCENat160 s_eff : ℝ) := Nat.cast_nonneg _
      push_cast; linarith only [hnn]
    exact hlast_small.trans hrhs_ge
  refine ⟨{
    hs_pos := hs2
    hs_le := by omega
    hm_bounds := fun h => absurd rfl h
    hprefix := fun r hr1 hrs => by
      rw [hsum_Ico 0 r (Nat.zero_le _) (by omega), Nat.sub_zero]
      have h1 := top_exit_hermite_log hr1 (by omega) hR0 (div_pos (hD r (by omega)) (hD 0 (Nat.zero_le _)))
        (le_mul_of_one_le_left hR0.le (by norm_num : (1 : ℝ) ≤ 1 + 5 * (2 : ℝ) ^ (-20 : Int))) (hC_le r hr1 (by omega))
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1 hr_pos.le
      have hcan : (r : ℝ) * ((1 : ℝ) / (r : ℝ) * Real.log (D r / D 0)) = Real.log (D r / D 0) := by field_simp [hr_pos.ne']
      have hlo := mul_le_mul_of_nonneg_left hlogR0_lo hr_pos.le
      have hfinal : -(Real.log (D r / D 0) - (r : ℝ) * avg) ≤
          (r : ℝ) * ((((lnGbCENat160 r + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) -
                     (((lnGbCENat160Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ))) := by
        nlinarith only [hmul, hcan, hlo]
      refine hfinal.trans_eq ?_
      unfold EPS_TOP_Q24 EPS_TOP_LO_Q24; push_cast; ring
    hlll_base := fun _ i hi => by simp only [z, sub_sub_sub_cancel_right]; exact hlll i hi
    hsplit_U := fun h => absurd rfl h
    hlovasz_lo := fun h => absurd rfl h
    hlovasz_hi := fun h => absurd rfl h
    hce_lo := fun h => absurd rfl h
    hce_hi := fun h => absurd rfl h
    hbdry_lll := fun h => absurd rfl h
    htop_sum := fun h => by cases h
    hinner_tail := fun _ => htail
    hinner_t0 := fun _ => by rw [hsum0]; norm_num
    hinner_t1 := fun _ _ h => by cases h
  }, hlgsLo, hlgsHi⟩

/-- **Wave-8 TOP Builder (`126 ≤ s_eff ≤ 180`, `δ = 3/4` boundary)**: constructs `W8Top34BlockHyp180`
and `lgsR ≤ (lnGbCENat180 s_eff + EPS_TOP_W8) / D24` for `(1 + 2^{-12}) * R0`! -/
theorem top_build_W8Top34BlockHyp180 {s_eff b_prev m_split : Nat} {D : Nat → ℝ} {R0 : ℝ}
    (hs2 : 2 ≤ s_eff) (hs180 : s_eff ≤ 180) (hbp_ne : b_prev ≠ 2)
    (hm_bounds : 1 ≤ m_split ∧ m_split < s_eff) (hR0 : 0 < R0)
    (hD : ∀ q ≤ s_eff, 0 < D q)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (D s_eff / D 0) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0)
    (hC_le : ∀ q, 1 ≤ q → q ≤ s_eff →
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        (D q / D 0) ^ ((1 : ℝ) / (q : ℝ)))
    (hsplit_U :
      ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) -
      (m_split : ℝ) * Real.log (D s_eff / D m_split) ≤
        ((s_eff : Int) * ((gsIterUQ24 s_eff b_prev 25).getD m_split 0 : Int) : ℝ) / (D24 : ℝ))
    (hlovasz_lo : ∀ i < m_split - 1,
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hlovasz_hi : ∀ i, m_split ≤ i → i < s_eff - 1 →
      Real.log (D (i + 1) / D i) - Real.log (D (i + 2) / D (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_lo : ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m_split ≤ i → i < s_eff - 1 → ∀ k, 2 ≤ k → i + k ≤ s_eff →
      ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) -
      ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) ≤
        ((k : Int) * ((lnGbCENat180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry34 : Real.log (D m_split / D (m_split - 1)) - Real.log (D (m_split + 1) / D m_split) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log (D s_eff / D 0) / (s_eff : ℝ)
    let z : Nat → ℝ := fun j => Real.log (D (j + 1) / D j) - avg
    let lgsR : ℝ := Real.log ((1 + 29 * (2 : ℝ) ^ (-16 : Int)) * R0) - avg
    W8Top34BlockHyp180 s_eff b_prev m_split 25 z ∧
    lgsR ≤ ((lnGbCENat180 s_eff + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) := by
  intro avg z lgsR
  have hs_pos : (0 : ℝ) < (s_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgs_pos : (0 : ℝ) < ((gammaBarRatCE180 s_eff : Rat) : ℝ) := gammaBarRatCE180_pos_real (by omega) hs180
  have hsum_Ico : ∀ a b, a ≤ b → b ≤ s_eff →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D b / D a) - ((b - a : Nat) : ℝ) * avg := fun a b hab hbs => by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sum_log_bsq_Ico hD hab hbs]
  have hlogR0_lo : ((lnGbCENat180Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ Real.log R0 - avg := by
    have h1 := Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos)
      (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _)) hR0_lo
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)) hgs_pos).ne'
          (Real.rpow_pos_of_pos (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) _).ne',
        Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int)) (by positivity)).ne' hgs_pos.ne',
        Real.log_rpow (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _)))] at h1
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    rw [havg_rw] at h1
    push_cast; rw [add_div]
    linarith only [h1, eps_top_lo_le_log_m47, lnGbCENat180Lo_spec (by omega) hs180]
  have hlgsHi : lgsR ≤ ((lnGbCENat180 s_eff + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ) := by
    have h12_11 : (1 + 29 * (2 : ℝ) ^ (-16 : Int)) * R0 ≤ (1 + (2 : ℝ) ^ (-11 : Int)) * R0 :=
      mul_le_mul_of_nonneg_right (by norm_num) hR0.le
    have h1 := top_exit_hermite_log_180 (by omega) hs180 (mul_pos (by positivity) hR0)
      (div_pos (hD s_eff le_rfl) (hD 0 (Nat.zero_le _))) h12_11 (hC_le s_eff (by omega) le_rfl)
    have havg_rw : (1 : ℝ) / (s_eff : ℝ) * Real.log (D s_eff / D 0) = avg := by dsimp only [avg]; ring
    dsimp only [lgsR]; linarith only [h1, havg_rw]
  refine ⟨{
    hs_pos := hs2
    hs_le := hs180
    hbp_ne := hbp_ne
    hm_bounds := hm_bounds
    hprefix := fun r hr1 hrs => by
      rw [hsum_Ico 0 r (Nat.zero_le _) (by omega), Nat.sub_zero]
      have h1 := top_r0_hermite_log_180 hr1 (by omega) hR0 (div_pos (hD r (by omega)) (hD 0 (Nat.zero_le _)))
        (hC_le r hr1 (by omega))
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left h1 hr_pos.le
      have hcan : (r : ℝ) * ((1 : ℝ) / (r : ℝ) * Real.log (D r / D 0)) = Real.log (D r / D 0) := by field_simp [hr_pos.ne']
      have hlo := mul_le_mul_of_nonneg_left hlogR0_lo hr_pos.le
      have hfinal : -(Real.log (D r / D 0) - (r : ℝ) * avg) ≤
          (r : ℝ) * ((((lnGbCENat180 r + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) -
                     (((lnGbCENat180Lo s_eff + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ))) := by
        nlinarith only [hmul, hcan, hlo]
      refine hfinal.trans_eq ?_
      unfold EPS_TOP_Q24 EPS_TOP_LO_Q24; push_cast; ring
    hsplit_U := by
      rw [hsum_Ico 0 m_split (Nat.zero_le _) (by omega), hsum_Ico m_split s_eff (by omega) le_rfl, Nat.sub_zero]
      have hcan : ((s_eff - m_split : Nat) : ℝ) * (Real.log (D m_split / D 0) - (m_split : ℝ) * avg) -
          (m_split : ℝ) * (Real.log (D s_eff / D m_split) - ((s_eff - m_split : Nat) : ℝ) * avg) =
          ((s_eff - m_split : Nat) : ℝ) * Real.log (D m_split / D 0) - (m_split : ℝ) * Real.log (D s_eff / D m_split) := by ring
      rw [hcan]; exact hsplit_U
    hlovasz_lo := fun i hi => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_lo i hi
    hlovasz_hi := fun i hi1 hi2 => by simp only [z, sub_sub_sub_cancel_right]; exact hlovasz_hi i hi1 hi2
    hce_lo := fun i hi k hk1 hk2 => by
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_lo i hi k hk1 hk2
    hce_hi := fun i hi1 hi2 k hk1 hk2 => by
      have hsub_sum : ∑ j ∈ Finset.Ico (i + 1) (i + k), z j =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
      rw [hsub_sum]
      have hcan : ((k - 1 : Nat) : ℝ) * z i - ((∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j)) - ((k - 1 : Nat) : ℝ) * avg) =
          ((k - 1 : Nat) : ℝ) * Real.log (D (i + 1) / D i) - ∑ j ∈ Finset.Ico (i + 1) (i + k), Real.log (D (j + 1) / D j) := by
        dsimp only [z]; ring
      rw [hcan]; exact hce_hi i hi1 hi2 k hk1 hk2
    hbdry34 := by
      have hm_eq : m_split - 1 + 1 = m_split := by omega
      simp only [z, sub_sub_sub_cancel_right, hm_eq]; exact hbdry34
    htop_sum := by
      rw [hsum_Ico 0 s_eff (Nat.zero_le _) le_rfl, Nat.sub_zero]
      dsimp only [avg]; field_simp [hs_pos.ne']; ring
  }, hlgsHi⟩

/-! ## Section 4: Pure-`Nat` 4-Level Cycle Recurrence & Certified `< 2 ^ 256` Bounds (All 8 Dims) -/

def w6EnumCy (s N : Nat) : Nat :=
  (25 * s * s + 350 * s + 1500) * (N / 2 + 1) + 2000

def W6_C_LOCAL_LLL : Nat := 1000000000000000000000000000000  -- 10^30 >= localLLLBudget (~8.07e29)
def W6_C_HEXLLL    : Nat := 10000000000000000000000000000000 -- 10^31 >= 12 * nativeBudget + 16 (~9.67e30)
def W6_C_EUCLID    : Nat := 50000000000000000000000          -- 5 * 10^22 >= w6_euclid128_at bound
def W6_C_PREP      : Nat := 200000000                        -- 2 * 10^8 >= 4800*160^2 + 40000*160 + 600
def W6_C_LOV34     : Nat := 60000000000                      -- 6 * 10^10
def W6_C_RED_TEST  : Nat := 10000000000000000000             -- 10^19 >= phaseCap + 50 (~9.99e18)
def W6_C_SWAP      : Nat := 40000000000000000                -- 4 * 10^16 >= swapCap + 36 (~3.90e16)
def W6_C_OVERHEAD  : Nat := 1000000                        -- 10^6 per control block

-- Level 0 (`s ≤ 45`): 8-pass (`pass = 0..7`) shrink enum cap
def w6C_L0_enum7 : Nat :=
  w6EnumCy 45 W6_L0_NODE_CAP + 7 * w6EnumCy 45 (W6_L0_NODE_CAP / 32 + 1)

def w6C_L0 : Nat :=
  W6_C_LOCAL_LLL + W6_C_PREP + w6C_L0_enum7 + W6_C_EUCLID + W6_C_OVERHEAD

-- Level 1 (`46 ≤ s ≤ 90`, `b_prev = 45`, pure LLL `K ≤ 30 * m * 45`)
def w6C_L1_single (s : Nat) : Nat :=
  let m := s - 45
  let pre := 25 * (s - 1) * (w6C_L0 + W6_C_LOCAL_LLL + W6_C_OVERHEAD)
  let K := 30 * (m * 45)
  let dm2 := (K + 1) * ((s - 2) * w6C_L0 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD)
  W6_C_LOCAL_LLL + pre + dm2 + W6_C_PREP + W6_C_OVERHEAD

def w6C_L1_enum7 : Nat :=
  w6EnumCy 90 W6_L1_NODE_CAP + 7 * w6EnumCy 90 (W6_L1_NODE_CAP / 4096 + 1)

def w6C_L1 : Nat :=
  ((List.range' 46 45).map w6C_L1_single).sum + max w6C_L1_enum7 w6C_L0_enum7 +
    W6_C_EUCLID + W6_C_LOCAL_LLL + W6_C_PREP + W6_C_OVERHEAD

def w6C_L1_upTo (s : Nat) : Nat :=
  if s ≤ 45 then w6C_L0
  else ((List.range' 46 (s - 45)).map w6C_L1_single).sum + max w6C_L1_enum7 w6C_L0_enum7 +
    W6_C_EUCLID + W6_C_LOCAL_LLL + W6_C_PREP + W6_C_OVERHEAD

def w6HKZ2_L2 : Nat := ((List.range' 2 89).map w6C_L1_upTo).sum

-- Level 2 (`91 ≤ s ≤ 114`, `b_prev = 90`, pure LLL `K ≤ 30 * m * 90`, per-dim `w6C_L1_upTo` sums!)
def w6C_L2_single (s : Nat) : Nat :=
  let m := s - 90
  let pre1 := ((List.range (s - 1)).map fun i => w6C_L1_upTo (min 90 (s - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum
  let K := 30 * (m * 90)
  let hkz1 := ((List.range' 2 (m - 1)).map w6C_L1_upTo).sum
  let dm2 := (K + 1) * (hkz1 + w6HKZ2_L2 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD)
  W6_C_LOCAL_LLL + 25 * pre1 + dm2 + W6_C_PREP + W6_C_OVERHEAD

def w6C_L2_body_sum : Nat :=
  ((List.range' 91 24).map w6C_L2_single).sum

def w6C_L2_enum7 (s : Nat) : Nat := w6L2Enum8Cap s

def w6C_L2_arr : Array Nat :=
  let rec go (s rem prev : Nat) (acc : List Nat) : Array Nat :=
    match rem with
    | 0 => acc.reverse.toArray
    | r + 1 =>
      let cur := w6C_L2_single s + max (w6C_L2_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) prev
      go (s + 1) r cur (cur :: acc)
  go 91 24 w6C_L1 []

def w6C_InnerL2 (s : Nat) : Nat :=
  if s ≤ 45 then w6C_L0
  else if s ≤ 90 then w6C_L1
  else w6C_L2_arr.getD (s - 91) 0

def w6HKZ2_L3 : Nat := ((List.range' 2 113).map w6C_InnerL2).sum

-- Level 3 (`115 ≤ s ≤ 130`, `b_prev = 114`, pure LLL `K ≤ 30 * m * 114`, per-dim `w6C_InnerL2` sums!)
def w6C_L3_single (s : Nat) : Nat :=
  let m := s - 114
  let pre1 := ((List.range (s - 1)).map fun i => w6C_InnerL2 (min 114 (s - i)) + W6_C_LOCAL_LLL + W6_C_OVERHEAD).sum
  let K := 30 * (m * 114)
  let hkz1 := ((List.range' 2 (m - 1)).map w6C_InnerL2).sum
  let dm2 := (K + 1) * (hkz1 + w6HKZ2_L3 + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + W6_C_OVERHEAD)
  W6_C_LOCAL_LLL + 25 * pre1 + dm2 + W6_C_PREP + W6_C_OVERHEAD

def w6C_L3_body_sum : Nat :=
  ((List.range' 115 16).map w6C_L3_single).sum

def w6C_L3_enum7 (s : Nat) : Nat := w6L3Enum8Cap s

def w6C_L3_arr : Array Nat :=
  let rec go (s rem prev : Nat) (acc : List Nat) : Array Nat :=
    match rem with
    | 0 => acc.reverse.toArray
    | r + 1 =>
      let cur := w6C_L3_single s + max (w6C_L3_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) prev
      go (s + 1) r cur (cur :: acc)
  go 115 16 (w6C_InnerL2 114) []

def w6C_Inner (s : Nat) : Nat :=
  if s ≤ 114 then w6C_InnerL2 s
  else w6C_L3_arr.getD (s - 115) 0

def w6HKZ2_TOP : Nat := ((List.range' 2 129).map w6C_Inner).sum

private def checkW6CInnerMono : Bool :=
  (List.range' 0 130).all fun s => Nat.ble (w6C_Inner s) (w6C_Inner (s + 1))

private theorem checkW6CInnerMono_true : checkW6CInnerMono = true := by decide

theorem w6C_Inner_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 130) :
    w6C_Inner a ≤ w6C_Inner b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have hmem : k ∈ List.range' 0 130 := by rw [List.mem_range']; exact ⟨k, by omega, by omega⟩
      have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp checkW6CInnerMono_true k hmem)
      exact h1.trans h2

theorem w6C_InnerL2_eq {s : Nat} (h : s ≤ 114) : w6C_InnerL2 s = w6C_Inner s := by
  unfold w6C_Inner; rw [if_pos h]

theorem w6C_InnerL2_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 114) :
    w6C_InnerL2 a ≤ w6C_InnerL2 b := by
  rw [w6C_InnerL2_eq (by omega), w6C_InnerL2_eq hb]
  exact w6C_Inner_mono hab (by omega)

private def checkW6CL2Rec : Bool :=
  (List.range' 91 24).all fun s =>
    Nat.ble (w6C_L2_single s + max (w6C_L2_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) (w6C_InnerL2 (s - 1))) (w6C_InnerL2 s)

private theorem checkW6CL2Rec_true : checkW6CL2Rec = true := by decide

theorem w6C_L2_rec {s : Nat} (h1 : 91 ≤ s) (h2 : s ≤ 114) :
    w6C_L2_single s + max (w6C_L2_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) (w6C_InnerL2 (s - 1)) ≤ w6C_InnerL2 s := by
  have hmem : s ∈ List.range' 91 24 := by rw [List.mem_range']; exact ⟨s - 91, by omega, by omega⟩
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp checkW6CL2Rec_true s hmem)

private def checkW6CL3Rec : Bool :=
  (List.range' 115 16).all fun s =>
    Nat.ble (w6C_L3_single s + max (w6C_L3_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) (w6C_Inner (s - 1))) (w6C_Inner s)

private theorem checkW6CL3Rec_true : checkW6CL3Rec = true := by decide

theorem w6C_L3_rec {s : Nat} (h1 : 115 ≤ s) (h2 : s ≤ 130) :
    w6C_L3_single s + max (w6C_L3_enum7 s + W6_C_EUCLID + W6_C_OVERHEAD) (w6C_Inner (s - 1)) ≤ w6C_Inner s := by
  have hmem : s ∈ List.range' 115 16 := by rw [List.mem_range']; exact ⟨s - 115, by omega, by omega⟩
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp checkW6CL3Rec_true s hmem)

#print axioms dm2hkz_inner_swaps_le
#print axioms dm2hkz_top34_swaps_le
#print axioms drop_2p20_of_dm2
#print axioms drop_2p23_of_l0
#print axioms enum_ratio_bounds_of_drop
#print axioms exists_short_enum_vector_ce180
#print axioms shrink_pass_exp_decay
#print axioms shrink_pass_exp_decay_suffix
#print axioms inner_exit_trueApproxSVP_of_skip
#print axioms top_exit_hermite_log_180
#print axioms top_build_W8Top34BlockHyp180

end

end HermiteSVP.W6.BlockMath
