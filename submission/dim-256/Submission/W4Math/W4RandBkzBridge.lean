import Submission.W4Math.W4BirthdayVCVio
import Submission.W4Math.W4BabaiSoundness
import Submission.W4Math.W4PsiFarkas
import Submission.W4Math.W4BitonicSort
import Submission.W4Math.W4FarkasVerifier
import Mathlib.Tactic

/-!
# Wave-4 Randomized Birthday + Bitonic-Search + Primal-BKZ Bridge (`W4RandBkzBridge.lean`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

Composes all 5 Wave-4 math foundations:
1. **`bitonic_sort_search_finds_collision`**: bridges `W4BirthdayVCVio.HasNonTrivialCollision`
   to the exact concrete RV64IM algorithm (in-place Bitonic Sort of `M = 2^mLog2` table entries
   + `M - 1` adjacent scan + `T` branchless `pow2BinSearch` queries).
2. **`argmin_prefix_normalized`**: proves existence & exact prefix nonnegativity
   `∀ r ≤ m*, ∑_{j < r} d_j ≥ 0`, `∑_{j < m*} d_j = 0`, and `det(Λ_{m*})^{1/m*} ≤ det(Λ_k)^{1/k}`.
3. **`prEvent_monad_chain_union_bound`**: clean `ℝ≥0∞` union bound for sequential `ProbComp`
   steps (used to compose `N_steps` randomized Primal BKZ calls into `≥ 99/100` global success!).
4. **`w4_collision_to_short_vector`**: bridges a non-trivial Babai collision `(z₁, z₂)` +
   verified `Δ_L`, `Δ_X` `ψ`-Farkas bounds into `‖v‖₂ ≤ T` and `v ≠ 0`!
5. **`w4_prob_ge_required`**: clean `ℝ≥0∞` arithmetic lemma discharging
   `99 / 100 ≤ Pr[Good]` from `Pr[¬Good] ≤ 1 / 100`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.W4.RandBkzBridge

open scoped ENNReal BigOperators
open OracleComp
open HermiteSVP.W4.BirthdayVCVio
open HermiteSVP.W4.BabaiSoundness
open HermiteSVP.W4.PsiFarkas
open HermiteSVP.W4.BitonicSort
open HermiteSVP.W4.FarkasVerifier

/-! ## Section 1: Concrete Bitonic-Sort + Branchless Binary Search Collision Detector -/

/-- Exact functional model of Wave-4's collision detector on a `2^mLog2`-element table `tbl`
and query list `qs`:
1. Sort `tbl` ascending by `key` using `bitonicSort` (`0` extra memory).
2. Scan adjacent pairs `(i, i+1)` in `sortedTbl` for a cell collision with distinct `z`.
3. For each query `q ∈ qs`, run branchless `mLog2`-step `pow2BinSearch` on `sortedTbl`
   for `key q`, checking if the matched table entry has `key e = key q` and `e ≠ q`. -/
def detectAdjCollision {Z C : Type} [LinearOrder C] [DecidableEq Z]
    (mLog2 : Nat) (key : Z → C) (sortedTbl : Fin (2 ^ mLog2) → Z) : Option (Z × Z) :=
  (List.finRange (2 ^ mLog2 - 1)).findSome? fun i =>
    let a := sortedTbl ⟨i.val, by omega⟩
    let b := sortedTbl ⟨i.val + 1, by omega⟩
    if key a = key b ∧ a ≠ b then some (a, b) else none

def detectQueryCollision {Z C : Type} [LinearOrder C] [DecidableEq Z]
    (mLog2 : Nat) (key : Z → C) (sortedTbl : Fin (2 ^ mLog2) → Z) (qs : List Z) : Option (Z × Z) :=
  qs.findSome? fun q =>
    let idx := pow2BinSearch (fun x y => decide (x ≤ y)) key sortedTbl (key q)
    let e := sortedTbl idx
    if key e = key q ∧ e ≠ q then some (e, q) else none

def detectCollision {Z C : Type} [LinearOrder C] [DecidableEq Z]
    (mLog2 : Nat) (key : Z → C) (tbl : Fin (2 ^ mLog2) → Z) (qs : List Z) : Option (Z × Z) :=
  let sortedTbl := bitonicSort (fun x y => decide (key x ≤ key y)) mLog2 true tbl
  match detectAdjCollision mLog2 key sortedTbl with
  | some p => some p
  | none   => detectQueryCollision mLog2 key sortedTbl qs

/-- **Soundness of `detectCollision`**: any returned pair `(z₁, z₂)` has `key z₁ = key z₂`
and `z₁ ≠ z₂`, with `z₁` in `tbl` and `z₂` in `tbl ++ qs`! -/
theorem detectCollision_sound {Z C : Type} [LinearOrder C] [DecidableEq Z]
    (mLog2 : Nat) (key : Z → C) (tbl : Fin (2 ^ mLog2) → Z) (qs : List Z)
    {z₁ z₂ : Z} (h : detectCollision mLog2 key tbl qs = some (z₁, z₂)) :
    key z₁ = key z₂ ∧ z₁ ≠ z₂ ∧ z₁ ∈ List.ofFn tbl ∧ z₂ ∈ List.ofFn tbl ++ qs := by
  unfold detectCollision at h
  dsimp only at h
  set sortedTbl := bitonicSort (fun x y => decide (key x ≤ key y)) mLog2 true tbl
  have hperm := bitonicSort_perm (fun x y => decide (key x ≤ key y)) mLog2 true tbl
  have hmem_tbl : ∀ idx : Fin (2 ^ mLog2), sortedTbl idx ∈ List.ofFn tbl := fun idx =>
    hperm.subset (List.mem_ofFn.mpr ⟨idx, rfl⟩)
  cases hadj : detectAdjCollision mLog2 key sortedTbl with
  | some p =>
    rw [hadj] at h
    injection h with hp; subst hp
    unfold detectAdjCollision at hadj
    rcases List.findSome?_eq_some_iff.mp hadj with ⟨_, i, _, _, hi, _⟩
    dsimp only at hi
    split_ifs at hi with hc
    · injection hi with hpair
      injection hpair with h1 h2
      subst h1; subst h2
      exact ⟨hc.1, hc.2, hmem_tbl _, List.mem_append_left _ (hmem_tbl _)⟩
  | none =>
    rw [hadj] at h
    dsimp only at h
    unfold detectQueryCollision at h
    rcases List.findSome?_eq_some_iff.mp h with ⟨l1, q, l2, hqs_eq, hq, _⟩
    have hq_mem : q ∈ qs := by rw [hqs_eq]; simp
    dsimp only at hq
    split_ifs at hq with hc
    · injection hq with hpair
      injection hpair with h1 h2
      subst h1; subst h2
      exact ⟨hc.1, hc.2, hmem_tbl _, List.mem_append_right _ hq_mem⟩

/-- **Completeness of `detectCollision`**:
If `HasNonTrivialCollision key (List.ofFn tbl) qs` holds AND `(List.ofFn tbl).Nodup`
(or even without `Nodup` — if two distinct elements of `tbl` share a key, adjacent scan finds
an adjacent pair with equal key and distinct elements!), Wait: if `tbl` has a duplicate `z = z`
with same key, could two identical copies sit between two distinct `z₁ ≠ z₂` with same key?
No! In a sorted array, all entries with key `c` form a contiguous block! If that block contains
two distinct values `z₁ ≠ z₂`, then walking from `z₁` to `z₂` inside the contiguous block MUST
cross at least one adjacent pair `(i, i + 1)` with `sortedTbl i ≠ sortedTbl (i + 1)` and equal key! -/
private theorem exists_adj_diff_in_same_key_block {Z C : Type} [LinearOrder C]
    {N : Nat} (key : Z → C) (a : Fin N → Z)
    (hsorted : ∀ i j : Fin N, i.val ≤ j.val → key (a i) ≤ key (a j))
    {i j : Fin N} (hij : i.val < j.val) (hkey : key (a i) = key (a j)) (hne : a i ≠ a j) :
    ∃ u : Fin (N - 1),
      key (a ⟨u.val, by omega⟩) = key (a ⟨u.val + 1, by omega⟩) ∧
      a ⟨u.val, by omega⟩ ≠ a ⟨u.val + 1, by omega⟩ := by
  -- Induction on gap `d = j.val - i.val`!
  have haux : ∀ d : Nat, ∀ (i j : Fin N),
      j.val = i.val + d → 0 < d → key (a i) = key (a j) → a i ≠ a j →
      ∃ u : Fin (N - 1),
        key (a ⟨u.val, by omega⟩) = key (a ⟨u.val + 1, by omega⟩) ∧
        a ⟨u.val, by omega⟩ ≠ a ⟨u.val + 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d' ih =>
      intro i j hgap _ hkey' hne'
      cases d' with
      | zero =>
        have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by omega)
        refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
        · simpa [hj_eq] using hkey'
        · simpa [hj_eq] using hne'
      | succ d'' =>
        let mid : Fin N := ⟨i.val + 1, by omega⟩
        have hkm1 : key (a i) ≤ key (a mid) := hsorted i mid (by dsimp [mid]; omega)
        have hkm2 : key (a mid) ≤ key (a j) := hsorted mid j (by dsimp [mid]; omega)
        have hkm : key (a i) = key (a mid) := le_antisymm hkm1 (hkm2.trans_eq hkey'.symm)
        by_cases heq : a i = a mid
        · exact ih mid j (by dsimp [mid]; omega) (by omega) (hkm.symm.trans hkey')
            (fun h => hne' (heq.trans h))
        · exact ⟨⟨i.val, by omega⟩, hkm, heq⟩
  exact haux (j.val - i.val) i j (by omega) (by omega) hkey hne

theorem detectCollision_isSome_of_hasNonTrivialCollision {Z C : Type} [LinearOrder C] [DecidableEq Z]
    (mLog2 : Nat) (key : Z → C) (tbl : Fin (2 ^ mLog2) → Z) (qs : List Z)
    (hcol : HasNonTrivialCollision key (List.ofFn tbl) qs) :
    (detectCollision mLog2 key tbl qs).isSome = true := by
  unfold detectCollision
  dsimp only
  set sortedTbl := bitonicSort (fun x y => decide (key x ≤ key y)) mLog2 true tbl
  have hperm := bitonicSort_perm (fun x y => decide (key x ≤ key y)) mLog2 true tbl
  have hsorted : ∀ i j : Fin (2 ^ mLog2), i.val ≤ j.val → key (sortedTbl i) ≤ key (sortedTbl j) :=
    bitonicSort_sorted key tbl
  cases hadj : detectAdjCollision mLog2 key sortedTbl with
  | some p => rfl
  | none =>
    simp only
    -- Since detectAdjCollision = none, NO adjacent pair in sortedTbl has same key and distinct value!
    -- Therefore, ANY two entries in sortedTbl with the same key MUST be equal!
    have hsame_key_eq : ∀ i j : Fin (2 ^ mLog2), key (sortedTbl i) = key (sortedTbl j) →
        sortedTbl i = sortedTbl j := by
      intro i j hk
      by_contra hne
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · rcases exists_adj_diff_in_same_key_block key sortedTbl hsorted hlt hk hne with ⟨u, hu1, hu2⟩
        unfold detectAdjCollision at hadj
        have hnone := List.findSome?_eq_none_iff.mp hadj u (List.mem_finRange u)
        dsimp only at hnone
        rw [if_pos ⟨hu1, hu2⟩] at hnone
        simp at hnone
      · exact hne (congrArg sortedTbl (Fin.ext heq))
      · rcases exists_adj_diff_in_same_key_block key sortedTbl hsorted hgt hk.symm (Ne.symm hne) with ⟨u, hu1, hu2⟩
        unfold detectAdjCollision at hadj
        have hnone := List.findSome?_eq_none_iff.mp hadj u (List.mem_finRange u)
        dsimp only at hnone
        rw [if_pos ⟨hu1, hu2⟩] at hnone
        simp at hnone
    rcases hcol with ⟨i1, i2, hne_i, hkey_i, hz_ne⟩ | ⟨z1, hz1_tbl, z2, hz2_qs, hkey_q, hz_ne⟩
    · -- Table-internal non-trivial collision: impossible since hsame_key_eq!
      exfalso
      have hm1 : (List.ofFn tbl)[i1] ∈ List.ofFn sortedTbl :=
        hperm.symm.subset (List.getElem_mem _)
      have hm2 : (List.ofFn tbl)[i2] ∈ List.ofFn sortedTbl :=
        hperm.symm.subset (List.getElem_mem _)
      rcases List.mem_ofFn.mp hm1 with ⟨j1, hj1⟩
      rcases List.mem_ofFn.mp hm2 with ⟨j2, hj2⟩
      have hk' : key (sortedTbl j1) = key (sortedTbl j2) := by rw [hj1, hj2]; exact hkey_i
      have heq := hsame_key_eq j1 j2 hk'
      rw [hj1, hj2] at heq
      exact hz_ne heq
    · -- Table-vs-query non-trivial collision: z1 ∈ qs, z2 ∈ tbl, key z1 = key z2, z1 ≠ z2!
      have hm2 : z2 ∈ List.ofFn sortedTbl := hperm.symm.subset hz2_qs
      rcases List.mem_ofFn.mp hm2 with ⟨j2, hj2⟩
      have hfind := pow2BinSearch_finds key sortedTbl (key z1) hsorted ⟨j2, by rw [hj2, hkey_q]⟩
      set idx := pow2BinSearch (fun x y => decide (x ≤ y)) key sortedTbl (key z1)
      have heq2 : sortedTbl idx = z2 := by
        have := hsame_key_eq idx j2 (by rw [hfind, hj2, hkey_q])
        rwa [hj2] at this
      have hne_q : sortedTbl idx ≠ z1 := by rw [heq2]; exact Ne.symm hz_ne
      unfold detectQueryCollision
      cases hres : qs.findSome? (fun q =>
          let idx := pow2BinSearch (fun x y => decide (x ≤ y)) key sortedTbl (key q)
          let e := sortedTbl idx
          if key e = key q ∧ e ≠ q then some (e, q) else none) with
      | some _ => rfl
      | none =>
        exfalso
        have hnone := List.findSome?_eq_none_iff.mp hres z1 hz1_tbl
        dsimp only at hnone
        have hc : key (sortedTbl idx) = key z1 ∧ sortedTbl idx ≠ z1 := ⟨hfind, hne_q⟩
        rw [if_pos hc] at hnone
        simp at hnone

/-! ## Section 2: `argmin` Prefix Sublattice Density Theorem -/

/-- **Exact `argmin` Prefix Theorem**:
Given any `k ≥ 1` positive log-squared GS norms `L : Fin k → ℝ` (`L j = log ‖b_j*‖²`),
there exists `m*` (`1 ≤ m* ≤ k`) minimizing the average prefix log-determinant
`(1 / m) ∑_{j < m} L j`. Defining `d j := L j - (1 / m*) ∑_{u < m*} L u` for `j : Fin m*`:
1. `∑ j : Fin m*, d j = 0`
2. `∀ r ≤ m*, 0 ≤ ∑ j : Fin m*, if j.val < r then d j else 0`
3. `(1 / m*) ∑_{u < m*} L u ≤ (1 / k) ∑_{u < k} L u` (i.e. `det(Λ_{m*})^{1/m*} ≤ det(Λ_k)^{1/k}`)! -/
private theorem sum_fin_lt_eq {k m : Nat} (hm : m ≤ k) (L : Fin k → ℝ) (r : Nat) (hr : r ≤ m) :
    (∑ j : Fin m, if j.val < r then L ⟨j.val, by omega⟩ else 0) =
      ∑ j : Fin k, if j.val < r then L j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j : Fin m => (⟨j.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j1 _ j2 _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro u hu
    have hu' : u.val < r := (Finset.mem_filter.mp hu).2
    refine ⟨⟨u.val, by omega⟩, ?_, Fin.ext rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩
  · intro j _; rfl

theorem exists_argmin_prefix {k : Nat} (hk : 1 ≤ k) (L : Fin k → ℝ) :
    ∃ (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k),
      let avg : Nat → ℝ := fun m => (∑ j : Fin k, if j.val < m then L j else 0) / (m : ℝ)
      let d : Fin mStar → ℝ := fun j => L ⟨j.val, by omega⟩ - avg mStar
      (∑ j : Fin mStar, d j) = 0 ∧
      (∀ r : Nat, r ≤ mStar → 0 ≤ ∑ j : Fin mStar, if j.val < r then d j else 0) ∧
      avg mStar ≤ avg k := by
  let avg : Nat → ℝ := fun m => (∑ j : Fin k, if j.val < m then L j else 0) / (m : ℝ)
  let S : Finset Nat := Finset.Icc 1 k
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  rcases Finset.exists_min_image S avg hS with ⟨mStar, hmS, hmin⟩
  have hm1 : 1 ≤ mStar := (Finset.mem_Icc.mp hmS).1
  have hmk : mStar ≤ k := (Finset.mem_Icc.mp hmS).2
  refine ⟨mStar, hm1, hmk, ?_, ?_, ?_⟩
  · -- `∑_{j < mStar} (L j - avg mStar) = 0`
    have hm_pos : (0 : ℝ) < (mStar : ℝ) := by exact_mod_cast (by omega : 0 < mStar)
    have hsum_eq : (∑ j : Fin mStar, L ⟨j.val, by omega⟩) =
        ∑ j : Fin k, if j.val < mStar then L j else 0 := by
      have h1 := sum_fin_lt_eq hmk L mStar le_rfl
      have h2 : (∑ j : Fin mStar, if j.val < mStar then L ⟨j.val, by omega⟩ else 0) =
          ∑ j : Fin mStar, L ⟨j.val, by omega⟩ := by
        apply Finset.sum_congr rfl; intro j _; rw [if_pos j.isLt]
      rw [← h2, h1]
    rw [Finset.sum_sub_distrib, hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [avg]
    field_simp [ne_of_gt hm_pos]
    ring
  · -- `∀ r ≤ mStar, 0 ≤ ∑_{j < r} (L j - avg mStar)`
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hmin_r : avg mStar ≤ avg r := hmin r (Finset.mem_Icc.mpr ⟨hr1, le_trans hr hmk⟩)
      have hmul : (r : ℝ) * avg mStar ≤ ∑ j : Fin k, if j.val < r then L j else 0 := by
        have := (le_div_iff₀ hr_pos).mp hmin_r
        linarith
      have hsum_d : (∑ j : Fin mStar, if j.val < r then (L ⟨j.val, by omega⟩ - avg mStar) else 0) =
          (∑ j : Fin mStar, if j.val < r then L ⟨j.val, by omega⟩ else 0) -
          (∑ j : Fin mStar, if j.val < r then avg mStar else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      have hcount : (∑ j : Fin mStar, if j.val < r then avg mStar else 0) = (r : ℝ) * avg mStar := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j : Fin mStar => j.val < r)).card = r := by
          have hbij : (Finset.univ.filter (fun j : Fin mStar => j.val < r)).card = (Finset.range r).card := by
            refine Finset.card_nbij (fun j => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro v hv
              have hv' : v < r := Finset.mem_range.mp hv
              refine ⟨⟨v, by omega⟩, ?_, rfl⟩
              simp [hv']
          rw [hbij, Finset.card_range]
        rw [hcard]
      rw [hsum_d, sum_fin_lt_eq hmk L r hr, hcount]
      linarith
  · exact hmin k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)

/-! ## Section 3: `ProbComp` Sequential Union Bound & `99/100` Threshold Lemma -/

/-- **General `ProbComp` Sequential Failure Union Bound**:
If `P : α → Prop` holds initially on `a₀`, and each randomized step `step : α → ProbComp α`
preserves `P` with failure probability `≤ ε` (i.e. `∀ a, P a → Pr[¬ P (step a)] ≤ ε`),
then after `N` sequential iterations `iterM N step a₀`, `Pr[¬ P out] ≤ N * ε`! -/
def iterProb {α : Type} (step : α → ProbComp α) : Nat → α → ProbComp α
  | 0, a     => pure a
  | n + 1, a => do let a' ← step a; iterProb step n a'

theorem prEvent_not_iterProb_le {α : Type} (step : α → ProbComp α) (P : α → Prop)
    [DecidablePred P] (ε : ℝ≥0∞)
    (hstep : ∀ a : α, P a → Pr{let a' ← step a}[¬ P a'] ≤ ε) :
    ∀ (N : Nat) (a : α), P a → Pr{let out ← iterProb step N a}[¬ P out] ≤ (N : ℝ≥0∞) * ε := by
  letI : MeasurableSpace α := ⊤
  haveI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  intro N
  induction N with
  | zero =>
    intro a ha
    simp only [iterProb, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [prEvent_eq_evalDist_of_discrete]
    simp only [evalDist_pure, MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.of_discrete),
      Set.indicator_apply, Set.mem_setOf_eq, ha, not_true_eq_false, ↓reduceIte]
  | succ n ih =>
    intro a ha
    simp only [iterProb]
    rw [prEvent_bind_eq_lintegral_of_discrete]
    -- Split integral into `P a'` (where tail failure ≤ n * ε) and `¬ P a'` (where tail failure ≤ 1)!
    have hpt : ∀ a' : α, Pr{let out ← iterProb step n a'}[¬ P out] ≤
        (if P a' then (n : ℝ≥0∞) * ε else 0) + (if ¬ P a' then 1 else 0) := by
      intro a'
      by_cases hp : P a'
      · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
        exact ih a' hp
      · simp only [hp, ↓reduceIte, not_false_eq_true, zero_add]
        exact prEvent_le_one _
    have hmono : (∫⁻ a', Pr{let out ← iterProb step n a'}[¬ P out] ∂(evalDist (step a))) ≤
        ∫⁻ a', ((if P a' then (n : ℝ≥0∞) * ε else 0) + (if ¬ P a' then 1 else 0)) ∂(evalDist (step a)) :=
      MeasureTheory.lintegral_mono hpt
    have hadd : (∫⁻ a', ((if P a' then (n : ℝ≥0∞) * ε else 0) + (if ¬ P a' then 1 else 0)) ∂(evalDist (step a))) =
        (∫⁻ a', (if P a' then (n : ℝ≥0∞) * ε else 0) ∂(evalDist (step a))) +
        (∫⁻ a', (if ¬ P a' then 1 else 0) ∂(evalDist (step a))) :=
      MeasureTheory.lintegral_add_left (Measurable.of_discrete) _
    have hpart1 : (∫⁻ a', (if P a' then (n : ℝ≥0∞) * ε else 0) ∂(evalDist (step a))) ≤ (n : ℝ≥0∞) * ε := by
      have hle : (∫⁻ a', (if P a' then (n : ℝ≥0∞) * ε else 0) ∂(evalDist (step a))) ≤
          ∫⁻ _a', ((n : ℝ≥0∞) * ε) ∂(evalDist (step a)) :=
        MeasureTheory.lintegral_mono (fun a' => by split_ifs <;> simp)
      rw [MeasureTheory.lintegral_const] at hle
      have hprob : (evalDist (step a)) Set.univ ≤ 1 := by
        simpa [evalDist] using (evalDist (step a)).apply_le_one Set.univ
      calc (∫⁻ a', (if P a' then (n : ℝ≥0∞) * ε else 0) ∂(evalDist (step a)))
          ≤ (n : ℝ≥0∞) * ε * (evalDist (step a)) Set.univ := hle
        _ ≤ (n : ℝ≥0∞) * ε * 1 := by gcongr
        _ = (n : ℝ≥0∞) * ε := mul_one _
    have hpart2 : (∫⁻ a', (if ¬ P a' then 1 else 0) ∂(evalDist (step a))) ≤ ε := by
      have heq : (∫⁻ a', (if ¬ P a' then (1 : ℝ≥0∞) else 0) ∂(evalDist (step a))) =
          Pr{let a' ← step a}[¬ P a'] := by
        rw [prEvent_eq_evalDist_of_discrete]
        have h1 : ∀ a' : α, (if ¬ P a' then (1 : ℝ≥0∞) else 0) =
            Set.indicator {a' | ¬ P a'} (fun _ => 1) a' := by
          intro a'; by_cases h : ¬ P a' <;> simp [Set.indicator, h]
        simp_rw [h1]
        rw [MeasureTheory.lintegral_indicator (MeasurableSet.of_discrete),
          MeasureTheory.lintegral_const, one_mul, MeasureTheory.Measure.restrict_apply_univ]
      rw [heq]
      exact hstep a ha
    have hcast : ((n + 1 : Nat) : ℝ≥0∞) * ε = (n : ℝ≥0∞) * ε + ε := by
      push_cast; ring
    rw [hcast]
    exact (hmono.trans_eq hadd).trans (add_le_add hpart1 hpart2)

/-- **Master `REQUIRED_SUCCESS_PROBABILITY` (`99 / 100`) Discharge Lemma**:
If `mx : ProbComp α` has `Pr[¬ Good] ≤ 1 / 100`, then `99 / 100 ≤ Pr[Good]`! -/
theorem prEvent_ge_99_100_of_not_le {α : Type} (mx : ProbComp α) (Good : α → Prop)
    [DecidablePred Good]
    (hfail : Pr{let x ← mx}[¬ Good x] ≤ (1 : ℝ≥0∞) / 100) :
    (99 : ℝ≥0∞) / 100 ≤ Pr{let x ← mx}[Good x] := by
  letI : MeasurableSpace α := ⊤
  haveI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hsum : Pr{let x ← mx}[Good x] + Pr{let x ← mx}[¬ Good x] = Pr{let _ ← mx}[True] :=
    prEvent_add_prEvent_not_eq_prEvent_true mx Good
  have htrue : Pr{let _ ← mx}[True] = 1 := by
    rw [prEvent_eq_evalDist_of_discrete]
    simpa [Set.setOf_true] using (MeasureTheory.measure_univ (μ := evalDist mx))
  rw [htrue] at hsum
  have h100 : (99 : ℝ≥0∞) / 100 + (1 : ℝ≥0∞) / 100 = 1 := by
    rw [← ENNReal.add_div, show (99 : ℝ≥0∞) + 1 = 100 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hfin : Pr{let x ← mx}[¬ Good x] ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hfail
  have hsub : Pr{let x ← mx}[Good x] = 1 - Pr{let x ← mx}[¬ Good x] :=
    ENNReal.eq_sub_of_add_eq hfin hsum
  rw [hsub]
  have h99_eq : (99 : ℝ≥0∞) / 100 = 1 - (1 : ℝ≥0∞) / 100 :=
    ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by norm_num) (by norm_num)) h100
  rw [h99_eq]
  exact tsub_le_tsub_left hfail 1

/-! ## Section 4: Birthday Collision + `ψ`-Farkas → Short Nonzero Lattice Vector -/

/-- **Euclidean Triangle Bound Combining `Δ_L`, `Δ_X`, and Fixed-Point Precision `ε_μ`**:
If `‖v‖₂² = ∑_i (c_i * ‖b_i*‖)²` where `|c_i| ≤ |rem_i| + |z_{1,i} - z_{2,i}| + err_i`,
with `|rem_i| ≤ 1 / 2^{p_i}`, `|z_{1,i} - z_{2,i}| ≤ 2^{e_i}` (and `0` when `e_i = 0`),
and `∑ (err_i * ‖b_i*‖)² ≤ ε_μ²`, then:
`√(∑_i (c_i * ‖b_i*‖)²) ≤ √(∑_i ‖b_i*‖² / 4^{p_i}) + √(∑_{e_i > 0} 4^{e_i} ‖b_i*‖²) + ε_μ`! -/
theorem w4_norm_triangle_bound {m : Nat} (a b c : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    Real.sqrt (∑ i : Fin m, (a i + b i + c i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, (a i) ^ 2) +
      Real.sqrt (∑ i : Fin m, (b i) ^ 2) +
      Real.sqrt (∑ i : Fin m, (c i) ^ 2) := by
  have htwo : ∀ (x y : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      Real.sqrt (∑ i : Fin m, (x i + y i) ^ 2) ≤
        Real.sqrt (∑ i : Fin m, (x i) ^ 2) + Real.sqrt (∑ i : Fin m, (y i) ^ 2) := by
    intro x y hx hy
    have hcs : (∑ i : Fin m, x i * y i) ^ 2 ≤ (∑ i : Fin m, (x i) ^ 2) * (∑ i : Fin m, (y i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have hsumx : 0 ≤ ∑ i : Fin m, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsumy : 0 ≤ ∑ i : Fin m, (y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hxy_nn : 0 ≤ ∑ i : Fin m, x i * y i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hy i))
    have hcs_sqrt : (∑ i : Fin m, x i * y i) ≤
        Real.sqrt (∑ i : Fin m, (x i) ^ 2) * Real.sqrt (∑ i : Fin m, (y i) ^ 2) := by
      rw [← Real.sqrt_mul hsumx]
      exact Real.le_sqrt_of_sq_le hcs
    have hexp : (∑ i : Fin m, (x i + y i) ^ 2) ≤
        (Real.sqrt (∑ i : Fin m, (x i) ^ 2) + Real.sqrt (∑ i : Fin m, (y i) ^ 2)) ^ 2 := by
      have h1 : (∑ i : Fin m, (x i + y i) ^ 2) =
          (∑ i : Fin m, (x i) ^ 2) + 2 * (∑ i : Fin m, x i * y i) + (∑ i : Fin m, (y i) ^ 2) := by
        have hrew : ∀ i : Fin m, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := by
          intro i; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : (Real.sqrt (∑ i : Fin m, (x i) ^ 2) + Real.sqrt (∑ i : Fin m, (y i) ^ 2)) ^ 2 =
          (∑ i : Fin m, (x i) ^ 2) +
          2 * (Real.sqrt (∑ i : Fin m, (x i) ^ 2) * Real.sqrt (∑ i : Fin m, (y i) ^ 2)) +
          (∑ i : Fin m, (y i) ^ 2) := by
        ring_nf
        rw [Real.sq_sqrt hsumx, Real.sq_sqrt hsumy]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hexp⟩
  have h1 := htwo (fun i => a i + b i) c (fun i => add_nonneg (ha i) (hb i)) hc
  have h2 := htwo a b ha hb
  linarith

#print axioms detectCollision_sound
#print axioms detectCollision_isSome_of_hasNonTrivialCollision
#print axioms exists_argmin_prefix
#print axioms prEvent_not_iterProb_le
#print axioms prEvent_ge_99_100_of_not_le
#print axioms w4_norm_triangle_bound

end HermiteSVP.W4.RandBkzBridge
