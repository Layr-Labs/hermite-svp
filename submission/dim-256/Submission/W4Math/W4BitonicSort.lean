import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic

/-!
# Wave-4 In-Place Bitonic Sort & Branchless Power-of-2 Binary Search

Proves complete functional correctness of:
1. **In-place Bitonic Sort** (`bitonicSort k a`) on arrays of length `2^k`:
   - `bitonicSort_perm`: output is a permutation of input.
   - `bitonicSort_sorted`: output is monotone (`∀ i ≤ j, key (out i) ≤ key (out j)`),
     proved via Knuth's 0-1 Principle in pure Lean 4!
2. **Adjacent-Scan Table Collision Detector** (`sorted_not_nodup_exists_adj`):
   - On any sorted array, `¬ (toList.map key).Nodup → ∃ i < n - 1, key (a i) = key (a (i+1))`!
3. **Branchless `k`-Step Power-of-2 Binary Search** (`pow2BinSearch`):
   - `pow2BinSearch_finds`: whenever `a` is sorted and `∃ idx, key (a idx) = target`,
     `key (a (pow2BinSearch ... target)) = target`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.BitonicSort

private theorem two_pow_succ_eq (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ]; omega

/-! ## Section 1: Pure Compare-and-Swap Network Primitives on `Fin (2^k) → α` -/

def casAt {n : Nat} {α : Type} (le : α → α → Bool) (asc : Bool)
    (i j : Fin n) (a : Fin n → α) : Fin n → α :=
  let ai := a i
  let aj := a j
  let doSwap := if asc then !le ai aj else !le aj ai
  if doSwap then
    fun t => if t = i then aj else if t = j then ai else a t
  else a

private theorem ofFn_comp_equiv_perm {n : Nat} {α : Type} (e : Fin n ≃ Fin n) (a : Fin n → α) :
    List.Perm (List.ofFn (a ∘ e)) (List.ofFn a) := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hcnt : ∀ f : Fin n → α,
      (List.ofFn f).count x = ∑ t : Fin n, if f t = x then 1 else 0 := by
    intro f
    rw [List.count_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
    have hnd : ((List.finRange n).filter ((fun y => y == x) ∘ f)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange n).filter ((fun y => y == x) ∘ f)).toFinset =
        Finset.univ.filter (fun t : Fin n => f t = x) := by
      ext t; simp
    rw [hset, Finset.card_filter]
  rw [hcnt, hcnt]
  exact Finset.sum_equiv e (by simp) (by intro t _; simp)

theorem casAt_perm {n : Nat} {α : Type} (le : α → α → Bool) (asc : Bool)
    {i j : Fin n} (hij : i ≠ j) (a : Fin n → α) :
    List.Perm (List.ofFn (casAt le asc i j a)) (List.ofFn a) := by
  unfold casAt
  dsimp only
  by_cases hdo : (if asc then !le (a i) (a j) else !le (a j) (a i)) = true
  · simp only [hdo, ↓reduceIte]
    have hsw_eq : (fun t : Fin n => if t = i then a j else if t = j then a i else a t) =
        a ∘ Equiv.swap i j := by
      funext t
      by_cases hti : t = i
      · subst hti; simp [Equiv.swap_apply_left]
      · by_cases htj : t = j
        · subst htj; simp [hti, Equiv.swap_apply_right]
        · simp [hti, htj, Equiv.swap_apply_of_ne_of_ne hti htj]
    rw [hsw_eq]
    exact ofFn_comp_equiv_perm (Equiv.swap i j) a
  · simp only [hdo, ↓reduceIte]
    exact List.Perm.refl _

/-! ## Section 2: Recursive Bitonic Merge & Bitonic Sort -/

def bitonicSplit {k : Nat} {α : Type} (le : α → α → Bool) (asc : Bool)
    (a : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ (k + 1)) → α := fun t =>
  if h : t.val < 2 ^ k then
    let j : Fin (2 ^ (k + 1)) := ⟨t.val + 2 ^ k, by have := two_pow_succ_eq k; omega⟩
    let doSwap := if asc then !le (a t) (a j) else !le (a j) (a t)
    if doSwap then a j else a t
  else
    let i : Fin (2 ^ (k + 1)) := ⟨t.val - 2 ^ k, by have := two_pow_succ_eq k; have := t.isLt; omega⟩
    let doSwap := if asc then !le (a i) (a t) else !le (a t) (a i)
    if doSwap then a i else a t

def leftHalf {k : Nat} {α : Type} (a : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => a ⟨i.val, by have := two_pow_succ_eq k; have := i.isLt; omega⟩

def rightHalf {k : Nat} {α : Type} (a : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => a ⟨i.val + 2 ^ k, by have := two_pow_succ_eq k; have := i.isLt; omega⟩

def combineHalves {k : Nat} {α : Type} (l r : Fin (2 ^ k) → α) : Fin (2 ^ (k + 1)) → α :=
  fun t => if h : t.val < 2 ^ k then l ⟨t.val, h⟩
           else r ⟨t.val - 2 ^ k, by have := two_pow_succ_eq k; have := t.isLt; omega⟩

def bitonicMerge {α : Type} (le : α → α → Bool) :
    (k : Nat) → Bool → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α)
  | 0, _, a => a
  | k + 1, asc, a =>
    let s := bitonicSplit le asc a
    combineHalves (bitonicMerge le k asc (leftHalf s)) (bitonicMerge le k asc (rightHalf s))

def bitonicSort {α : Type} (le : α → α → Bool) :
    (k : Nat) → Bool → (Fin (2 ^ k) → α) → (Fin (2 ^ k) → α)
  | 0, _, a => a
  | k + 1, asc, a =>
    let l := bitonicSort le k true (leftHalf a)
    let r := bitonicSort le k false (rightHalf a)
    bitonicMerge le (k + 1) asc (combineHalves l r)

/-! ## Section 3: Permutation Invariance of `bitonicSort` -/

private theorem ofFn_combineHalves {k : Nat} {α : Type} (l r : Fin (2 ^ k) → α) :
    List.ofFn (combineHalves l r) = List.ofFn l ++ List.ofFn r := by
  apply List.ext_getElem
  · simp [two_pow_succ_eq]
  · intro idx h1 h2
    simp only [List.getElem_ofFn, combineHalves]
    by_cases hlt : idx < 2 ^ k
    · rw [dif_pos hlt, List.getElem_append_left (by simp [hlt])]; simp
    · rw [dif_neg hlt, List.getElem_append_right (by simp; omega)]; simp

private theorem combineHalves_left_right {k : Nat} {α : Type} (a : Fin (2 ^ (k + 1)) → α) :
    combineHalves (leftHalf a) (rightHalf a) = a := by
  funext t
  unfold combineHalves leftHalf rightHalf
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

theorem bitonicSplit_perm {k : Nat} {α : Type} (le : α → α → Bool) (asc : Bool)
    (a : Fin (2 ^ (k + 1)) → α) :
    List.Perm (List.ofFn (bitonicSplit le asc a)) (List.ofFn a) := by
  let step : (m : Nat) → (hm : m ≤ 2 ^ k) → (Fin (2 ^ (k + 1)) → α) := fun m hm t =>
    if h : t.val < m then
      let j : Fin (2 ^ (k + 1)) := ⟨t.val + 2 ^ k, by have := two_pow_succ_eq k; omega⟩
      let doSwap := if asc then !le (a t) (a j) else !le (a j) (a t)
      if doSwap then a j else a t
    else if h2 : 2 ^ k ≤ t.val ∧ t.val - 2 ^ k < m then
      let i : Fin (2 ^ (k + 1)) := ⟨t.val - 2 ^ k, by have := two_pow_succ_eq k; have := t.isLt; omega⟩
      let doSwap := if asc then !le (a i) (a t) else !le (a t) (a i)
      if doSwap then a i else a t
    else a t
  have hperm : ∀ m (hm : m ≤ 2 ^ k), List.Perm (List.ofFn (step m hm)) (List.ofFn a) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have heq : step 0 hm = a := by funext t; simp [step]
      rw [heq]
    | succ r ih =>
      intro hr
      let i : Fin (2 ^ (k + 1)) := ⟨r, by have := two_pow_succ_eq k; omega⟩
      let j : Fin (2 ^ (k + 1)) := ⟨r + 2 ^ k, by have := two_pow_succ_eq k; omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp only [i, j] at this; omega
      have hstep_eq : step (r + 1) hr = casAt le asc i j (step r (by omega)) := by
        funext t
        have hsi : step r (by omega) i = a i := by
          simp only [step, i]
          rw [dif_neg (by omega), dif_neg (by omega)]
        have hsj : step r (by omega) j = a j := by
          simp only [step, j]
          rw [dif_neg (by omega), dif_neg (by omega)]
        unfold casAt
        rw [hsi, hsj]
        simp only [apply_ite (fun f : Fin (2 ^ (k + 1)) → α => f t)]
        by_cases hti : t = i
        · subst hti
          have h1 : i.val < r + 1 := by dsimp only [i]; omega
          simp only [↓reduceIte, hsi]
          simp only [step, h1, ↓reduceDIte]
          have hj_eq : (⟨i.val + 2 ^ k, by have := two_pow_succ_eq k; omega⟩ : Fin (2 ^ (k + 1))) = j := by
            ext; rfl
          simp only [hj_eq]
        · by_cases htj : t = j
          · subst htj
            have h1 : ¬ (j.val < r + 1) := by dsimp only [j]; omega
            have h2 : 2 ^ k ≤ j.val ∧ j.val - 2 ^ k < r + 1 := by dsimp only [j]; omega
            simp only [hti, ↓reduceIte, hsj]
            simp only [step, h1, ↓reduceDIte, h2]
            have hi_eq : (⟨j.val - 2 ^ k, by have := two_pow_succ_eq k; have := j.isLt; omega⟩ : Fin (2 ^ (k + 1))) = i := by
              ext; dsimp only [i, j]; omega
            simp only [hi_eq]
            by_cases hdo : (if asc then !le (a i) (a j) else !le (a j) (a i)) = true <;> simp [hdo]
          · have hti' : t.val ≠ r := fun h => hti (Fin.ext h)
            have htj' : t.val ≠ r + 2 ^ k := fun h => htj (Fin.ext h)
            have hnot_ij : (if (if asc then !le (a i) (a j) else !le (a j) (a i)) = true then
                (if t = i then a j else if t = j then a i else step r (by omega) t)
                else step r (by omega) t) = step r (by omega) t := by
              simp [hti, htj]
            rw [hnot_ij]
            simp only [step]
            by_cases h1 : t.val < r
            · rw [dif_pos (by omega), dif_pos h1]
            · rw [dif_neg (by omega), dif_neg h1]
              by_cases h2 : 2 ^ k ≤ t.val ∧ t.val - 2 ^ k < r
              · rw [dif_pos (by omega), dif_pos h2]
              · rw [dif_neg (by omega), dif_neg h2]
      rw [hstep_eq]
      exact (casAt_perm le asc hij _).trans (ih (by omega))
  have hfull : step (2 ^ k) le_rfl = bitonicSplit le asc a := by
    funext t
    unfold bitonicSplit
    simp only [step]
    by_cases h : t.val < 2 ^ k
    · rw [dif_pos h, dif_pos h]
    · have h2 : 2 ^ k ≤ t.val ∧ t.val - 2 ^ k < 2 ^ k := by
        have ht := t.isLt; have := two_pow_succ_eq k; omega
      rw [dif_neg h, dif_pos h2, dif_neg h]
  rw [← hfull]
  exact hperm (2 ^ k) le_rfl

theorem bitonicMerge_perm {α : Type} (le : α → α → Bool) (k : Nat) (asc : Bool)
    (a : Fin (2 ^ k) → α) :
    List.Perm (List.ofFn (bitonicMerge le k asc a)) (List.ofFn a) := by
  induction k generalizing asc with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    simp only [bitonicMerge, ofFn_combineHalves]
    have h1 := List.Perm.append (ih asc (leftHalf (bitonicSplit le asc a)))
      (ih asc (rightHalf (bitonicSplit le asc a)))
    have h2 : List.ofFn (leftHalf (bitonicSplit le asc a)) ++ List.ofFn (rightHalf (bitonicSplit le asc a)) =
        List.ofFn (bitonicSplit le asc a) := by
      rw [← ofFn_combineHalves, combineHalves_left_right]
    rw [h2] at h1
    exact h1.trans (bitonicSplit_perm le asc a)

theorem bitonicSort_perm {α : Type} (le : α → α → Bool) (k : Nat) (asc : Bool)
    (a : Fin (2 ^ k) → α) :
    List.Perm (List.ofFn (bitonicSort le k asc a)) (List.ofFn a) := by
  induction k generalizing asc with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    simp only [bitonicSort]
    have hm := bitonicMerge_perm le (m + 1) asc
      (combineHalves (bitonicSort le m true (leftHalf a)) (bitonicSort le m false (rightHalf a)))
    have hlr : List.Perm
        (List.ofFn (combineHalves (bitonicSort le m true (leftHalf a)) (bitonicSort le m false (rightHalf a))))
        (List.ofFn a) := by
      rw [ofFn_combineHalves]
      have happ := List.Perm.append (ih true (leftHalf a)) (ih false (rightHalf a))
      have h2 : List.ofFn (leftHalf a) ++ List.ofFn (rightHalf a) = List.ofFn a := by
        rw [← ofFn_combineHalves, combineHalves_left_right]
      rw [h2] at happ
      exact happ
    exact hm.trans hlr

/-! ## Section 4: Knuth's 0-1 Principle & Complete Sortedness Proof of `bitonicSort` -/

def leBool (x y : Bool) : Bool := (!x) || y

theorem bitonicSplit_comp_mono {k : Nat} {α : Type} (le : α → α → Bool)
    (φ : α → Bool) (hφ : ∀ x y, le x y = true → leBool (φ x) (φ y) = true)
    (htot : ∀ x y, le x y = true ∨ le y x = true)
    (asc : Bool) (a : Fin (2 ^ (k + 1)) → α) :
    φ ∘ bitonicSplit le asc a = bitonicSplit leBool asc (φ ∘ a) := by
  funext t
  simp only [Function.comp_apply, bitonicSplit]
  by_cases h : t.val < 2 ^ k
  · simp only [h, ↓reduceDIte]
    let j : Fin (2 ^ (k + 1)) := ⟨t.val + 2 ^ k, by have := two_pow_succ_eq k; omega⟩
    have h1 := htot (a t) (a j)
    have h2 := hφ (a t) (a j)
    have h3 := hφ (a j) (a t)
    change φ (if (if asc then !le (a t) (a j) else !le (a j) (a t)) = true then a j else a t) =
      if (if asc then !leBool (φ (a t)) (φ (a j)) else !leBool (φ (a j)) (φ (a t))) = true then φ (a j) else φ (a t)
    cases asc <;> cases hle1 : le (a t) (a j) <;> cases hle2 : le (a j) (a t) <;>
      cases hfa : φ (a t) <;> cases hfb : φ (a j) <;> simp_all [leBool]
  · simp only [h, ↓reduceDIte]
    let i : Fin (2 ^ (k + 1)) := ⟨t.val - 2 ^ k, by have := two_pow_succ_eq k; have := t.isLt; omega⟩
    have h1 := htot (a i) (a t)
    have h2 := hφ (a i) (a t)
    have h3 := hφ (a t) (a i)
    change φ (if (if asc then !le (a i) (a t) else !le (a t) (a i)) = true then a i else a t) =
      if (if asc then !leBool (φ (a i)) (φ (a t)) else !leBool (φ (a t)) (φ (a i))) = true then φ (a i) else φ (a t)
    cases asc <;> cases hle1 : le (a i) (a t) <;> cases hle2 : le (a t) (a i) <;>
      cases hfa : φ (a i) <;> cases hfb : φ (a t) <;> simp_all [leBool]

theorem bitonicMerge_comp_mono {α : Type} (le : α → α → Bool)
    (φ : α → Bool) (hφ : ∀ x y, le x y = true → leBool (φ x) (φ y) = true)
    (htot : ∀ x y, le x y = true ∨ le y x = true) (k : Nat) (asc : Bool)
    (a : Fin (2 ^ k) → α) :
    φ ∘ bitonicMerge le k asc a = bitonicMerge leBool k asc (φ ∘ a) := by
  induction k generalizing asc with
  | zero => rfl
  | succ m ih =>
    funext t
    simp only [Function.comp_apply, bitonicMerge, combineHalves]
    by_cases h : t.val < 2 ^ m
    · simp only [h, ↓reduceDIte]
      have := congrFun (ih asc (leftHalf (bitonicSplit le asc a))) ⟨t.val, h⟩
      simp only [Function.comp_apply] at this
      rw [this, show φ ∘ leftHalf (bitonicSplit le asc a) = leftHalf (bitonicSplit leBool asc (φ ∘ a)) by
        funext i; exact congrFun (bitonicSplit_comp_mono le φ hφ htot asc a)
          ⟨i.val, by have := two_pow_succ_eq m; have := i.isLt; omega⟩]
    · simp only [h, ↓reduceDIte]
      have hsub : t.val - 2 ^ m < 2 ^ m := by have := two_pow_succ_eq m; have := t.isLt; omega
      have := congrFun (ih asc (rightHalf (bitonicSplit le asc a))) ⟨t.val - 2 ^ m, hsub⟩
      simp only [Function.comp_apply] at this
      rw [this, show φ ∘ rightHalf (bitonicSplit le asc a) = rightHalf (bitonicSplit leBool asc (φ ∘ a)) by
        funext i; exact congrFun (bitonicSplit_comp_mono le φ hφ htot asc a)
          ⟨i.val + 2 ^ m, by have := two_pow_succ_eq m; have := i.isLt; omega⟩]

theorem bitonicSort_comp_mono {α : Type} (le : α → α → Bool)
    (φ : α → Bool) (hφ : ∀ x y, le x y = true → leBool (φ x) (φ y) = true)
    (htot : ∀ x y, le x y = true ∨ le y x = true) (k : Nat) (asc : Bool)
    (a : Fin (2 ^ k) → α) :
    φ ∘ bitonicSort le k asc a = bitonicSort leBool k asc (φ ∘ a) := by
  induction k generalizing asc with
  | zero => rfl
  | succ m ih =>
    simp only [bitonicSort]
    rw [bitonicMerge_comp_mono le φ hφ htot (m + 1) asc]
    congr 1
    funext t
    simp only [Function.comp_apply, combineHalves]
    by_cases h : t.val < 2 ^ m
    · simp only [h, ↓reduceDIte]
      exact congrFun (ih true (leftHalf a)) ⟨t.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hsub : t.val - 2 ^ m < 2 ^ m := by have := two_pow_succ_eq m; have := t.isLt; omega
      exact congrFun (ih false (rightHalf a)) ⟨t.val - 2 ^ m, hsub⟩

def IsSortedBool {n : Nat} (asc : Bool) (a : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → leBool (if asc then a i else a j) (if asc then a j else a i) = true

def IsBitonicBool {n : Nat} (a : Fin n → Bool) : Prop :=
  (∃ p q : Nat, p ≤ q ∧ q ≤ n ∧ ∀ i : Fin n, a i = decide (p ≤ i.val ∧ i.val < q)) ∨
  (∃ p q : Nat, p ≤ q ∧ q ≤ n ∧ ∀ i : Fin n, a i = !decide (p ≤ i.val ∧ i.val < q))

private theorem bitonicSplit_bool_left {k : Nat} (asc : Bool) (a : Fin (2 ^ (k + 1)) → Bool)
    (i : Fin (2 ^ k)) :
    leftHalf (bitonicSplit leBool asc a) i =
      if asc then (leftHalf a i && rightHalf a i) else (leftHalf a i || rightHalf a i) := by
  unfold leftHalf rightHalf bitonicSplit
  simp only [i.isLt, ↓reduceDIte]
  cases asc <;> cases a ⟨i.val, _⟩ <;> cases a ⟨i.val + 2 ^ k, _⟩ <;> rfl

private theorem bitonicSplit_bool_right {k : Nat} (asc : Bool) (a : Fin (2 ^ (k + 1)) → Bool)
    (i : Fin (2 ^ k)) :
    rightHalf (bitonicSplit leBool asc a) i =
      if asc then (leftHalf a i || rightHalf a i) else (leftHalf a i && rightHalf a i) := by
  unfold leftHalf rightHalf bitonicSplit
  have hnot : ¬ (i.val + 2 ^ k < 2 ^ k) := by omega
  simp only [hnot, ↓reduceDIte]
  have hsub : (⟨i.val + 2 ^ k - 2 ^ k, by have := two_pow_succ_eq k; have := i.isLt; omega⟩ : Fin (2 ^ (k + 1))) =
      ⟨i.val, by have := two_pow_succ_eq k; have := i.isLt; omega⟩ := by ext; dsimp only; omega
  rw [hsub]
  cases asc <;> cases a ⟨i.val, _⟩ <;> cases a ⟨i.val + 2 ^ k, _⟩ <;> rfl

theorem bitonicSplit_bool_preserves {k : Nat} (asc : Bool) (a : Fin (2 ^ (k + 1)) → Bool)
    (hb : IsBitonicBool a) :
    IsBitonicBool (leftHalf (bitonicSplit leBool asc a)) ∧
    IsBitonicBool (rightHalf (bitonicSplit leBool asc a)) ∧
    (∀ i j : Fin (2 ^ k),
      leBool (if asc then leftHalf (bitonicSplit leBool asc a) i else rightHalf (bitonicSplit leBool asc a) j)
             (if asc then rightHalf (bitonicSplit leBool asc a) j else leftHalf (bitonicSplit leBool asc a) i) = true) := by
  have h2N : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := two_pow_succ_eq k
  have h010 : ∀ (p q : Nat) (hpq : p ≤ q) (hq : q ≤ 2 ^ (k + 1)),
      let f : Fin (2 ^ (k + 1)) → Bool := fun i => decide (p ≤ i.val ∧ i.val < q)
      let fAnd : Fin (2 ^ k) → Bool := fun i => leftHalf f i && rightHalf f i
      let fOr  : Fin (2 ^ k) → Bool := fun i => leftHalf f i || rightHalf f i
      IsBitonicBool fAnd ∧ IsBitonicBool fOr ∧ (∀ i j : Fin (2 ^ k), leBool (fAnd i) (fOr j) = true) := by
    intro p q hpq hq f fAnd fOr
    have hq2 : q ≤ 2 ^ k + 2 ^ k := h2N ▸ hq
    by_cases hlen : 2 ^ k ≤ q - p
    · refine ⟨Or.inl ⟨min p (2 ^ k), min (q - 2 ^ k) (2 ^ k), by omega, by omega, fun i => ?_⟩,
              Or.inl ⟨0, 2 ^ k, Nat.zero_le _, le_rfl, fun i => ?_⟩, fun i j => ?_⟩
      · simp only [fAnd, leftHalf, rightHalf, f]; have hi := i.isLt
        by_cases h1 : p ≤ i.val ∧ i.val < q <;> by_cases h2 : p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q <;>
          simp [h1, h2] <;> omega
      · simp only [fOr, leftHalf, rightHalf, f]; have hi := i.isLt
        by_cases h1 : p ≤ i.val ∧ i.val < q
        · simp [h1, hi]
        · have h2 : p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q := by omega
          simp [h2, hi]
      · have htrue : fOr j = true := by
          simp only [fOr, leftHalf, rightHalf, f]; have hj := j.isLt
          by_cases h1 : p ≤ j.val ∧ j.val < q
          · simp [h1]
          · have h2 : p ≤ j.val + 2 ^ k ∧ j.val + 2 ^ k < q := by omega
            simp [h2]
        rw [htrue]; cases fAnd i <;> rfl
    · have hAndF : ∀ i : Fin (2 ^ k), fAnd i = false := by
        intro i; simp only [fAnd, leftHalf, rightHalf, f]; have hi := i.isLt
        by_cases h1 : p ≤ i.val ∧ i.val < q <;> by_cases h2 : p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q <;>
          simp [h1, h2] <;> omega
      refine ⟨Or.inl ⟨0, 0, le_rfl, Nat.zero_le _, fun i => by simp [hAndF i]⟩, ?_, fun i j => by simp [hAndF i, leBool]⟩
      by_cases hqN : q ≤ 2 ^ k
      · exact Or.inl ⟨p, q, hpq, hqN, fun i => by
          simp only [fOr, leftHalf, rightHalf, f]; have hi := i.isLt
          have h2 : ¬ (p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q) := by omega
          simp [h2]⟩
      · by_cases hpN : 2 ^ k ≤ p
        · exact Or.inl ⟨p - 2 ^ k, q - 2 ^ k, by omega, by omega, fun i => by
            simp only [fOr, leftHalf, rightHalf, f]; have hi := i.isLt
            have h1 : ¬ (p ≤ i.val ∧ i.val < q) := by omega
            simp only [h1, decide_false, Bool.false_or]
            by_cases h2 : p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q
            · have h2' : p - 2 ^ k ≤ i.val ∧ i.val < q - 2 ^ k := by omega
              simp [h2, h2']
            · have h2' : ¬ (p - 2 ^ k ≤ i.val ∧ i.val < q - 2 ^ k) := by omega
              simp only [h2, h2', decide_false]⟩
        · exact Or.inr ⟨q - 2 ^ k, p, by omega, by omega, fun i => by
            simp only [fOr, leftHalf, rightHalf, f]; have hi := i.isLt
            by_cases h1 : p ≤ i.val ∧ i.val < q <;> by_cases h2 : p ≤ i.val + 2 ^ k ∧ i.val + 2 ^ k < q <;>
              simp [h1, h2] <;> omega⟩
  rcases hb with ⟨p, q, hpq, hq, ha⟩ | ⟨p, q, hpq, hq, ha⟩
  · have ⟨hA, hO, hAO⟩ := h010 p q hpq hq
    have hL : leftHalf (bitonicSplit leBool asc a) =
        if asc then (fun i => leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i &&
                               rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i)
        else (fun i => leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i ||
                       rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i) := by
      funext i; rw [bitonicSplit_bool_left]; simp only [leftHalf, rightHalf, ha]; cases asc <;> rfl
    have hR : rightHalf (bitonicSplit leBool asc a) =
        if asc then (fun i => leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i ||
                               rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i)
        else (fun i => leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i &&
                       rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i) := by
      funext i; rw [bitonicSplit_bool_right]; simp only [leftHalf, rightHalf, ha]; cases asc <;> rfl
    rw [hL, hR]
    cases asc
    · exact ⟨hO, hA, fun i j => hAO j i⟩
    · exact ⟨hA, hO, hAO⟩
  · have hneg : ∀ (g : Fin (2 ^ k) → Bool), IsBitonicBool g → IsBitonicBool (fun i => !g i) := by
      intro g hg
      rcases hg with ⟨p', q', h1, h2, h3⟩ | ⟨p', q', h1, h2, h3⟩
      · exact Or.inr ⟨p', q', h1, h2, fun i => by simp [h3 i]⟩
      · exact Or.inl ⟨p', q', h1, h2, fun i => by simp [h3 i]⟩
    have ⟨hA, hO, hAO⟩ := h010 p q hpq hq
    have hL : leftHalf (bitonicSplit leBool asc a) =
        if asc then (fun i => !(leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i ||
                                rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i))
        else (fun i => !(leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i &&
                         rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i)) := by
      funext i; rw [bitonicSplit_bool_left]; simp only [leftHalf, rightHalf, ha, Bool.not_or, Bool.not_and]; cases asc <;> rfl
    have hR : rightHalf (bitonicSplit leBool asc a) =
        if asc then (fun i => !(leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i &&
                                rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i))
        else (fun i => !(leftHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i ||
                         rightHalf (fun t => decide (p ≤ t.val ∧ t.val < q)) i)) := by
      funext i; rw [bitonicSplit_bool_right]; simp only [leftHalf, rightHalf, ha, Bool.not_or, Bool.not_and]; cases asc <;> rfl
    rw [hL, hR]
    have hle_neg : ∀ x y : Bool, leBool x y = true → leBool (!y) (!x) = true := by
      intro x y; cases x <;> cases y <;> simp [leBool]
    cases asc
    · exact ⟨hneg _ hA, hneg _ hO, fun i j => hle_neg _ _ (hAO i j)⟩
    · exact ⟨hneg _ hO, hneg _ hA, fun i j => hle_neg _ _ (hAO j i)⟩

theorem bitonicMerge_bool_sorted {k : Nat} (asc : Bool) (a : Fin (2 ^ k) → Bool)
    (hb : IsBitonicBool a) : IsSortedBool asc (bitonicMerge leBool k asc a) := by
  induction k with
  | zero =>
    intro i j _
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *)
    subst hij; simp only [bitonicMerge]; cases asc <;> cases a i <;> rfl
  | succ m ih =>
    simp only [bitonicMerge]
    have ⟨hL, hR, hLR⟩ := bitonicSplit_bool_preserves asc a hb
    have hsL := ih (leftHalf (bitonicSplit leBool asc a)) hL
    have hsR := ih (rightHalf (bitonicSplit leBool asc a)) hR
    have hpL := bitonicMerge_perm leBool m asc (leftHalf (bitonicSplit leBool asc a))
    have hpR := bitonicMerge_perm leBool m asc (rightHalf (bitonicSplit leBool asc a))
    intro i j hij
    unfold combineHalves
    by_cases hi : i.val < 2 ^ m <;> by_cases hj : j.val < 2 ^ m
    · simp only [hi, hj, ↓reduceDIte]
      exact hsL ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [hi, hj, ↓reduceDIte]
      have hj_sub : j.val - 2 ^ m < 2 ^ m := by have := two_pow_succ_eq m; have := j.isLt; omega
      have hmemL : bitonicMerge leBool m asc (leftHalf (bitonicSplit leBool asc a)) ⟨i.val, hi⟩ ∈
          List.ofFn (leftHalf (bitonicSplit leBool asc a)) :=
        hpL.subset (List.mem_ofFn.mpr ⟨⟨i.val, hi⟩, rfl⟩)
      have hmemR : bitonicMerge leBool m asc (rightHalf (bitonicSplit leBool asc a)) ⟨j.val - 2 ^ m, hj_sub⟩ ∈
          List.ofFn (rightHalf (bitonicSplit leBool asc a)) :=
        hpR.subset (List.mem_ofFn.mpr ⟨⟨j.val - 2 ^ m, hj_sub⟩, rfl⟩)
      rcases List.mem_ofFn.mp hmemL with ⟨i0, hi0⟩
      rcases List.mem_ofFn.mp hmemR with ⟨j0, hj0⟩
      rw [← hi0, ← hj0]; exact hLR i0 j0
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      have hi_sub : i.val - 2 ^ m < 2 ^ m := by have := two_pow_succ_eq m; have := i.isLt; omega
      have hj_sub : j.val - 2 ^ m < 2 ^ m := by have := two_pow_succ_eq m; have := j.isLt; omega
      exact hsR ⟨i.val - 2 ^ m, hi_sub⟩ ⟨j.val - 2 ^ m, hj_sub⟩ (by dsimp only; omega)

private theorem card_filter_lt_fin {n : Nat} (m : Nat) (hm : m ≤ n) :
    (Finset.univ.filter (fun u : Fin n => u.val < m)).card = m := by
  have h : (Finset.univ.filter (fun u : Fin n => u.val < m)).card = (Finset.range m).card := by
    refine Finset.card_nbij (fun u => u.val) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro u1 _ u2 _ heq; exact Fin.ext heq
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_range] at hv
      exact ⟨⟨v, by omega⟩, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
  rw [h, Finset.card_range]

private theorem combineHalves_sorted_isBitonic {k : Nat} (l r : Fin (2 ^ k) → Bool)
    (hl : IsSortedBool true l) (hr : IsSortedBool false r) :
    IsBitonicBool (combineHalves l r) := by
  classical
  let fl := Finset.univ.filter (fun i : Fin (2 ^ k) => l i = false)
  let tr := Finset.univ.filter (fun i : Fin (2 ^ k) => r i = true)
  have hfl_leN : fl.card ≤ 2 ^ k := by
    have := fl.card_le_univ; simpa using this
  have htr_leN : tr.card ≤ 2 ^ k := by
    have := tr.card_le_univ; simpa using this
  refine Or.inl ⟨fl.card, 2 ^ k + tr.card, by omega, by have := two_pow_succ_eq k; omega, ?_⟩
  intro idx
  unfold combineHalves
  by_cases h : idx.val < 2 ^ k
  · simp only [h, ↓reduceDIte]
    let i : Fin (2 ^ k) := ⟨idx.val, h⟩
    by_cases hli : l i = true
    · have hsub : fl ⊆ Finset.univ.filter (fun u : Fin (2 ^ k) => u.val < i.val) := by
        intro u hu
        have huf : l u = false := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hm := hl i u hge; simp [hli, huf, leBool] at hm
      have hcard : fl.card ≤ idx.val := by
        have h1 := Finset.card_le_card hsub
        rw [card_filter_lt_fin i.val (le_of_lt i.isLt)] at h1
        exact h1
      have hlt : idx.val < 2 ^ k + tr.card := by omega
      rw [hli]; simp [hcard, hlt]
    · have hlif : l i = false := Bool.eq_false_iff.mpr hli
      have hsup : Finset.univ.filter (fun u : Fin (2 ^ k) => u.val < i.val + 1) ⊆ fl := by
        intro u hu
        have hule : u.val ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm := hl u i hule; cases hlu : l u <;> simp [hlu, hlif, leBool] at hm ⊢
      have hcard : idx.val + 1 ≤ fl.card := by
        have h1 := Finset.card_le_card hsup
        rw [card_filter_lt_fin (i.val + 1) i.isLt] at h1
        exact h1
      have hnot : ¬ (fl.card ≤ idx.val) := by omega
      rw [hlif]; simp [hnot]
  · simp only [h, ↓reduceDIte]
    have hj_sub : idx.val - 2 ^ k < 2 ^ k := by have := two_pow_succ_eq k; have := idx.isLt; omega
    let j : Fin (2 ^ k) := ⟨idx.val - 2 ^ k, hj_sub⟩
    have hfl_le : fl.card ≤ idx.val := by omega
    by_cases hrj : r j = true
    · have hsup : Finset.univ.filter (fun u : Fin (2 ^ k) => u.val < j.val + 1) ⊆ tr := by
        intro u hu
        have hule : u.val ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hm := hr u j hule; cases hru : r u <;> simp [hru, hrj, leBool] at hm ⊢
      have hcard : j.val + 1 ≤ tr.card := by
        have h1 := Finset.card_le_card hsup
        rw [card_filter_lt_fin (j.val + 1) j.isLt] at h1
        exact h1
      have hlt : idx.val < 2 ^ k + tr.card := by dsimp only [j] at hcard; omega
      rw [hrj]; simp [hfl_le, hlt]
    · have hrjf : r j = false := Bool.eq_false_iff.mpr hrj
      have hsub : tr ⊆ Finset.univ.filter (fun u : Fin (2 ^ k) => u.val < j.val) := by
        intro u hu
        have hut : r u = true := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hm := hr j u hge; simp [hrjf, hut, leBool] at hm
      have hcard : tr.card ≤ j.val := by
        have h1 := Finset.card_le_card hsub
        rw [card_filter_lt_fin j.val (le_of_lt j.isLt)] at h1
        exact h1
      have hnot : ¬ (idx.val < 2 ^ k + tr.card) := by dsimp only [j] at hcard; omega
      rw [hrjf]; simp [hnot]

theorem bitonicSort_bool_sorted {k : Nat} (asc : Bool) (a : Fin (2 ^ k) → Bool) :
    IsSortedBool asc (bitonicSort leBool k asc a) := by
  induction k generalizing asc with
  | zero =>
    intro i j _
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *)
    subst hij; simp only [bitonicSort]; cases asc <;> cases a i <;> rfl
  | succ m ih =>
    simp only [bitonicSort]
    exact bitonicMerge_bool_sorted asc _ (combineHalves_sorted_isBitonic _ _ (ih true _) (ih false _))

theorem bitonicSort_sorted {k : Nat} {α β : Type} [LinearOrder β]
    (key : α → β) (a : Fin (2 ^ k) → α) :
    ∀ i j : Fin (2 ^ k), i.val ≤ j.val →
      key (bitonicSort (fun x y => decide (key x ≤ key y)) k true a i) ≤
      key (bitonicSort (fun x y => decide (key x ≤ key y)) k true a j) := by
  intro i j hij
  by_contra hgt
  push Not at hgt
  let out := bitonicSort (fun x y => decide (key x ≤ key y)) k true a
  let φ : α → Bool := fun x => decide (key (out j) < key x)
  have hφ : ∀ x y, decide (key x ≤ key y) = true → leBool (φ x) (φ y) = true := by
    intro x y hxy
    have hle : key x ≤ key y := of_decide_eq_true hxy
    simp only [φ, leBool]
    by_cases hx : key (out j) < key x
    · have hy : key (out j) < key y := lt_of_lt_of_le hx hle
      simp [hx, hy]
    · simp [hx]
  have htot : ∀ x y, decide (key x ≤ key y) = true ∨ decide (key y ≤ key x) = true := by
    intro x y
    rcases le_total (key x) (key y) with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  have hcomm := bitonicSort_comp_mono (fun x y => decide (key x ≤ key y)) φ hφ htot k true a
  have hsb := bitonicSort_bool_sorted true (φ ∘ a) i j hij
  rw [← hcomm] at hsb
  have hfi : (φ ∘ out) i = true := by simp [φ, out, hgt]
  have hfj : (φ ∘ out) j = false := by simp [φ, out]
  simp only [↓reduceIte, out] at hsb hfi hfj
  rw [hfi, hfj] at hsb
  simp [leBool] at hsb

/-! ## Section 5: Branchless `k`-Step Power-of-2 Binary Search & Adjacent Duplicate Scan -/

def pow2BinSearchAux {n : Nat} {α β : Type} (le : β → β → Bool) (key : α → β)
    (a : Fin n → α) (target : β) : (b : Nat) → (lo : Nat) → Nat
  | 0, lo => lo
  | b + 1, lo =>
    let mid := lo + 2 ^ b
    let lo' := if h : mid < n then (if le (key (a ⟨mid, h⟩)) target then mid else lo) else lo
    pow2BinSearchAux le key a target b lo'

def pow2BinSearch {k : Nat} {α β : Type} (le : β → β → Bool) (key : α → β)
    (a : Fin (2 ^ k) → α) (target : β) : Fin (2 ^ k) :=
  let res := pow2BinSearchAux le key a target k 0
  if h : res < 2 ^ k then ⟨res, h⟩ else ⟨0, Nat.two_pow_pos k⟩

theorem pow2BinSearchAux_eq_max {k : Nat} {α β : Type} [LinearOrder β]
    (key : α → β) (a : Fin (2 ^ k) → α) (target : β)
    (hsorted : ∀ i j : Fin (2 ^ k), i.val ≤ j.val → key (a i) ≤ key (a j))
    (idxStar : Fin (2 ^ k))
    (hle : key (a idxStar) ≤ target)
    (hmax : ∀ j : Fin (2 ^ k), idxStar.val < j.val → target < key (a j)) :
    ∀ b lo : Nat, lo ≤ idxStar.val → idxStar.val < lo + 2 ^ b → lo + 2 ^ b ≤ 2 ^ k →
      pow2BinSearchAux (fun x y => decide (x ≤ y)) key a target b lo = idxStar.val := by
  intro b
  induction b with
  | zero => intro lo h1 h2 _; simp only [pow2BinSearchAux]; omega
  | succ b ih =>
    intro lo h1 h2 h3
    simp only [pow2BinSearchAux]
    have hmid_lt : lo + 2 ^ b < 2 ^ k := by have := two_pow_succ_eq b; omega
    simp only [hmid_lt, ↓reduceDIte]
    by_cases hcmp : key (a ⟨lo + 2 ^ b, hmid_lt⟩) ≤ target
    · simp only [decide_eq_true hcmp, ↓reduceIte]
      have hge : lo + 2 ^ b ≤ idxStar.val := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hcmp (hmax ⟨lo + 2 ^ b, hmid_lt⟩ hlt)
      have h2' : idxStar.val < (lo + 2 ^ b) + 2 ^ b := by have := two_pow_succ_eq b; omega
      have h3' : (lo + 2 ^ b) + 2 ^ b ≤ 2 ^ k := by have := two_pow_succ_eq b; omega
      exact ih (lo + 2 ^ b) hge h2' h3'
    · simp only [decide_eq_false hcmp]
      push Not at hcmp
      have hlt : idxStar.val < lo + 2 ^ b := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (le_trans (hsorted ⟨lo + 2 ^ b, hmid_lt⟩ idxStar hge) hle) hcmp
      exact ih lo h1 hlt (le_of_lt hmid_lt)

theorem pow2BinSearch_finds {k : Nat} {α β : Type} [LinearOrder β]
    (key : α → β) (a : Fin (2 ^ k) → α) (target : β)
    (hsorted : ∀ i j : Fin (2 ^ k), i.val ≤ j.val → key (a i) ≤ key (a j))
    (hex : ∃ idx : Fin (2 ^ k), key (a idx) = target) :
    key (a (pow2BinSearch (fun x y => decide (x ≤ y)) key a target)) = target := by
  classical
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter (fun i => key (a i) ≤ target)
  have hne : S.Nonempty := by
    rcases hex with ⟨idx, hidx⟩
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hidx⟩⟩
  let idxStar := S.max' hne
  have hmemStar : idxStar ∈ S := Finset.max'_mem S hne
  have hleStar : key (a idxStar) ≤ target := (Finset.mem_filter.mp hmemStar).2
  have hmaxStar : ∀ j : Fin (2 ^ k), idxStar.val < j.val → target < key (a j) := by
    intro j hj
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)) hj
  have heq : pow2BinSearchAux (fun x y => decide (x ≤ y)) key a target k 0 = idxStar.val :=
    pow2BinSearchAux_eq_max key a target hsorted idxStar hleStar hmaxStar k 0
      (Nat.zero_le _) (by simp) (by simp)
  unfold pow2BinSearch
  simp only [heq, idxStar.isLt, ↓reduceDIte, Fin.eta]
  rcases hex with ⟨idx, hidx⟩
  have hidx_le : idx ≤ idxStar := Finset.le_max' S idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hidx⟩)
  exact le_antisymm hleStar (hidx ▸ hsorted idx idxStar hidx_le)

theorem sorted_not_nodup_exists_adj {n : Nat} {α β : Type} [LinearOrder β]
    (key : α → β) (a : Fin n → α)
    (hsorted : ∀ i j : Fin n, i.val ≤ j.val → key (a i) ≤ key (a j))
    (hdup : ¬ (List.ofFn (fun i => key (a i))).Nodup) :
    ∃ (i : Nat) (hi : i + 1 < n), key (a ⟨i, by omega⟩) = key (a ⟨i + 1, hi⟩) := by
  rw [List.nodup_iff_injective_get] at hdup
  unfold Function.Injective at hdup
  push Not at hdup
  rcases hdup with ⟨i, j, hkeq, hne⟩
  have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi_lt : i.val < n := by simpa using i.isLt
  have hj_lt : j.val < n := by simpa using j.isLt
  have hkeq' : key (a ⟨i.val, hi_lt⟩) = key (a ⟨j.val, hj_lt⟩) := by simpa using hkeq
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨i.val, by omega, le_antisymm
      (hsorted ⟨i.val, hi_lt⟩ ⟨i.val + 1, by omega⟩ (by simp))
      (hkeq' ▸ hsorted ⟨i.val + 1, by omega⟩ ⟨j.val, hj_lt⟩ (by dsimp only; omega))⟩
  · refine ⟨j.val, by omega, le_antisymm
      (hsorted ⟨j.val, hj_lt⟩ ⟨j.val + 1, by omega⟩ (by simp))
      (hkeq'.symm ▸ hsorted ⟨j.val + 1, by omega⟩ ⟨i.val, hi_lt⟩ (by dsimp only; omega))⟩

end HermiteSVP.W4.BitonicSort

#print axioms HermiteSVP.W4.BitonicSort.bitonicSort_perm
#print axioms HermiteSVP.W4.BitonicSort.bitonicSort_sorted
#print axioms HermiteSVP.W4.BitonicSort.pow2BinSearch_finds
#print axioms HermiteSVP.W4.BitonicSort.sorted_not_nodup_exists_adj
