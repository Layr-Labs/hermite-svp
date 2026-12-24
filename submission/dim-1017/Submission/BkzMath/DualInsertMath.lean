import Submission.BkzMath.DualSvpMath

/-!
# Sorting-GCD Dual Insertion (`dualInsert`), Zero-Blowup Conservation Law, and Unified Self-Dual Potential Termination

Pure-math formalization for Wave-3 Phase 3.3 Self-Dual BKZ (`Local-SD-BKZ-40/64`):
1. **Sorting-GCD `dualInsert` (`dualInsert B a b z`)**:
   Given a nonzero reversed-dual coordinate vector `z : Fin (b - a) → ℤ`, normalizes signs into
   `curY u = |z[L - 1 - u]|`, repeatedly reduces the largest `curY i` by the second-largest
   `curY j` (`q = curY i / curY j`, `curY i -= q * curY j`, `row (a + i) -= q * row (a + j)`),
   and swaps the unique remaining nonzero index `i` to slot `b - 1`.
2. **6-Line Zero-Blowup Conservation Law (`sortingGcd_pair_inv`)**:
   Proves `∀ r ≠ t, M r * curY t + M t * curY r ≤ y_max + y_second` is preserved at EVERY step,
   yielding `dualInsert_rowNorm_bound`: EVERY row of `dualInsert B a b z` has squared norm at most
   `(2 * Z)^2 * R` (ZERO factor of `L` — tighter than primal `euclideanInsert`!).
3. **1-Line Pure-`Nat` Termination (`sortingGcd_terminates`)**:
   Since `2 * (a % b) < a` for all `a ≥ b > 0`, `bitPot curY` drops by `≥ 1` at every step,
   terminating in `≤ 64 * L` steps whenever `∀ u, |z u| < 2^64`.
4. **Unimodularity & Outside-Determinant Invariance**:
   `dualInsert_memLattice_iff`, `dualInsert_independent`, `dualInsert_gramDet_eq_outside`
   (preserving `D[r]` for all `r ≤ a` and `r ≥ b`).
5. **Exact Orthogonality & Strict Dual Determinant Drop (`dualInsert_gramDet_drop_99`)**:
   Because `w = dualVec B a b z` is orthogonal to `b'_0, ..., b'_{b-2}` and `⟨b'_{b-1}, w⟩ = g ≥ 1`,
   `‖w‖² * ‖b'*_{b-1}‖² = g² ≥ 1`, hence `D'[b - 1] ≤ D[b] * ‖w‖²`, giving:
   `100 * dualClearedNorm z < 99 * dualClearedNorm e_0 → 100 * D'[b - 1] < 99 * D[b - 1]`!
6. **Unified Pure-`Nat` Potential Termination (`sdBkz_potential_drop_99`)**:
   BOTH Primal-SVP (`100 * D'[i+1] < 99 * D[i+1]`), Dual-SVP (`100 * D'[j] < 99 * D[j]`),
   and native `(99/100)`-LLL strictly decrease the single integer window potential
   `Π_{[lo, hi)}(B) = ∏_{r=lo+1}^{hi-1} D[r]` by `< 99/100` (`100 * Π' < 99 * Π`)!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.DualInsert

open scoped BigOperators Nat Matrix
open HermiteSVP.Bkz.DualSvp

/-! ## Section 1: Pure `Nat` Sorting-GCD Conservation Law & Termination -/

/-- Exact bit-length potential: `∑ u, (if y u = 0 then 0 else Nat.log2 (y u) + 1)`. -/
def bitPot {s : Nat} (y : Fin s → Nat) : Nat :=
  ∑ u : Fin s, if y u = 0 then 0 else Nat.log2 (y u) + 1

theorem two_mul_mod_lt {a b : Nat} (hb : 0 < b) (hab : b ≤ a) : 2 * (a % b) < a := by
  by_cases h2 : 2 * b ≤ a
  · have hmod := Nat.mod_lt a hb; omega
  · have hq : a / b = 1 := by
      have hge : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have hlt : a / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
      omega
    have hdiv := Nat.div_add_mod a b
    rw [hq, mul_one] at hdiv
    omega

theorem bitlen_mod_lt {a b : Nat} (hb : 0 < b) (hab : b ≤ a) :
    (if a % b = 0 then 0 else Nat.log2 (a % b) + 1) < Nat.log2 a + 1 := by
  by_cases h0 : a % b = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h2 := two_mul_mod_lt hb hab
    have hlog : Nat.log2 (a % b) < Nat.log2 a := by
      have hpow : 2 ^ Nat.log2 (a % b) ≤ a % b := Nat.log2_self_le h0
      have hpow2 : 2 ^ (Nat.log2 (a % b) + 1) ≤ a := by
        rw [Nat.pow_succ]; omega
      have hle : Nat.log2 (a % b) + 1 ≤ Nat.log2 a :=
        (Nat.le_log2 (by omega)).mpr hpow2
      omega
    omega

theorem bitPot_le_mul_bits {s B : Nat} (y : Fin s → Nat) (hy : ∀ u : Fin s, y u < 2 ^ B) :
    bitPot y ≤ s * B := by
  unfold bitPot
  calc
    (∑ u : Fin s, if y u = 0 then 0 else Nat.log2 (y u) + 1)
        ≤ ∑ _u : Fin s, B := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with h0
          · exact Nat.zero_le B
          · have hlt : Nat.log2 (y u) < B := by
              by_contra hge
              push Not at hge
              have h1 := Nat.log2_self_le h0
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hge
              have := hy u
              omega
            omega
    _ = s * B := by simp

/-- **6-Line Zero-Blowup Conservation Law**:
if `∀ r ≠ t, M r * y t + M t * y r ≤ B`, and `(i, j)` are the top two indices (`i ≠ j`,
`y i ≥ y j > 0`, `∀ k ∉ {i, j}, y k ≤ y j`), then replacing `(y i, M i)` with
`(y i % y j, M i + (y i / y j) * M j)` preserves `∀ r ≠ t, M' r * y' t + M' t * y' r ≤ B`! -/
theorem sortingGcd_pair_inv {s B : Nat} {y M : Fin s → Nat}
    (hinv : ∀ r t : Fin s, r ≠ t → M r * y t + M t * y r ≤ B)
    {i j : Fin s} (hij : i ≠ j) (hj_pos : 0 < y j) (hij_le : y j ≤ y i)
    (htop2 : ∀ k : Fin s, k ≠ i → k ≠ j → y k ≤ y j) :
    let q := y i / y j
    let y' := Function.update y i (y i % y j)
    let M' := Function.update M i (M i + q * M j)
    ∀ r t : Fin s, r ≠ t → M' r * y' t + M' t * y' r ≤ B := by
  intro q y' M' r t hrt
  have hdiv : q * y j + y i % y j = y i := by
    dsimp [q]; rw [Nat.mul_comm]; exact Nat.div_add_mod (y i) (y j)
  -- Helper for `{i, k}` (`k ≠ i`).
  have hpair_i : ∀ k : Fin s, k ≠ i → M' i * y' k + M' k * y' i ≤ B := by
    intro k hki
    simp only [y', M', Function.update_self, Function.update_of_ne hki]
    by_cases hkj : k = j
    · subst hkj
      have heq : (M i + q * M k) * y k + M k * (y i % y k) = M i * y k + M k * y i := by
        calc
          (M i + q * M k) * y k + M k * (y i % y k)
              = M i * y k + M k * (q * y k + y i % y k) := by ring
          _ = M i * y k + M k * y i := by rw [hdiv]
      rw [heq]; exact hinv i k hij
    · have hyk : y k ≤ y j := htop2 k hki hkj
      by_cases hMkj : M k ≤ M j
      · calc
          (M i + q * M j) * y k + M k * (y i % y j)
              ≤ (M i + q * M j) * y j + M j * (y i % y j) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hyk) (Nat.mul_le_mul_right _ hMkj)
          _ = M i * y j + M j * (q * y j + y i % y j) := by ring
          _ = M i * y j + M j * y i := by rw [hdiv]
          _ ≤ B := hinv i j hij
      · have hMj_le : M j ≤ M k := by omega
        have hq_le : q * M j * y k ≤ q * M k * y j := by
          have h1 : M j * y k ≤ M k * y j := Nat.mul_le_mul hMj_le hyk
          calc
            q * M j * y k = q * (M j * y k) := by ring
            _ ≤ q * (M k * y j) := Nat.mul_le_mul_left q h1
            _ = q * M k * y j := by ring
        have htot : (M i + q * M j) * y k + M k * (y i % y j) + q * M k * y j =
            M i * y k + M k * (q * y j + y i % y j) + q * M j * y k := by ring
        rw [hdiv] at htot
        have hbase := hinv i k (Ne.symm hki)
        omega
  by_cases hri : r = i
  · subst hri; exact hpair_i t (Ne.symm hrt)
  · by_cases hti : t = i
    · subst hti; rw [Nat.add_comm]; exact hpair_i r hri
    · simp only [y', M', Function.update_of_ne hri, Function.update_of_ne hti]
      exact hinv r t hrt

/-- Deterministic index selector for top-2 elements of `y : Fin s → Nat` (`2 ≤ s`). -/
def findTop2 {s : Nat} (hs : 2 ≤ s) (y : Fin s → Nat) : Fin s × Fin s :=
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let init : Fin s × Fin s := if y i1 ≤ y i0 then (i0, i1) else (i1, i0)
  (List.finRange s).foldl (fun (p : Fin s × Fin s) (k : Fin s) =>
    if k = p.1 ∨ k = p.2 then p
    else if y p.1 < y k then (k, p.1)
    else if y p.2 < y k then (p.1, k)
    else p) init

theorem findTop2_spec {s : Nat} (hs : 2 ≤ s) (y : Fin s → Nat) :
    let (i, j) := findTop2 hs y
    i ≠ j ∧ y j ≤ y i ∧ (∀ k : Fin s, k ≠ i → k ≠ j → y k ≤ y j) := by
  let step : Fin s × Fin s → Fin s → Fin s × Fin s := fun p k =>
    if k = p.1 ∨ k = p.2 then p
    else if y p.1 < y k then (k, p.1)
    else if y p.2 < y k then (p.1, k)
    else p
  let inv (seen : List (Fin s)) (p : Fin s × Fin s) : Prop :=
    p.1 ≠ p.2 ∧ y p.2 ≤ y p.1 ∧ ∀ k ∈ seen, k ≠ p.1 → k ≠ p.2 → y k ≤ y p.2
  have hfold : ∀ (xs seen : List (Fin s)) (p : Fin s × Fin s),
      inv seen p → inv (seen ++ xs) (xs.foldl step p) := by
    intro xs
    induction xs with
    | nil => intro seen p hp; simpa using hp
    | cons a rest ih =>
      intro seen p ⟨hne, hle, hseen⟩
      have hstep : inv (seen ++ [a]) (step p a) := by
        dsimp only [step]
        split_ifs with h1 h2 h3
        · refine ⟨hne, hle, fun k hk hk1 hk2 => ?_⟩
          rcases List.mem_append.mp hk with hs' | ha'
          · exact hseen k hs' hk1 hk2
          · simp only [List.mem_singleton] at ha'; subst ha'; rcases h1 with rfl | rfl <;> contradiction
        · refine ⟨fun h => h1 (Or.inl h), le_of_lt h2, fun k hk hk1 hk2 => ?_⟩
          rcases List.mem_append.mp hk with hs' | ha'
          · by_cases hkp2 : k = p.2
            · subst hkp2; exact hle
            · exact (hseen k hs' hk2 hkp2).trans hle
          · simp only [List.mem_singleton] at ha'; subst ha'; contradiction
        · refine ⟨fun h => h1 (Or.inl h.symm), by dsimp only []; omega, fun k hk hk1 hk2 => ?_⟩
          rcases List.mem_append.mp hk with hs' | ha'
          · by_cases hkp2 : k = p.2
            · subst hkp2; dsimp only []; omega
            · exact (hseen k hs' hk1 hkp2).trans (le_of_lt h3)
          · simp only [List.mem_singleton] at ha'; subst ha'; contradiction
        · refine ⟨hne, hle, fun k hk hk1 hk2 => ?_⟩
          rcases List.mem_append.mp hk with hs' | ha'
          · exact hseen k hs' hk1 hk2
          · simp only [List.mem_singleton] at ha'; subst ha'; omega
      have hres := ih (seen ++ [a]) (step p a) hstep
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using hres
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let init : Fin s × Fin s := if y i1 ≤ y i0 then (i0, i1) else (i1, i0)
  have hinit : inv [] init := by
    dsimp only [init, inv]
    split_ifs with h
    · exact ⟨by intro heq; have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega, h, by simp⟩
    · exact ⟨by intro heq; have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega, by dsimp only []; omega, by simp⟩
  have hfin := hfold (List.finRange s) [] init hinit
  simpa only [findTop2, inv, step, init, i0, i1, List.nil_append, List.mem_finRange, true_implies] using hfin

/-! ## Section 2: Unimodular Block Row Operations (`BlockUnimodular`) -/

/-- A `k × k` integer matrix `E` that acts unimodularly inside `[a, b)` and is the identity outside. -/
structure BlockUnimodular (k a b : Nat) (E : _root_.Matrix (Fin k) (Fin k) Int) : Prop where
  det_sq : E.det ^ 2 = 1
  outside_row : ∀ r : Fin k, (r.val < a ∨ b ≤ r.val) → ∀ c : Fin k, E r c = if r = c then 1 else 0
  inside_zero_out : ∀ r : Fin k, a ≤ r.val → r.val < b → ∀ c : Fin k, (c.val < a ∨ b ≤ c.val) → E r c = 0

theorem BlockUnimodular.mul {k a b : Nat} {E₁ E₂ : _root_.Matrix (Fin k) (Fin k) Int}
    (h1 : BlockUnimodular k a b E₁) (h2 : BlockUnimodular k a b E₂) :
    BlockUnimodular k a b (E₁ * E₂) where
  det_sq := by rw [Matrix.det_mul, mul_pow, h1.det_sq, h2.det_sq, mul_one]
  outside_row := fun r hr c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [h1.outside_row r hr r, if_pos rfl, one_mul, h2.outside_row r hr c]
    · intro s _ hs; rw [h1.outside_row r hr s, if_neg (Ne.symm hs), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  inside_zero_out := fun r hra hrb c hc => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : a ≤ s.val ∧ s.val < b
    · rw [h2.inside_zero_out s hs.1 hs.2 c hc, mul_zero]
    · rw [h1.inside_zero_out r hra hrb s (by omega), zero_mul]

/-- Leading `m × m` submatrix of a `BlockUnimodular k a b E` has `det^2 = 1` whenever `m ≤ a` or `b ≤ m`. -/
theorem BlockUnimodular.leading_det_sq {k a b : Nat} {E : _root_.Matrix (Fin k) (Fin k) Int}
    (hE : BlockUnimodular k a b E) (m : Nat) (hm : m ≤ k) (hout : m ≤ a ∨ b ≤ m) :
    (_root_.Matrix.of (fun r c : Fin m => E ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)).det ^ 2 = 1 := by
  let Em : _root_.Matrix (Fin m) (Fin m) Int :=
    _root_.Matrix.of (fun r c => E ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
  rcases hout with hma | hbm
  · have hone : Em = 1 := by
      ext r c
      simp only [Em, Matrix.of_apply, Matrix.one_apply]
      rw [hE.outside_row ⟨r.val, by omega⟩ (Or.inl (by dsimp only []; have := r.isLt; omega)) ⟨c.val, by omega⟩]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.val, by omega⟩ : Fin k) ≠ ⟨c.val, by omega⟩ :=
          fun h => hrc (Fin.ext (congrArg (Fin.val (n := k)) h))
        simp [hrc, hne]
    change Em.det ^ 2 = 1
    rw [hone, Matrix.det_one]; norm_num
  · -- For `b ≤ m`, `E` is block-diagonal `(Em, I_{k-m})`, so `E.det = Em.det`!
    let e : Fin k ≃ Fin m ⊕ Fin (k - m) :=
      { toFun := fun x => if h : x.val < m then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - m, by omega⟩
        invFun := fun s => match s with
          | Sum.inl x => ⟨x.val, by omega⟩
          | Sum.inr y => ⟨m + y.val, by omega⟩
        left_inv := fun x => by
          by_cases h : x.val < m
          · simp [h]
          · simp [h]; exact Fin.ext (by dsimp only []; omega)
        right_inv := fun s => by
          cases s with
          | inl x => simp [x.isLt]
          | inr y =>
            have hnot : ¬ m + y.val < m := by omega
            simp [hnot] }
    let Bmat : _root_.Matrix (Fin m ⊕ Fin (k - m)) (Fin m ⊕ Fin (k - m)) Int :=
      E.reindex e e
    have hB_eq : Bmat = Matrix.fromBlocks Em 0 0 1 := by
      ext x y
      cases x with
      | inl rx =>
        cases y with
        | inl cy =>
          simp [Bmat, Matrix.reindex_apply, Matrix.submatrix_apply, e, Em]
        | inr cy =>
          simp only [Bmat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply]
          change E ⟨rx.val, by omega⟩ ⟨m + cy.val, by omega⟩ = 0
          by_cases hrx : a ≤ rx.val ∧ rx.val < b
          · exact hE.inside_zero_out ⟨rx.val, by omega⟩ hrx.1 hrx.2 ⟨m + cy.val, by omega⟩ (Or.inr (by dsimp only []; omega))
          · rw [hE.outside_row ⟨rx.val, by omega⟩ (by dsimp only []; omega) ⟨m + cy.val, by omega⟩, ite_eq_right]
            intro h; have := congrArg Fin.val h; dsimp at this; have := rx.isLt; omega
      | inr rx =>
        cases y with
        | inl cy =>
          simp only [Bmat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply]
          change E ⟨m + rx.val, by omega⟩ ⟨cy.val, by omega⟩ = 0
          rw [hE.outside_row ⟨m + rx.val, by omega⟩ (Or.inr (by dsimp only []; omega)) ⟨cy.val, by omega⟩, ite_eq_right]
          intro h; have := congrArg Fin.val h; dsimp at this; have := cy.isLt; omega
        | inr cy =>
          simp only [Bmat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            Matrix.one_apply]
          change E ⟨m + rx.val, by omega⟩ ⟨m + cy.val, by omega⟩ = if rx = cy then 1 else 0
          rw [hE.outside_row ⟨m + rx.val, by omega⟩ (Or.inr (by dsimp only []; omega)) ⟨m + cy.val, by omega⟩]
          by_cases hrc : rx = cy
          · subst hrc; simp
          · have hne : (⟨m + rx.val, by omega⟩ : Fin k) ≠ ⟨m + cy.val, by omega⟩ :=
              fun h => hrc (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            simp [hrc, hne]
    have hdet_eq : E.det = Em.det := by
      have h1 : Bmat.det = E.det := Matrix.det_reindex_self e E
      rw [← h1, hB_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rw [← hdet_eq]; exact hE.det_sq

/-- General `gramDet` invariance for ANY `B' = E * B` with `BlockUnimodular k a b E` (`m ≤ a ∨ b ≤ m`)! -/
theorem blockUnimodular_gramDet_eq_outside {k a b : Nat}
    (B B' : Hex.Matrix Int k k) (E : _root_.Matrix (Fin k) (Fin k) Int)
    (hE : BlockUnimodular k a b E)
    (hmul : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B')
    (m : Nat) (hm : m ≤ k) (hout : m ≤ a ∨ b ≤ m) :
    Hex.GramSchmidt.Int.gramDet B' m hm = Hex.GramSchmidt.Int.gramDet B m hm := by
  let Em : _root_.Matrix (Fin m) (Fin m) Int :=
    _root_.Matrix.of (fun r c => E ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
  let Bm : _root_.Matrix (Fin m) (Fin k) Int := fun r col => (B.row ⟨r.val, by omega⟩)[col]
  let B'm : _root_.Matrix (Fin m) (Fin k) Int := fun r col => (B'.row ⟨r.val, by omega⟩)[col]
  have hmul_m : Em * Bm = B'm := by
    ext r col
    rw [Matrix.mul_apply]
    have hfull := congrFun (congrFun hmul ⟨r.val, by omega⟩) col
    rw [Matrix.mul_apply] at hfull
    have hfilt :
        (∑ c : Fin k, E ⟨r.val, by omega⟩ c * HexMatrixTheory.matrixEquiv B c col) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m),
            E ⟨r.val, by omega⟩ c * HexMatrixTheory.matrixEquiv B c col := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
      rcases hout with hma | hbm
      · rw [hE.outside_row ⟨r.val, by omega⟩ (Or.inl (by dsimp only []; have := r.isLt; omega)) c, ite_eq_right]
        · exact zero_mul _
        · intro heq; have := congrArg Fin.val heq; dsimp at this; have := r.isLt; omega
      · by_cases hrin : a ≤ r.val ∧ r.val < b
        · rw [hE.inside_zero_out ⟨r.val, by omega⟩ hrin.1 hrin.2 c (Or.inr (by omega)), zero_mul]
        · rw [hE.outside_row ⟨r.val, by omega⟩ (by dsimp only []; omega) c, ite_eq_right]
          · exact zero_mul _
          · intro heq; have := congrArg Fin.val heq; dsimp at this; have := r.isLt; omega
    rw [hfilt] at hfull
    have hbij :
        (∑ c : Fin m, Em r c * Bm c col) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m),
            E ⟨r.val, by omega⟩ c * HexMatrixTheory.matrixEquiv B c col := by
      refine Finset.sum_bij (fun c _ => ⟨c.val, by omega⟩)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩)
        (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
        (fun c hc => ⟨⟨c.val, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun c _ => by simp only [Em, Bm, Matrix.of_apply, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row])
    rw [hbij, hfull]
    simp only [B'm, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row]
  have hG_eq : B'm * B'mᵀ = Em * (Bm * Bmᵀ) * Emᵀ := by
    rw [← hmul_m, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bm Bmᵀ]
  have hG_B : Bm * Bmᵀ = _root_.Matrix.of (fun r c : Fin m =>
      (B.row ⟨r.val, by omega⟩).dotProduct (B.row ⟨c.val, by omega⟩)) := by
    ext r c; rw [Matrix.mul_apply, Matrix.of_apply, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
    have hfold : Fin.foldl k (fun acc col => acc + (B.row ⟨r.val, by omega⟩)[col] * (B.row ⟨c.val, by omega⟩)[col]) 0 =
        ∑ col : Fin k, (B.row ⟨r.val, by omega⟩)[col] * (B.row ⟨c.val, by omega⟩)[col] := by
      have h := List.sum_ofFn (f := fun col : Fin k => (B.row ⟨r.val, by omega⟩)[col] * (B.row ⟨c.val, by omega⟩)[col])
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    rw [hfold]; rfl
  have hG_B' : B'm * B'mᵀ = _root_.Matrix.of (fun r c : Fin m =>
      (B'.row ⟨r.val, by omega⟩).dotProduct (B'.row ⟨c.val, by omega⟩)) := by
    ext r c; rw [Matrix.mul_apply, Matrix.of_apply, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
    have hfold : Fin.foldl k (fun acc col => acc + (B'.row ⟨r.val, by omega⟩)[col] * (B'.row ⟨c.val, by omega⟩)[col]) 0 =
        ∑ col : Fin k, (B'.row ⟨r.val, by omega⟩)[col] * (B'.row ⟨c.val, by omega⟩)[col] := by
      have h := List.sum_ofFn (f := fun col : Fin k => (B'.row ⟨r.val, by omega⟩)[col] * (B'.row ⟨c.val, by omega⟩)[col])
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    rw [hfold]; rfl
  have hInt : (Hex.GramSchmidt.Int.gramDet B' m hm : Int) = (Hex.GramSchmidt.Int.gramDet B m hm : Int) := by
    rw [← leadingGram_det_eq_gramDet B' m hm, ← leadingGram_det_eq_gramDet B m hm, ← hG_B', ← hG_B,
      hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq := hE.leading_det_sq m hm hout
    have hEm : Em.det * (Bm * Bmᵀ).det * Em.det = Em.det ^ 2 * (Bm * Bmᵀ).det := by ring
    rw [hEm, hsq, one_mul]
  exact_mod_cast hInt

/-- Any `B' = E * B` with `E.det^2 = 1` preserves `memLattice` and `independent`! -/
theorem unimodular_memLattice_iff {k : Nat} (B B' : Hex.Matrix Int k k)
    (E : _root_.Matrix (Fin k) (Fin k) Int) (hdet : E.det ^ 2 = 1)
    (hmul : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B')
    (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice B' v ↔ Hex.Matrix.memLattice B v := by
  have hvec : ∀ (M : _root_.Matrix (Fin k) (Fin k) Int) (A : Hex.Matrix Int k k) (u : _root_.Vector Int k),
      ∃ u' : _root_.Vector Int k,
        ∀ col : Fin k, (Hex.Matrix.vecMul u' A)[col] =
          ∑ r : Fin k, u[r] * (M * HexMatrixTheory.matrixEquiv A) r col := by
    intro M A u
    let u' : _root_.Vector Int k := _root_.Vector.ofFn fun c : Fin k => ∑ r : Fin k, u[r] * M r c
    refine ⟨u', fun col => ?_⟩
    change (A.transpose * u')[col] = _
    rw [Hex.Matrix.getElem_mulVec, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
    have hfold : Fin.foldl k (fun acc c => acc + (A.transpose.row col)[c] * u'[c]) 0 =
        ∑ c : Fin k, (A.transpose.row col)[c] * u'[c] := by
      have h := List.sum_ofFn (f := fun c : Fin k => (A.transpose.row col)[c] * u'[c])
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    rw [hfold]
    calc
      ∑ c : Fin k, (A.transpose.row col)[c] * u'[c]
          = ∑ c : Fin k, (∑ r : Fin k, u[r] * M r c) * HexMatrixTheory.matrixEquiv A c col := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hu'c : u'[c] = ∑ r : Fin k, u[r] * M r c := by
              change (_root_.Vector.ofFn (fun c' : Fin k => ∑ r : Fin k, u[r] * M r c'))[c.val] = _
              rw [_root_.Vector.getElem_ofFn]
            rw [hu'c, Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, HexMatrixTheory.matrixEquiv_apply, mul_comm]
      _ = ∑ r : Fin k, u[r] * (∑ c : Fin k, M r c * HexMatrixTheory.matrixEquiv A c col) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin k, u[r] * (M * HexMatrixTheory.matrixEquiv A) r col := by
            refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_apply]
  have hmul_eq : ∀ (A : Hex.Matrix Int k k) (u : _root_.Vector Int k) (col : Fin k),
      (Hex.Matrix.vecMul u A)[col] = ∑ r : Fin k, u[r] * HexMatrixTheory.matrixEquiv A r col := by
    intro A u col
    change (A.transpose * u)[col] = _
    rw [Hex.Matrix.getElem_mulVec, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
    have hfold : Fin.foldl k (fun acc r => acc + (A.transpose.row col)[r] * u[r]) 0 =
        ∑ r : Fin k, (A.transpose.row col)[r] * u[r] := by
      have h := List.sum_ofFn (f := fun r : Fin k => (A.transpose.row col)[r] * u[r])
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    rw [hfold]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, HexMatrixTheory.matrixEquiv_apply, mul_comm]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨u', hu'⟩ := hvec E B u
    refine ⟨u', _root_.Vector.ext fun c hc => ?_⟩
    change (Hex.Matrix.vecMul u' B)[(⟨c, hc⟩ : Fin k)] = v[(⟨c, hc⟩ : Fin k)]
    rw [hu' ⟨c, hc⟩, hmul, ← hmul_eq B' u ⟨c, hc⟩, hu]
  · rintro ⟨u, hu⟩
    -- `Einv := E.det • E.adjugate` satisfies `Einv * E = E.det^2 • 1 = 1`!
    let Einv : _root_.Matrix (Fin k) (Fin k) Int := E.det • E.adjugate
    have hEinv : Einv * HexMatrixTheory.matrixEquiv B' = HexMatrixTheory.matrixEquiv B := by
      rw [← hmul, ← Matrix.mul_assoc]
      have h1 : Einv * E = 1 := by
        simp only [Einv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← sq, hdet, one_smul]
      rw [h1, Matrix.one_mul]
    obtain ⟨u', hu'⟩ := hvec Einv B' u
    refine ⟨u', _root_.Vector.ext fun c hc => ?_⟩
    change (Hex.Matrix.vecMul u' B')[(⟨c, hc⟩ : Fin k)] = v[(⟨c, hc⟩ : Fin k)]
    rw [hu' ⟨c, hc⟩, hEinv, ← hmul_eq B u ⟨c, hc⟩, hu]

/-- Any `B' = E * B` with `E.det^2 = 1` preserves `B.independent`! -/
theorem unimodular_independent {k : Nat} (B B' : Hex.Matrix Int k k)
    (E : _root_.Matrix (Fin k) (Fin k) Int) (hdet : E.det ^ 2 = 1)
    (hmul : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B')
    (hind : B.independent) : B'.independent := by
  -- `B'` has nonzero determinant (`(B').det = ± B.det ≠ 0`), so every leading Gram determinant is `> 0`!
  have hB'_det_ne : (HexMatrixTheory.matrixEquiv B').det ≠ 0 := by
    have hB_det_ne : (HexMatrixTheory.matrixEquiv B).det ≠ 0 := by
      intro h0
      by_cases hk0 : k = 0
      · subst hk0; simp at h0
      · have hsq := bkzGramDet_square B
        rw [h0] at hsq
        have hpos := gramDet_pos_all B hind k le_rfl
        omega
    rw [← hmul, Matrix.det_mul]
    have hE_ne : E.det ≠ 0 := by intro h0; rw [h0] at hdet; norm_num at hdet
    exact mul_ne_zero hE_ne hB_det_ne
  intro i
  have hgd_ne : Hex.GramSchmidt.Int.gramDet B' (i.val + 1) i.isLt ≠ 0 := by
    intro h0
    -- If `gramDet B' (i+1) = 0`, then `gramDet B' k = 0` because `gramDet` is a product of GSO normSqs!
    have h0Q : Hex.GramSchmidt.Int.gramSchmidtNormProduct B' (i.val + 1) i.isLt = 0 := by
      rw [← Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B' (i.val + 1) i.isLt, h0, Nat.cast_zero]
    have hkQ : ∀ (m : Nat) (hm : m ≤ k), i.val + 1 ≤ m →
        Hex.GramSchmidt.Int.gramSchmidtNormProduct B' m hm = 0 := by
      intro m
      induction m with
      | zero => intro _ hle; omega
      | succ m ih =>
        intro hm hle
        by_cases heq : m = i.val
        · subst heq; exact h0Q
        · rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B' m hm, ih (by omega) (by omega), zero_mul]
    have hdk0Q : (Hex.GramSchmidt.Int.gramDet B' k le_rfl : ℚ) = 0 := by
      rw [Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B' k le_rfl]
      exact hkQ k le_rfl i.isLt
    have hdk0 : Hex.GramSchmidt.Int.gramDet B' k le_rfl = 0 := by exact_mod_cast hdk0Q
    have hsq := bkzGramDet_square B'
    rw [hdk0, Nat.cast_zero] at hsq
    have hdet0 : (HexMatrixTheory.matrixEquiv B').det = 0 := by nlinarith
    exact hB'_det_ne hdet0
  exact Nat.pos_of_ne_zero hgd_ne

/-! ## Section 3: Sorting-GCD `dualInsert` Definition, Termination & Zero-Blowup Bound -/

/-- One step of Sorting-GCD on `(B, curY)` inside `[a, b)` (`s = b - a ≥ 2`):
finds top-2 `(i, j)` of `curY`; if `curY j > 0`, replaces `curY i := curY i % curY j` and
subtracts `q * row (a + j)` from `row (a + i)` (`q = curY i / curY j`). -/
def dualInsertStep {k s : Nat} (a : Nat) (hs : 2 ≤ s) (hstop : a + s ≤ k)
    (B : Hex.Matrix Int k k) (curY : Fin s → Nat) : Hex.Matrix Int k k × (Fin s → Nat) :=
  let (i, j) := findTop2 hs curY
  if curY j = 0 then (B, curY)
  else
    let q := curY i / curY j
    -- `Hex.Matrix.rowAdd B src dst c` replaces `row dst := row dst + c * row src`!
    (Hex.Matrix.rowAdd B ⟨a + j.val, by omega⟩ ⟨a + i.val, by omega⟩ (-(q : Int)),
     Function.update curY i (curY i % curY j))

def dualInsertLoop {k s : Nat} (a : Nat) (hs : 2 ≤ s) (hstop : a + s ≤ k) :
    Nat → Hex.Matrix Int k k → (Fin s → Nat) → Hex.Matrix Int k k × (Fin s → Nat)
  | 0, B, curY => (B, curY)
  | fuel + 1, B, curY =>
      let (_i, j) := findTop2 hs curY
      if curY j = 0 then (B, curY)
      else
        let (B', curY') := dualInsertStep a hs hstop B curY
        dualInsertLoop a hs hstop fuel B' curY'

/-- Forward-indexed dual coordinate vector `y u = z[s - 1 - u]` (`0 ≤ u < s`). -/
def revCoord {s : Nat} (z : Fin s → Int) : Fin s → Int :=
  fun u => z ⟨s - 1 - u.val, by omega⟩

/-- Full Sorting-GCD `dualInsert` on `[a, b)` for nonzero reversed-dual vector `z : Fin (b - a) → ℤ`:
1. Negate rows `a + u` with `revCoord z u < 0`, setting `curY u := (revCoord z u).natAbs`.
2. Run `dualInsertLoop` with `fuel := bitPot curY` until at most one nonzero remains.
3. Swap the unique nonzero index `i` to slot `s - 1` (`b - 1`). -/
def dualInsert {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat)
    (z : Fin (b - a) → Int) : Hex.Matrix Int k k :=
  if h : 2 ≤ b - a ∧ b ≤ k then
    let s := b - a
    have hs : 2 ≤ s := h.1
    have hstop : a + s ≤ k := by dsimp [s]; omega
    let y : Fin s → Int := revCoord z
    let B0 : Hex.Matrix Int k k := negateNegRowsAux a hstop y s le_rfl B
    let curY0 : Fin s → Nat := zAbs y
    let (B1, curY1) := dualInsertLoop a hs hstop (bitPot curY0) B0 curY0
    let i := (findTop2 hs curY1).1
    if i.val = s - 1 then B1
    else Hex.Matrix.rowSwap B1 ⟨a + i.val, by omega⟩ ⟨a + (s - 1), by omega⟩
  else B

/-- Elementary row-op `BlockUnimodular` matrices for negate, rowAdd, and rowSwap inside `[a, b)`. -/
private def elemNegMat (k : Nat) (p : Fin k) : _root_.Matrix (Fin k) (Fin k) Int :=
  fun r c => if r = c then (if r = p then -1 else 1) else 0

private def elemAddMat (k : Nat) (p q : Fin k) (coeff : Int) : _root_.Matrix (Fin k) (Fin k) Int :=
  fun r c => (if r = c then 1 else 0) + (if r = p ∧ c = q then coeff else 0)

private def elemSwapMat (k : Nat) (p q : Fin k) : _root_.Matrix (Fin k) (Fin k) Int :=
  fun r c => if c = Equiv.swap p q r then 1 else 0

private theorem elemNegMat_spec {k a b : Nat} (B : Hex.Matrix Int k k) (p : Fin k)
    (hpa : a ≤ p.val) (hpb : p.val < b) :
    BlockUnimodular k a b (elemNegMat k p) ∧
      elemNegMat k p * HexMatrixTheory.matrixEquiv B =
        HexMatrixTheory.matrixEquiv (Hex.Matrix.rowScale B p (-1)) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · have hdiag : elemNegMat k p = Matrix.diagonal (fun r : Fin k => if r = p then (-1 : Int) else 1) := by
        ext r c; simp [elemNegMat, Matrix.diagonal_apply]
      rw [hdiag, Matrix.det_diagonal]
      have hprod : (∏ r : Fin k, if r = p then (-1 : Int) else 1) = -1 := by
        rw [Finset.prod_eq_single p]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hprod]; norm_num
    · intro r hr c
      have hrp : r ≠ p := fun h => by subst h; omega
      simp [elemNegMat, hrp]
    · intro r hra hrb c hc
      have hrc : r ≠ c := fun h => by subst h; omega
      simp [elemNegMat, hrc]
  · ext r col
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [elemNegMat, ↓reduceIte, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_rowScale]
      by_cases hrp : r = p
      · subst hrp; simp
      · simp [hrp]
    · intro c _ hcr; simp [elemNegMat, Ne.symm hcr]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem elemAddMat_spec {k a b : Nat} (B : Hex.Matrix Int k k) (p q : Fin k) (hpq : p ≠ q)
    (hpa : a ≤ p.val) (hpb : p.val < b) (hqa : a ≤ q.val) (hqb : q.val < b) (coeff : Int) :
    BlockUnimodular k a b (elemAddMat k p q coeff) ∧
      elemAddMat k p q coeff * HexMatrixTheory.matrixEquiv B =
        HexMatrixTheory.matrixEquiv (Hex.Matrix.rowAdd B q p coeff) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · -- `elemAddMat k p q coeff = Matrix.transvection p q coeff` has `det = 1`!
      have hdet : (elemAddMat k p q coeff).det = 1 := by
        have htr : elemAddMat k p q coeff = Matrix.transvection p q coeff := by
          ext r c
          simp only [elemAddMat, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single]
          by_cases h1 : r = p ∧ c = q
          · simp [h1.1, h1.2]
          · have h2 : ¬(p = r ∧ q = c) := fun ⟨h1', h2'⟩ => h1 ⟨h1'.symm, h2'.symm⟩
            simp [h1, h2]
        rw [htr, Matrix.det_transvection_of_ne p q hpq coeff]
      rw [hdet]; norm_num
    · intro r hr c
      have hrp : r ≠ p := fun h => by subst h; omega
      simp [elemAddMat, hrp]
    · intro r hra hrb c hc
      have hrc : r ≠ c := fun h => by subst h; omega
      have hcq : c ≠ q := fun h => by subst h; omega
      simp [elemAddMat, hrc, hcq]
  · ext r col
    rw [Matrix.mul_apply]
    simp only [elemAddMat, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ c : Fin k, (if r = c then (1 : Int) else 0) * HexMatrixTheory.matrixEquiv B c col) =
        HexMatrixTheory.matrixEquiv B r col := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : (∑ c : Fin k, (if r = p ∧ c = q then coeff else 0) * HexMatrixTheory.matrixEquiv B c col) =
        if r = p then coeff * HexMatrixTheory.matrixEquiv B q col else 0 := by
      rw [Finset.sum_eq_single q]
      · by_cases hrp : r = p <;> simp [hrp]
      · intro c _ hc; simp [hc]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1, h2]
    simp only [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_rowAdd]
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [hrp]

private theorem elemSwapMat_spec {k a b : Nat} (B : Hex.Matrix Int k k) (p q : Fin k)
    (hpa : a ≤ p.val) (hpb : p.val < b) (hqa : a ≤ q.val) (hqb : q.val < b) :
    BlockUnimodular k a b (elemSwapMat k p q) ∧
      elemSwapMat k p q * HexMatrixTheory.matrixEquiv B =
        HexMatrixTheory.matrixEquiv (Hex.Matrix.rowSwap B p q) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · have hperm : elemSwapMat k p q = (Equiv.swap p q).permMatrix Int := by
        ext r c; simp [elemSwapMat, Equiv.Perm.permMatrix, eq_comm]
      rw [hperm, Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap p q)) with h | h <;> simp [h]
    · intro r hr c
      have hrp : r ≠ p := fun h => by subst h; omega
      have hrq : r ≠ q := fun h => by subst h; omega
      simp [elemSwapMat, Equiv.swap_apply_of_ne_of_ne hrp hrq, eq_comm]
    · intro r hra hrb c hc
      have hcp : c ≠ p := fun h => by subst h; omega
      have hcq : c ≠ q := fun h => by subst h; omega
      have hne : c ≠ Equiv.swap p q r := by
        by_cases hrp : r = p
        · subst hrp; simp [hcq]
        · by_cases hrq : r = q
          · subst hrq; simp [hcp]
          · rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]; intro h; subst h; omega
      simp [elemSwapMat, hne]
  · ext r col
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap p q r)]
    · simp only [elemSwapMat, ↓reduceIte, one_mul, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_rowSwap]
      by_cases hrq : r = q
      · subst hrq; simp [Equiv.swap_apply_right]
      · by_cases hrp : r = p
        · subst hrp; simp [Equiv.swap_apply_left, hrq]
        · simp [Equiv.swap_apply_of_ne_of_ne hrp hrq, hrp, hrq]
    · intro c _ hc; simp [elemSwapMat, hc]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## Section 4: Master Invariant for `dualInsert` (Termination, Conservation Law, Unimodularity, Dual Dot) -/

/-- Exact loop invariant tracked through `dualInsertLoop`:
- `E` is `BlockUnimodular k a b` with `E * B = Bcur`
- Every row `a + u` (`u : Fin s`) is an integer combination `∑ t, T u t * signedRow t` with
  `∑ t, (T u t).natAbs ≤ M u`
- Conservation law: `∀ r ≠ t, M r * curY t + M t * curY r ≤ Bcap`
- Dual-vector inner product invariant: `⟨Bcur.row (a + u), w⟩ = curY u` (with `Bcur.row m = B.row m` outside `[a, b)`!)
- Nonzero preservation: `∃ u, 0 < curY u`. -/
structure DualLoopInv {k s : Nat} (a b : Nat) (hstop : a + s ≤ k) (hb : b = a + s)
    (B : Hex.Matrix Int k k) (B0 : Hex.Matrix Int k k)
    (w : _root_.Vector ℚ k) (Bcap : Nat)
    (Bcur : Hex.Matrix Int k k) (curY : Fin s → Nat) : Type where
  E : _root_.Matrix (Fin k) (Fin k) Int
  hE : BlockUnimodular k a b E
  hEB : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv Bcur
  T : Fin s → Fin s → Int
  M : Fin s → Nat
  hrep : ∀ u : Fin s, ∀ col : Fin k,
    (Bcur.row ⟨a + u.val, by omega⟩)[col] =
      ∑ t : Fin s, T u t * (B0.row ⟨a + t.val, by omega⟩)[col]
  hl1 : ∀ u : Fin s, (∑ t : Fin s, (T u t).natAbs) ≤ M u
  hpair : ∀ r t : Fin s, r ≠ t → M r * curY t + M t * curY r ≤ Bcap
  hM_le : ∀ u : Fin s, M u ≤ max 1 Bcap
  hdot : ∀ u : Fin s,
    (_root_.Vector.map (fun x : Int => (x : ℚ)) (Bcur.row ⟨a + u.val, by omega⟩)).dotProduct w =
      (curY u : ℚ)
  hnz : ∃ u : Fin s, 0 < curY u

private theorem dualInsertLoop_spec {k s : Nat} (a b : Nat) (hs : 2 ≤ s) (hstop : a + s ≤ k) (hb : b = a + s)
    (B B0 : Hex.Matrix Int k k) (w : _root_.Vector ℚ k) (Bcap : Nat) :
    ∀ (fuel : Nat) (Bcur : Hex.Matrix Int k k) (curY : Fin s → Nat),
      Nonempty (DualLoopInv a b hstop hb B B0 w Bcap Bcur curY) →
      bitPot curY ≤ fuel →
      let res := dualInsertLoop a hs hstop fuel Bcur curY
      Nonempty (DualLoopInv a b hstop hb B B0 w Bcap res.1 res.2) ∧
        res.2 (findTop2 hs res.2).2 = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro Bcur curY ⟨hinv⟩ hpot
    -- `bitPot curY = 0` contradicts `∃ u, 0 < curY u`!
    obtain ⟨u0, hu0⟩ := hinv.hnz
    have hge : 1 ≤ bitPot curY := by
      unfold bitPot
      have h1 : 1 ≤ (if curY u0 = 0 then 0 else Nat.log2 (curY u0) + 1) := by
        rw [ite_eq_right (Nat.ne_of_gt hu0)]; omega
      exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => if curY u = 0 then 0 else Nat.log2 (curY u) + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
    omega
  | succ fuel ih =>
    intro Bcur curY ⟨hinv⟩ hpot
    simp only [dualInsertLoop]
    set p := findTop2 hs curY
    have ⟨hij, hle, htop2⟩ := findTop2_spec hs curY
    change p.1 ≠ p.2 at hij
    change curY p.2 ≤ curY p.1 at hle
    change ∀ k : Fin s, k ≠ p.1 → k ≠ p.2 → curY k ≤ curY p.2 at htop2
    by_cases hj0 : curY p.2 = 0
    · simp only [hj0, ↓reduceIte]
      exact ⟨⟨hinv⟩, hj0⟩
    · simp only [hj0, ↓reduceIte]
      have hj_pos : 0 < curY p.2 := Nat.pos_of_ne_zero hj0
      let q : Nat := curY p.1 / curY p.2
      let curY' : Fin s → Nat := Function.update curY p.1 (curY p.1 % curY p.2)
      let Bcur' : Hex.Matrix Int k k :=
        Hex.Matrix.rowAdd Bcur ⟨a + p.2.val, by omega⟩ ⟨a + p.1.val, by omega⟩ (-(q : Int))
      have hstep_eq : dualInsertStep a hs hstop Bcur curY = (Bcur', curY') := by
        unfold dualInsertStep; simp [p, hj0, q, Bcur', curY']
      rw [hstep_eq]
      -- 1. Bit potential drops strictly by at least 1!
      have hpot' : bitPot curY' ≤ fuel := by
        have hlt : bitPot curY' < bitPot curY := by
          unfold bitPot
          have hsub : ∀ u : Fin s, u ≠ p.1 →
              (if curY' u = 0 then 0 else Nat.log2 (curY' u) + 1) =
                (if curY u = 0 then 0 else Nat.log2 (curY u) + 1) := by
            intro u hu; simp [curY', Function.update_of_ne hu]
          have hpi_lt :
              (if curY' p.1 = 0 then 0 else Nat.log2 (curY' p.1) + 1) <
                (if curY p.1 = 0 then 0 else Nat.log2 (curY p.1) + 1) := by
            simp only [curY', Function.update_self, show curY p.1 ≠ 0 by omega, ↓reduceIte]
            exact bitlen_mod_lt hj_pos hle
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
          have hrest :
              (∑ u ∈ Finset.univ.erase p.1, if curY' u = 0 then 0 else Nat.log2 (curY' u) + 1) =
                ∑ u ∈ Finset.univ.erase p.1, if curY u = 0 then 0 else Nat.log2 (curY u) + 1 :=
            Finset.sum_congr rfl fun u hu => hsub u (Finset.mem_erase.mp hu).1
          omega
        omega
      -- 2. Invariant preserved!
      have hinv' : Nonempty (DualLoopInv a b hstop hb B B0 w Bcap Bcur' curY') := by
        have hpi_ne_pj : (⟨a + p.1.val, by omega⟩ : Fin k) ≠ ⟨a + p.2.val, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have ⟨hEadd, hEadd_mul⟩ := elemAddMat_spec (a := a) (b := b) Bcur
          ⟨a + p.1.val, by omega⟩ ⟨a + p.2.val, by omega⟩ hpi_ne_pj
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (-(q : Int))
        let M' : Fin s → Nat := Function.update hinv.M p.1 (hinv.M p.1 + q * hinv.M p.2)
        let T' : Fin s → Fin s → Int :=
          Function.update hinv.T p.1 (fun t => hinv.T p.1 t - (q : Int) * hinv.T p.2 t)
        have hpair' := sortingGcd_pair_inv hinv.hpair hij hj_pos hle htop2
        refine ⟨⟨elemAddMat k ⟨a + p.1.val, by omega⟩ ⟨a + p.2.val, by omega⟩ (-(q : Int)) * hinv.E,
          hEadd.mul hinv.hE, by rw [Matrix.mul_assoc, hinv.hEB, hEadd_mul],
          T', M', ?_, ?_, hpair', ?_, ?_, ⟨p.2, by simp [curY', Function.update_of_ne hij.symm, hj_pos]⟩⟩⟩
        · intro u col
          by_cases hu : u = p.1
          · subst hu
            have hrow : (Bcur'.row ⟨a + p.1.val, by omega⟩)[col] =
                (Bcur.row ⟨a + p.1.val, by omega⟩)[col] + (-(q : Int)) * (Bcur.row ⟨a + p.2.val, by omega⟩)[col] := by
              rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
              dsimp only [Bcur']
              rw [Hex.Matrix.getElem_rowAdd, ite_eq_left rfl]
            rw [hrow, hinv.hrep p.1 col, hinv.hrep p.2 col]
            simp only [T', Function.update_self, sub_mul, Finset.sum_sub_distrib,
              neg_mul, Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib, ← sub_eq_add_neg]
          · have hne_row : (⟨a + u.val, by omega⟩ : Fin k) ≠ ⟨a + p.1.val, by omega⟩ :=
              fun h => hu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            have hrow : (Bcur'.row ⟨a + u.val, by omega⟩)[col] = (Bcur.row ⟨a + u.val, by omega⟩)[col] := by
              rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
              dsimp only [Bcur']
              rw [Hex.Matrix.getElem_rowAdd, ite_eq_right hne_row]
            rw [hrow, hinv.hrep u col]
            simp [T', Function.update_of_ne hu]
        · intro u
          by_cases hu : u = p.1
          · subst hu
            simp only [T', M', Function.update_self]
            calc
              (∑ t : Fin s, (hinv.T p.1 t - (q : Int) * hinv.T p.2 t).natAbs)
                  ≤ ∑ t : Fin s, ((hinv.T p.1 t).natAbs + q * (hinv.T p.2 t).natAbs) := by
                    refine Finset.sum_le_sum fun t _ => ?_
                    have h1 := Int.natAbs_sub_le (hinv.T p.1 t) ((q : Int) * hinv.T p.2 t)
                    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
                    exact h1
              _ = (∑ t : Fin s, (hinv.T p.1 t).natAbs) + q * (∑ t : Fin s, (hinv.T p.2 t).natAbs) := by
                    rw [Finset.sum_add_distrib, Finset.mul_sum]
              _ ≤ hinv.M p.1 + q * hinv.M p.2 :=
                    Nat.add_le_add (hinv.hl1 p.1) (Nat.mul_le_mul_left q (hinv.hl1 p.2))
          · simp only [T', M', Function.update_of_ne hu]
            exact hinv.hl1 u
        · intro u
          by_cases hu : u = p.1
          · subst hu
            have h1 : M' p.1 * curY' p.2 + M' p.2 * curY' p.1 ≤ Bcap := hpair' p.1 p.2 hij
            have hcur_j : curY' p.2 = curY p.2 := by simp [curY', Function.update_of_ne hij.symm]
            rw [hcur_j] at h1
            have hleB : M' p.1 ≤ Bcap := by
              calc
                M' p.1 = M' p.1 * 1 := (Nat.mul_one _).symm
                _ ≤ M' p.1 * curY p.2 := Nat.mul_le_mul_left _ hj_pos
                _ ≤ M' p.1 * curY p.2 + M' p.2 * curY' p.1 := Nat.le_add_right _ _
                _ ≤ Bcap := h1
            exact hleB.trans (le_max_right 1 Bcap)
          · simp only [M', Function.update_of_ne hu]
            exact hinv.hM_le u
        · intro u
          by_cases hu : u = p.1
          · subst hu
            simp only [curY', Function.update_self]
            have hdot_sub :
                (_root_.Vector.map (fun x : Int => (x : ℚ)) (Bcur'.row ⟨a + p.1.val, by omega⟩)).dotProduct w =
                  (_root_.Vector.map (fun x : Int => (x : ℚ)) (Bcur.row ⟨a + p.1.val, by omega⟩)).dotProduct w -
                    (q : ℚ) * (_root_.Vector.map (fun x : Int => (x : ℚ)) (Bcur.row ⟨a + p.2.val, by omega⟩)).dotProduct w := by
              rw [_root_.Vector.dotProduct, _root_.Vector.dotProduct, _root_.Vector.dotProduct,
                ← Fin.foldl_eq_finRange_foldl, ← Fin.foldl_eq_finRange_foldl, ← Fin.foldl_eq_finRange_foldl]
              have hfold : ∀ (f : Fin k → ℚ), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
                have h := List.sum_ofFn (f := f)
                rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
                simpa only [Fin.foldl_eq_finRange_foldl] using h
              rw [hfold, hfold, hfold, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun col _ => ?_
              have hmap : ∀ (v : _root_.Vector Int k),
                  (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[col] = (v[col] : ℚ) := fun v => by
                change (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[col.val] = _
                rw [_root_.Vector.getElem_map _ col.isLt]; rfl
              rw [hmap, hmap, hmap]
              have hrow : (Bcur'.row ⟨a + p.1.val, by omega⟩)[col] =
                  (Bcur.row ⟨a + p.1.val, by omega⟩)[col] + (-(q : Int)) * (Bcur.row ⟨a + p.2.val, by omega⟩)[col] := by
                rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
                dsimp only [Bcur']
                rw [Hex.Matrix.getElem_rowAdd, ite_eq_left rfl]
              rw [hrow, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
              ring
            rw [hdot_sub, hinv.hdot p.1, hinv.hdot p.2]
            have hdiv : q * curY p.2 + curY p.1 % curY p.2 = curY p.1 := by
              dsimp [q]; rw [Nat.mul_comm]; exact Nat.div_add_mod (curY p.1) (curY p.2)
            have hdivQ : (q : ℚ) * (curY p.2 : ℚ) + ((curY p.1 % curY p.2 : Nat) : ℚ) = (curY p.1 : ℚ) := by
              rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]
            linarith
          · have hne_row : (⟨a + u.val, by omega⟩ : Fin k) ≠ ⟨a + p.1.val, by omega⟩ :=
              fun h => hu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            have hrow : Bcur'.row ⟨a + u.val, by omega⟩ = Bcur.row ⟨a + u.val, by omega⟩ := by
              apply _root_.Vector.ext; intro col hcol
              change (Bcur'.row ⟨a + u.val, by omega⟩)[(⟨col, hcol⟩ : Fin k)] =
                (Bcur.row ⟨a + u.val, by omega⟩)[(⟨col, hcol⟩ : Fin k)]
              rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
              dsimp only [Bcur']
              rw [Hex.Matrix.getElem_rowAdd, ite_eq_right hne_row]
            rw [hrow, hinv.hdot u]
            simp [curY', Function.update_of_ne hu]
      exact ih Bcur' curY' hinv' hpot'

/-- Initial `DualLoopInv` after sign normalization `negateNegRowsAux`. -/
private theorem negateNegRowsAux_unimodular {k s : Nat} (a b : Nat) (hstop : a + s ≤ k) (hb : b = a + s)
    (y : Fin s → Int) (B : Hex.Matrix Int k k) :
    ∀ (m : Nat) (hm : m ≤ s),
      ∃ E : _root_.Matrix (Fin k) (Fin k) Int,
        BlockUnimodular k a b E ∧
        E * HexMatrixTheory.matrixEquiv B =
          HexMatrixTheory.matrixEquiv (negateNegRowsAux a hstop y m hm B) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨1, ⟨by simp, fun r _ c => by simp [Matrix.one_apply], fun r hra hrb c hc => by
      simp [Matrix.one_apply, show r ≠ c from fun h => by subst h; omega]⟩, by simp [negateNegRowsAux]⟩
  | succ m ih =>
    intro hm
    obtain ⟨Eprev, hEp, hEpMul⟩ := ih (by omega)
    simp only [negateNegRowsAux]
    split_ifs with hneg
    · obtain ⟨hEn, hEnMul⟩ :=
        elemNegMat_spec (a := a) (b := b) (negateNegRowsAux a hstop y m (by omega) B)
          ⟨a + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      exact ⟨elemNegMat k ⟨a + m, by omega⟩ * Eprev, hEn.mul hEp, by rw [Matrix.mul_assoc, hEpMul, hEnMul]⟩
    · exact ⟨Eprev, hEp, hEpMul⟩

private theorem negateNegRowsAux_row_spec {k s : Nat} (a : Nat) (hstop : a + s ≤ k)
    (y : Fin s → Int) (B : Hex.Matrix Int k k) :
    ∀ (m : Nat) (hm : m ≤ s) (u : Fin s) (col : Fin k),
      ((negateNegRowsAux a hstop y m hm B).row ⟨a + u.val, by omega⟩)[col] =
        if u.val < m ∧ y u < 0 then -((B.row ⟨a + u.val, by omega⟩)[col])
        else (B.row ⟨a + u.val, by omega⟩)[col] := by
  intro m
  induction m with
  | zero => intro _ u col; simp [negateNegRowsAux]
  | succ m ih =>
    intro hm u col
    simp only [negateNegRowsAux]
    by_cases hneg : y ⟨m, by omega⟩ < 0
    · simp only [hneg, ↓reduceIte]
      by_cases hum : u.val = m
      · have hufin : u = ⟨m, by omega⟩ := Fin.ext hum
        have hrow : ((Hex.Matrix.rowScale (negateNegRowsAux a hstop y m (by omega) B) ⟨a + m, by omega⟩ (-1)).row
            ⟨a + u.val, by omega⟩)[col] = -((negateNegRowsAux a hstop y m (by omega) B).row ⟨a + u.val, by omega⟩)[col] := by
          rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowScale,
            ite_eq_left (Fin.ext (by dsimp only []; omega))]
          simp [hum]
        rw [hrow, ih (by omega) u col]
        have hyu : y u < 0 := by rw [hufin]; exact hneg
        simp [hum, hyu]
      · have hne : (⟨a + u.val, by omega⟩ : Fin k) ≠ ⟨a + m, by omega⟩ :=
          fun h => hum (by have := congrArg Fin.val h; dsimp at this; omega)
        have hrow : ((Hex.Matrix.rowScale (negateNegRowsAux a hstop y m (by omega) B) ⟨a + m, by omega⟩ (-1)).row
            ⟨a + u.val, by omega⟩)[col] = ((negateNegRowsAux a hstop y m (by omega) B).row ⟨a + u.val, by omega⟩)[col] := by
          rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowScale, ite_eq_right hne]
        rw [hrow, ih (by omega) u col]
        have hiff : (u.val < m + 1 ∧ y u < 0) ↔ (u.val < m ∧ y u < 0) := by omega
        simp only [hiff]
    · simp only [hneg, ↓reduceIte]
      rw [ih (by omega) u col]
      by_cases hum : u.val = m
      · have hufin : u = ⟨m, by omega⟩ := Fin.ext hum
        have hyu : ¬ y u < 0 := by rw [hufin]; exact hneg
        simp [hum, hyu]
      · have hiff : (u.val < m + 1 ∧ y u < 0) ↔ (u.val < m ∧ y u < 0) := by omega
        simp only [hiff]

/-- **Master `dualInsert` Structural Theorem**:
for any independent `B`, `2 ≤ b - a`, `b ≤ k`, and nonzero `z : Fin (b - a) → ℤ` with `∀ u, |z u| ≤ Z`:
1. `B' = dualInsert B a b z` is unimodularly equivalent to `B` via `BlockUnimodular k a b E`.
2. Every row `m` of `B'` satisfies `bkzRowNorm B' m ≤ (2 * Z)^2 * R` whenever `∀ r, bkzRowNorm B r ≤ R`!
3. For `w = dualVec B a b z`: `⟨B'.row m, w⟩ = 0` for all `m < b - 1`, and `⟨B'.row (b - 1), w⟩ = g`
   for some positive integer `g ≥ 1`! -/
theorem dualInsert_master {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0) (Z : Nat) (hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z) :
    let B' := dualInsert B a b z
    let w := dualVec B a b hb z
    (∃ E : _root_.Matrix (Fin k) (Fin k) Int,
      BlockUnimodular k a b E ∧ E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B') ∧
    (∀ R : Int, (∀ r : Fin k, bkzRowNorm B r ≤ R) →
      ∀ m : Fin k, bkzRowNorm B' m ≤ ((2 * Z : Nat) : Int) ^ 2 * R) ∧
    (∀ m : Fin k, m.val < b - 1 →
      (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row m)).dotProduct w = 0) ∧
    (∃ g : Nat, 1 ≤ g ∧
      (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row ⟨b - 1, by omega⟩)).dotProduct w = (g : ℚ)) := by
  intro B' w
  let s := b - a
  have hs : 2 ≤ s := h2
  have hstop : a + s ≤ k := by dsimp [s]; omega
  have hb_eq : b = a + s := by dsimp [s]; omega
  let y : Fin s → Int := revCoord z
  let B0 : Hex.Matrix Int k k := negateNegRowsAux a hstop y s le_rfl B
  let curY0 : Fin s → Nat := zAbs y
  have hy_bound : ∀ u : Fin s, curY0 u ≤ Z := fun u => hZ ⟨s - 1 - u.val, by omega⟩
  have hZ_pos : 1 ≤ Z := by
    have hex : ∃ u : Fin s, z u ≠ 0 := by by_contra hall; push Not at hall; exact hz (funext hall)
    obtain ⟨u, hu⟩ := hex
    exact Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr hu) (hZ u)
  -- Initial `DualLoopInv` at `B0, curY0` with `Bcap = 2 * Z`.
  obtain ⟨E0, hE0, hE0_mul⟩ := negateNegRowsAux_unimodular a b hstop hb_eq y B s le_rfl
  have hinv0 : Nonempty (DualLoopInv a b hstop hb_eq B B0 w (2 * Z) B0 curY0) := by
    have hnz0 : ∃ u : Fin s, 0 < curY0 u := by
      have hex : ∃ t : Fin s, z t ≠ 0 := by by_contra hall; push Not at hall; exact hz (funext hall)
      obtain ⟨t, ht⟩ := hex
      refine ⟨⟨s - 1 - t.val, by omega⟩, ?_⟩
      have hidx : (⟨s - 1 - (s - 1 - t.val), by omega⟩ : Fin s) = t := Fin.ext (by dsimp; omega)
      have hy_ne : y ⟨s - 1 - t.val, by omega⟩ ≠ 0 := by
        dsimp only [y, revCoord]; rw [hidx]; exact ht
      exact Int.natAbs_pos.mpr hy_ne
    refine ⟨⟨E0, hE0, hE0_mul, fun u t => if u = t then 1 else 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, hnz0⟩⟩
    · intro u col
      rw [Finset.sum_eq_single u]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro u
      rw [Finset.sum_eq_single u]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro r t _
      have hr := hy_bound r; have ht := hy_bound t; omega
    · intro _; omega
    · intro u
      have hdotB := row_dot_dualVec B hind a b hb z ⟨a + u.val, by omega⟩ (by dsimp; omega)
      rw [dif_pos (by dsimp; omega)] at hdotB
      have hidx : (⟨b - 1 - (a + u.val), by omega⟩ : Fin (b - a)) = ⟨s - 1 - u.val, by omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hidx] at hdotB
      have hrow_eq : ∀ col : Fin k,
          (B0.row ⟨a + u.val, by omega⟩)[col] =
            if y u < 0 then -((B.row ⟨a + u.val, by omega⟩)[col]) else (B.row ⟨a + u.val, by omega⟩)[col] := by
        intro col
        have h := negateNegRowsAux_row_spec a hstop y B s le_rfl u col
        simpa only [u.isLt, true_and] using h
      by_cases hneg : y u < 0
      · have hdot0 :
            (_root_.Vector.map (fun x : Int => (x : ℚ)) (B0.row ⟨a + u.val, by omega⟩)).dotProduct w =
              -((_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a + u.val, by omega⟩)).dotProduct w) := by
          rw [_root_.Vector.dotProduct, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl, ← Fin.foldl_eq_finRange_foldl]
          have hf : ∀ (f : Fin k → ℚ), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
            have h := List.sum_ofFn (f := f)
            rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
            simpa only [Fin.foldl_eq_finRange_foldl] using h
          rw [hf, hf, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun col _ => ?_
          have hmap : ∀ (v : _root_.Vector Int k), (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[col] = (v[col] : ℚ) := fun v => by
            change (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[col.val] = _
            rw [_root_.Vector.getElem_map _ col.isLt]; rfl
          rw [hmap, hmap, hrow_eq col, if_pos hneg, Int.cast_neg, neg_mul]
        rw [hdot0, hdotB]
        have habs : (curY0 u : ℚ) = -(y u : ℚ) := by
          have h1 : ((y u).natAbs : Int) = -(y u) := by omega
          have h2 : (((y u).natAbs : Int) : ℚ) = (-(y u) : ℚ) := by exact_mod_cast h1
          simpa [curY0, zAbs] using h2
        rw [habs]; rfl
      · have hdot0 :
            (_root_.Vector.map (fun x : Int => (x : ℚ)) (B0.row ⟨a + u.val, by omega⟩)).dotProduct w =
              (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a + u.val, by omega⟩)).dotProduct w := by
          congr 1; apply _root_.Vector.ext; intro col hcol
          change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B0.row ⟨a + u.val, by omega⟩))[(⟨col, hcol⟩ : Fin k)] =
            (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a + u.val, by omega⟩))[(⟨col, hcol⟩ : Fin k)]
          have hmap : ∀ (v : _root_.Vector Int k),
              (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[(⟨col, hcol⟩ : Fin k)] = (v[(⟨col, hcol⟩ : Fin k)] : ℚ) := fun v => by
            change (_root_.Vector.map (fun x : Int => (x : ℚ)) v)[col] = _
            rw [_root_.Vector.getElem_map _ hcol]; rfl
          rw [hmap, hmap, hrow_eq ⟨col, hcol⟩, if_neg hneg]
        rw [hdot0, hdotB]
        have habs : (curY0 u : ℚ) = (y u : ℚ) := by
          have h1 : ((y u).natAbs : Int) = y u := by omega
          have h2 : (((y u).natAbs : Int) : ℚ) = (y u : ℚ) := by exact_mod_cast h1
          simpa [curY0, zAbs] using h2
        rw [habs]; rfl
  -- Run `dualInsertLoop` with `fuel = bitPot curY0`.
  have ⟨⟨hinv1⟩, hzero2⟩ := dualInsertLoop_spec a b hs hstop hb_eq B B0 w (2 * Z) (bitPot curY0) B0 curY0 hinv0 le_rfl
  set res := dualInsertLoop a hs hstop (bitPot curY0) B0 curY0
  set iTop := (findTop2 hs res.2).1
  set jTop := (findTop2 hs res.2).2
  have ⟨hij_top, hle_top, htop2_res⟩ := findTop2_spec hs res.2
  change iTop ≠ jTop at hij_top
  change res.2 jTop ≤ res.2 iTop at hle_top
  change ∀ k : Fin s, k ≠ iTop → k ≠ jTop → res.2 k ≤ res.2 jTop at htop2_res
  have hcur_zero_other : ∀ u : Fin s, u ≠ iTop → res.2 u = 0 := by
    intro u hu
    by_cases huj : u = jTop
    · subst huj; exact hzero2
    · have hle0 := htop2_res u hu huj
      omega
  have hiTop_pos : 0 < res.2 iTop := by
    obtain ⟨u0, hu0⟩ := hinv1.hnz
    by_cases h : u0 = iTop
    · subst h; exact hu0
    · exfalso; have := hcur_zero_other u0 h; omega
  have hB'_def : B' =
      if iTop.val = s - 1 then res.1
      else Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩ := by
    dsimp only [B']; unfold dualInsert; rw [dite_eq_left ⟨h2, hb⟩]
  -- Helper: row norm bound on `res.1` directly from `hinv1`.
  have hres1_norm : ∀ R : Int, (∀ r : Fin k, bkzRowNorm B r ≤ R) →
      ∀ m : Fin k, bkzRowNorm res.1 m ≤ ((2 * Z : Nat) : Int) ^ 2 * R := by
    intro R hR m
    have hRnn : 0 ≤ R := (bkzRowNorm_nonneg B m).trans (hR m)
    by_cases hm : m.val < a ∨ b ≤ m.val
    · have hrow_eq : res.1.row m = B.row m := by
        apply _root_.Vector.ext; intro col hcol
        have h := congrFun (congrFun hinv1.hEB m) ⟨col, hcol⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single m] at h
        · rw [hinv1.hE.outside_row m hm m, ite_eq_left rfl, one_mul] at h
          change (res.1.row m)[(⟨col, hcol⟩ : Fin k)] = (B.row m)[(⟨col, hcol⟩ : Fin k)]
          rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
          simpa only [HexMatrixTheory.matrixEquiv_apply] using h.symm
        · intro c _ hc; rw [hinv1.hE.outside_row m hm c, ite_eq_right (Ne.symm hc), zero_mul]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      rw [bkzRowNorm_eq, hrow_eq, ← bkzRowNorm_eq]
      have h1 : (1 : Int) ≤ ((2 * Z : Nat) : Int) ^ 2 := by
        have : (1 : Int) ≤ ((2 * Z : Nat) : Int) := by exact_mod_cast (show 1 ≤ 2 * Z by omega)
        nlinarith
      calc
        bkzRowNorm B m ≤ R := hR m
        _ = 1 * R := (one_mul R).symm
        _ ≤ ((2 * Z : Nat) : Int) ^ 2 * R := mul_le_mul_of_nonneg_right h1 hRnn
    · let u : Fin s := ⟨m.val - a, by omega⟩
      have hm_eq : m = ⟨a + u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
      -- Every `B0.row (a + t)` has same `normSq` as `B.row (a + t)` (≤ R)!
      have hB0_norm : ∀ t : Fin s, (B0.row ⟨a + t.val, by omega⟩).normSq ≤ R := by
        intro t
        have hsq_eq : (B0.row ⟨a + t.val, by omega⟩).normSq = bkzRowNorm B ⟨a + t.val, by omega⟩ := by
          rw [bkzRowNorm_eq, _root_.Vector.normSq, _root_.Vector.normSq,
            _root_.Vector.dotProduct, _root_.Vector.dotProduct,
            ← Fin.foldl_eq_finRange_foldl, ← Fin.foldl_eq_finRange_foldl]
          have hf : ∀ (f : Fin k → Int), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
            have h := List.sum_ofFn (f := f)
            rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
            simpa only [Fin.foldl_eq_finRange_foldl] using h
          rw [hf, hf]
          refine Finset.sum_congr rfl fun col _ => ?_
          have hr := negateNegRowsAux_row_spec a hstop y B s le_rfl t col
          simp only [t.isLt, true_and] at hr
          dsimp only [B0]; rw [hr]; split_ifs <;> ring
        rw [hsq_eq]; exact hR ⟨a + t.val, by omega⟩
      -- Cauchy–Schwarz / triangle bound: `‖∑ T u t * e_t‖² ≤ (∑ |T u t|)^2 * R`!
      have hcomb_le : (res.1.row m).normSq ≤ ((∑ t : Fin s, (hinv1.T u t).natAbs : Nat) : Int) ^ 2 * R := by
        let eSign : Fin s → _root_.Vector Int k := fun t =>
          _root_.Vector.ofFn fun col : Fin k =>
            if hinv1.T u t < 0 then -((B0.row ⟨a + t.val, by omega⟩)[col])
            else (B0.row ⟨a + t.val, by omega⟩)[col]
        have heSign_get : ∀ (t : Fin s) (col : Fin k),
            (eSign t)[col] = if hinv1.T u t < 0 then -((B0.row ⟨a + t.val, by omega⟩)[col])
              else (B0.row ⟨a + t.val, by omega⟩)[col] := fun t col => by
          change (_root_.Vector.ofFn (fun c : Fin k =>
            if hinv1.T u t < 0 then -((B0.row ⟨a + t.val, by omega⟩)[c])
            else (B0.row ⟨a + t.val, by omega⟩)[c]))[col.val] = _
          rw [_root_.Vector.getElem_ofFn]
        have heSign_norm : ∀ t : Fin s, (eSign t).normSq ≤ R := by
          intro t
          have hsq : (eSign t).normSq = (B0.row ⟨a + t.val, by omega⟩).normSq := by
            rw [_root_.Vector.normSq, _root_.Vector.normSq, _root_.Vector.dotProduct, _root_.Vector.dotProduct,
              ← Fin.foldl_eq_finRange_foldl, ← Fin.foldl_eq_finRange_foldl]
            have hf : ∀ (f : Fin k → Int), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
              have h := List.sum_ofFn (f := f)
              rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
              simpa only [Fin.foldl_eq_finRange_foldl] using h
            rw [hf, hf]
            refine Finset.sum_congr rfl fun col _ => by rw [heSign_get t col]; split_ifs <;> ring
          rw [hsq]; exact hB0_norm t
        have hrep_pos : res.1.row m =
            _root_.Vector.ofFn fun col : Fin k => ∑ t : Fin s, ((hinv1.T u t).natAbs : Int) * (eSign t)[col] := by
          apply _root_.Vector.ext; intro col hcol
          change (res.1.row m)[(⟨col, hcol⟩ : Fin k)] = _
          rw [show res.1.row m = res.1.row ⟨a + u.val, by omega⟩ from congrArg res.1.row hm_eq,
            hinv1.hrep u ⟨col, hcol⟩, _root_.Vector.getElem_ofFn]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [heSign_get t ⟨col, hcol⟩]
          split_ifs with hneg
          · have h1 : ((hinv1.T u t).natAbs : Int) = -(hinv1.T u t) := by omega
            rw [h1]; ring
          · have h1 : ((hinv1.T u t).natAbs : Int) = hinv1.T u t := by omega
            rw [h1]
        have hnorm_sum : (res.1.row m).normSq =
            ∑ col : Fin k, (∑ t : Fin s, ((hinv1.T u t).natAbs : Int) * (eSign t)[col]) ^ 2 := by
          rw [hrep_pos, _root_.Vector.normSq, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
          have hf : ∀ (f : Fin k → Int), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
            have h := List.sum_ofFn (f := f)
            rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
            simpa only [Fin.foldl_eq_finRange_foldl] using h
          rw [hf]
          refine Finset.sum_congr rfl fun col _ => ?_
          have hget : (_root_.Vector.ofFn (fun c : Fin k => ∑ t : Fin s, ((hinv1.T u t).natAbs : Int) * (eSign t)[c]))[col] =
              ∑ t : Fin s, ((hinv1.T u t).natAbs : Int) * (eSign t)[col] := by
            change (_root_.Vector.ofFn (fun c : Fin k => ∑ t : Fin s, ((hinv1.T u t).natAbs : Int) * (eSign t)[c]))[col.val] = _
            rw [_root_.Vector.getElem_ofFn]
          rw [hget, sq]
        rw [hnorm_sum]
        exact nonneg_comb_normSq_le eSign (fun t => (hinv1.T u t).natAbs) R heSign_norm
      have hl1_le : (∑ t : Fin s, (hinv1.T u t).natAbs) ≤ 2 * Z := by
        have h1 := (hinv1.hl1 u).trans (hinv1.hM_le u)
        rw [max_eq_right (by omega : 1 ≤ 2 * Z)] at h1
        exact h1
      have hsq_le : ((∑ t : Fin s, (hinv1.T u t).natAbs : Nat) : Int) ^ 2 ≤ ((2 * Z : Nat) : Int) ^ 2 := by
        have hInt : ((∑ t : Fin s, (hinv1.T u t).natAbs : Nat) : Int) ≤ ((2 * Z : Nat) : Int) := by exact_mod_cast hl1_le
        exact pow_le_pow_left₀ (by positivity) hInt 2
      rw [bkzRowNorm_eq]
      exact hcomb_le.trans (mul_le_mul_of_nonneg_right hsq_le hRnn)
  -- Helper: dot product of `res.1.row m` with `w` for `m < a` is `0`!
  have hres1_dot_below : ∀ m : Fin k, m.val < a →
      (_root_.Vector.map (fun x : Int => (x : ℚ)) (res.1.row m)).dotProduct w = 0 := by
    intro m hm
    have hrow_eq : res.1.row m = B.row m := by
      apply _root_.Vector.ext; intro col hcol
      have h := congrFun (congrFun hinv1.hEB m) ⟨col, hcol⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single m] at h
      · rw [hinv1.hE.outside_row m (Or.inl hm) m, ite_eq_left rfl, one_mul] at h
        change (res.1.row m)[(⟨col, hcol⟩ : Fin k)] = (B.row m)[(⟨col, hcol⟩ : Fin k)]
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
        simpa only [HexMatrixTheory.matrixEquiv_apply] using h.symm
      · intro c _ hc; rw [hinv1.hE.outside_row m (Or.inl hm) c, ite_eq_right (Ne.symm hc), zero_mul]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rw [hrow_eq]
    have hdotB := row_dot_dualVec B hind a b hb z m (by omega)
    rw [dite_eq_right (by omega)] at hdotB
    exact hdotB
  -- Now split on whether final swap occurred (`iTop.val = s - 1` vs `iTop.val ≠ s - 1`).
  by_cases hlast : iTop.val = s - 1
  · have hB'_eq : B' = res.1 := by rw [hB'_def, ite_eq_left hlast]
    rw [hB'_eq]
    refine ⟨⟨hinv1.E, hinv1.hE, hinv1.hEB⟩, hres1_norm, ?_, ⟨res.2 iTop, hiTop_pos, ?_⟩⟩
    · intro m hm
      by_cases hma : m.val < a
      · exact hres1_dot_below m hma
      · let u : Fin s := ⟨m.val - a, by omega⟩
        have hm_eq : m = ⟨a + u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
        have hne : u ≠ iTop := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
        rw [hm_eq, hinv1.hdot u, hcur_zero_other u hne, Nat.cast_zero]
    · have heq : (⟨b - 1, by omega⟩ : Fin k) = ⟨a + iTop.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hinv1.hdot iTop]
  · have hB'_eq : B' = Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩ := by
      rw [hB'_def, ite_eq_right hlast]
    obtain ⟨hEsw, hEsw_mul⟩ := elemSwapMat_spec (a := a) (b := b) res.1
      ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    rw [hB'_eq]
    refine ⟨⟨elemSwapMat k ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩ * hinv1.E,
      hEsw.mul hinv1.hE, by rw [Matrix.mul_assoc, hinv1.hEB, hEsw_mul]⟩, ?_, ?_, ⟨res.2 iTop, hiTop_pos, ?_⟩⟩
    · intro R hR m
      have hswap_row : (Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩).row m =
          if m = ⟨a + (s - 1), by omega⟩ then res.1.row ⟨a + iTop.val, by omega⟩
          else if m = ⟨a + iTop.val, by omega⟩ then res.1.row ⟨a + (s - 1), by omega⟩
          else res.1.row m := by
        apply _root_.Vector.ext; intro col hcol
        change ((Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩).row m)[(⟨col, hcol⟩ : Fin k)] = _
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowSwap]
        split_ifs <;> rfl
      rw [bkzRowNorm_eq, hswap_row]
      split_ifs <;> rw [← bkzRowNorm_eq] <;> exact hres1_norm R hR _
    · intro m hm
      have hswap_row : (Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩).row m =
          if m = ⟨a + iTop.val, by omega⟩ then res.1.row ⟨a + (s - 1), by omega⟩
          else res.1.row m := by
        have hne_last : m ≠ ⟨a + (s - 1), by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        apply _root_.Vector.ext; intro col hcol
        change ((Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩).row m)[(⟨col, hcol⟩ : Fin k)] = _
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowSwap, ite_eq_right hne_last]
        split_ifs <;> rfl
      rw [hswap_row]
      split_ifs with hmi
      · have hne : (⟨s - 1, by omega⟩ : Fin s) ≠ iTop := fun h => hlast (congrArg Fin.val h).symm
        rw [hinv1.hdot ⟨s - 1, by omega⟩, hcur_zero_other ⟨s - 1, by omega⟩ hne, Nat.cast_zero]
      · by_cases hma : m.val < a
        · exact hres1_dot_below m hma
        · let u : Fin s := ⟨m.val - a, by omega⟩
          have hm_eq : m = ⟨a + u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
          have hne : u ≠ iTop := fun h => hmi (Fin.ext (by
            dsimp only []
            have hval : u.val = iTop.val := congrArg Fin.val h
            dsimp only [u] at hval; omega))
          rw [hm_eq, hinv1.hdot u, hcur_zero_other u hne, Nat.cast_zero]
    · have hrow_last : (Hex.Matrix.rowSwap res.1 ⟨a + iTop.val, by omega⟩ ⟨a + (s - 1), by omega⟩).row ⟨b - 1, by omega⟩ =
          res.1.row ⟨a + iTop.val, by omega⟩ := by
        have heq_last : (⟨b - 1, by omega⟩ : Fin k) = ⟨a + (s - 1), by omega⟩ := Fin.ext (by dsimp [s]; omega)
        rw [heq_last, Hex.Matrix.row_rowSwap_right]
      rw [hrow_last, hinv1.hdot iTop]

/-! ## Section 5: Direct Consequences — Unimodularity, Exact Dual Determinant Drop & Unified Self-Dual Potential -/

theorem dualInsert_memLattice_iff {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice (dualInsert B a b z) v ↔ Hex.Matrix.memLattice B v := by
  let Z := ∑ u : Fin (b - a), (z u).natAbs
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u =>
    Finset.single_le_sum (f := fun t => (z t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, _, _⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  exact unimodular_memLattice_iff B (dualInsert B a b z) E hE.det_sq hEB v

theorem dualInsert_independent {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0) :
    (dualInsert B a b z).independent := by
  let Z := ∑ u : Fin (b - a), (z u).natAbs
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u =>
    Finset.single_le_sum (f := fun t => (z t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, _, _⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  exact unimodular_independent B (dualInsert B a b z) E hE.det_sq hEB hind

theorem dualInsert_gramDet_eq_outside {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0) (m : Nat) (hm : m ≤ k) (hout : m ≤ a ∨ b ≤ m) :
    Hex.GramSchmidt.Int.gramDet (dualInsert B a b z) m hm = Hex.GramSchmidt.Int.gramDet B m hm := by
  let Z := ∑ u : Fin (b - a), (z u).natAbs
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u =>
    Finset.single_le_sum (f := fun t => (z t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, _, _⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  exact blockUnimodular_gramDet_eq_outside B (dualInsert B a b z) E hE hEB m hm hout

/-- **Exact Dual Orthogonality Determinant Inequality**:
`(gramDet (dualInsert B a b z) (b - 1) : ℚ) ≤ (gramDet B b : ℚ) * dualNormSq B a b z`!
Proved cleanly via Cauchy–Schwarz on `⟨(b'_{b-1})^*, w⟩ = g ≥ 1` (`g² ≤ ‖(b'_{b-1})^*‖² * ‖w‖²`)! -/
theorem dualInsert_gramDet_last_le {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0) :
    (Hex.GramSchmidt.Int.gramDet (dualInsert B a b z) (b - 1) (by omega) : ℚ) ≤
      (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) * dualNormSq B a b hb z := by
  let B' := dualInsert B a b z
  let w := dualVec B a b hb z
  let Z := ∑ u : Fin (b - a), (z u).natAbs
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u =>
    Finset.single_le_sum (f := fun t => (z t).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, hdot0, ⟨g, hg1, hdotg⟩⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  have hind' : B'.independent := unimodular_independent B B' E hE.det_sq hEB hind
  have hDb_eq : Hex.GramSchmidt.Int.gramDet B' b hb = Hex.GramSchmidt.Int.gramDet B b hb :=
    blockUnimodular_gramDet_eq_outside B B' E hE hEB b hb (Or.inr le_rfl)
  -- Show `⟨b'*_{b-1}, w⟩ = g` (since `b'*_{b-1} = b'_{b-1} + ∑_{m < b-1} U'[b-1, m] * b'_m` and `⟨b'_m, w⟩ = 0`!).
  let last : Fin k := ⟨b - 1, by omega⟩
  have hdot_star : ((Hex.GramSchmidt.Int.basis B').row last).dotProduct w = (g : ℚ) := by
    rw [_root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
    have hf : ∀ (f : Fin k → ℚ), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
      have h := List.sum_ofFn (f := f)
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    rw [hf]
    calc
      ∑ col : Fin k, ((Hex.GramSchmidt.Int.basis B').row last)[col] * w[col]
          = ∑ col : Fin k, (∑ m : Fin k, gsoInv B' last m * ((B'.row m)[col] : ℚ)) * w[col] :=
            Finset.sum_congr rfl fun col _ => by rw [basis_row_eq_gsoInv_mul_rows B' last col]
      _ = ∑ m : Fin k, gsoInv B' last m *
            ((_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row m)).dotProduct w) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl, hf]
            congr 1; refine Finset.sum_congr rfl fun col _ => ?_
            have hmap : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row m))[col] = ((B'.row m)[col] : ℚ) := by
              change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row m))[col.val] = _
              rw [_root_.Vector.getElem_map _ col.isLt]; rfl
            rw [hmap]
      _ = gsoInv B' last last * ((_root_.Vector.map (fun x : Int => (x : ℚ)) (B'.row last)).dotProduct w) := by
            rw [Finset.sum_eq_single last]
            · intro m _ hm
              by_cases hlt : m.val < b - 1
              · rw [hdot0 m hlt, mul_zero]
              · have hgt : last.val < m.val := by
                  have : m.val ≠ last.val := fun h => hm (Fin.ext h)
                  dsimp [last] at this ⊢; omega
                rw [gsoInv_upper B' hgt, zero_mul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
      _ = (g : ℚ) := by rw [gsoInv_diag, one_mul, hdotg]
  -- Elementary Cauchy–Schwarz over `ℚ`: `⟨u, w⟩^2 ≤ ‖u‖² * ‖w‖²` (2 lines via `∑ (u_c * t - w_c)^2 ≥ 0`)!
  let u := (Hex.GramSchmidt.Int.basis B').row last
  have hu_pos : 0 < u.normSq := gso_normSq_pos B' hind' last
  have hcs : (u.dotProduct w) ^ 2 ≤ u.normSq * w.normSq := by
    let α : ℚ := u.dotProduct w / u.normSq
    have hnn : 0 ≤ ∑ col : Fin k, (w[col] - α * u[col]) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf : ∀ (f : Fin k → ℚ), Fin.foldl k (fun acc c => acc + f c) 0 = ∑ c : Fin k, f c := fun f => by
      have h := List.sum_ofFn (f := f)
      rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
      simpa only [Fin.foldl_eq_finRange_foldl] using h
    have hexp : (∑ col : Fin k, (w[col] - α * u[col]) ^ 2) =
        w.normSq - (u.dotProduct w) ^ 2 / u.normSq := by
      have hw : w.normSq = ∑ col : Fin k, w[col] * w[col] := by
        rw [_root_.Vector.normSq, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl, hf]
      have hu : u.normSq = ∑ col : Fin k, u[col] * u[col] := by
        rw [_root_.Vector.normSq, _root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl, hf]
      have hud : u.dotProduct w = ∑ col : Fin k, u[col] * w[col] := by
        rw [_root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl, hf]
      have h1 : (∑ col : Fin k, (w[col] - α * u[col]) ^ 2) =
          (∑ col : Fin k, w[col] * w[col]) - 2 * α * (∑ col : Fin k, u[col] * w[col]) +
            α ^ 2 * (∑ col : Fin k, u[col] * u[col]) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [h1, ← hw, ← hu, ← hud]
      dsimp only [α]; field_simp [hu_pos.ne']; ring
    rw [hexp] at hnn
    have hdiv : (u.dotProduct w) ^ 2 / u.normSq ≤ w.normSq := by linarith
    exact (div_le_iff₀ hu_pos).mp hdiv |> fun h => by linarith
  -- Plug `u.dotProduct w = g ≥ 1`, `w.normSq = dualNormSq`, and `u.normSq = D'[b] / D'[b-1]`!
  rw [hdot_star, dualVec_normSq_eq B hind a b hb z] at hcs
  have hg_sq : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have h1 : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg1
    nlinarith
  have h1_le : (1 : ℚ) ≤ u.normSq * dualNormSq B a b hb z := hg_sq.trans hcs
  have hu_eq : u.normSq = (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) /
      (Hex.GramSchmidt.Int.gramDet B' (b - 1) (by omega) : ℚ) := by
    have h1 := gso_normSq_eq_div_gramDet B' hind' last
    have hsub : last.val + 1 = b := by dsimp [last]; omega
    have hdet_b : Hex.GramSchmidt.Int.gramDet B' (last.val + 1) last.isLt =
        Hex.GramSchmidt.Int.gramDet B' b hb :=
      Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ hsub
    rw [hdet_b, hDb_eq] at h1
    exact h1
  have hDb1'_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B' (b - 1) (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B' hind' (b - 1) (by omega)
  rw [hu_eq] at h1_le
  have hmul := mul_le_mul_of_nonneg_left h1_le hDb1'_pos.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hDb1'_pos.ne'] at hmul
  exact hmul

/-- **Strict `(99/100)` Dual Determinant Drop Theorem**:
if `100 * dualClearedNorm B a b z < 99 * dualClearedNorm B a b e_0`, then
`100 * gramDet (dualInsert B a b z) (b - 1) < 99 * gramDet B (b - 1)`! -/
theorem dualInsert_gramDet_drop_99 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0)
    (himp : 100 * dualClearedNorm B a b hb z < 99 * dualClearedNorm B a b hb (dualUnit0 (b - a))) :
    100 * Hex.GramSchmidt.Int.gramDet (dualInsert B a b z) (b - 1) (by omega) <
      99 * Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) := by
  have hP_pos : (0 : ℚ) <
      ∏ j ∈ Finset.Icc a b, if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1 := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hb
    rw [dif_pos hj_le]
    exact_mod_cast gramDet_pos_all B hind j hj_le
  have himpQ : (100 : ℚ) * dualNormSq B a b hb z <
      99 * dualNormSq B a b hb (dualUnit0 (b - a)) := by
    have h1 : ((100 * dualClearedNorm B a b hb z : Int) : ℚ) <
        ((99 * dualClearedNorm B a b hb (dualUnit0 (b - a)) : Int) : ℚ) := by exact_mod_cast himp
    rw [Int.cast_mul, Int.cast_mul, dualClearedNorm_eq_prod_mul_dualNormSq B hind,
      dualClearedNorm_eq_prod_mul_dualNormSq B hind] at h1
    push_cast at h1
    nlinarith
  rw [dualNormSq_unit0 B a b (by omega) hb] at himpQ
  have hDb_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind b hb
  have hle := dualInsert_gramDet_last_le B hind a b h2 hb z hz
  have hltQ : (100 : ℚ) * (Hex.GramSchmidt.Int.gramDet (dualInsert B a b z) (b - 1) (by omega) : ℚ) <
      99 * (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) := by
    have hmul : (100 : ℚ) * ((Hex.GramSchmidt.Int.gramDet B b hb : ℚ) * dualNormSq B a b hb z) <
        99 * (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) := by
      have h1 := mul_lt_mul_of_pos_left himpQ hDb_pos
      have hrhs : (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) *
          (99 * ((Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B b hb : ℚ))) =
          99 * (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) := by
        field_simp [hDb_pos.ne']
      linarith
    linarith
  exact_mod_cast hltQ

/-! ## Section 6: Unified Pure-`Nat` Potential Termination for Self-Dual BKZ -/

/-- Single integer potential on window `[lo, hi)`: `Π_{[lo, hi)}(B) = ∏_{r=lo+1}^{hi-1} D[r]`. -/
def windowPotential {k : Nat} (B : Hex.Matrix Int k k) (lo hi : Nat) (_hhi : hi ≤ k) : Nat :=
  ∏ r ∈ Finset.Ioo lo hi, if hr : r ≤ k then Hex.GramSchmidt.Int.gramDet B r hr else 1

theorem windowPotential_pos {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (lo hi : Nat) (hhi : hi ≤ k) : 0 < windowPotential B lo hi hhi := by
  unfold windowPotential
  refine Finset.prod_pos fun r hr => ?_
  have hr_le : r ≤ k := by have := (Finset.mem_Ioo.mp hr).2; omega
  rw [dite_eq_left hr_le]
  exact gramDet_pos_all B hind r hr_le

/-- **Unified Pure-`Nat` Self-Dual Potential Drop Theorem**:
if `B'` has `D'[r] ≤ D[r]` for all `r ∈ (lo, hi)` (e.g. after Primal-SVP + LLL, OR Dual-SVP + LLL!)
AND at least ONE index `r₀ ∈ (lo, hi)` drops strictly by `< 99/100` (`100 * D'[r₀] < 99 * D[r₀]`),
then `100 * Π(B') < 99 * Π(B)`! -/
theorem windowPotential_drop_99 {k : Nat} (B B' : Hex.Matrix Int k k)
    (hind : B.independent) (hind' : B'.independent)
    (lo hi : Nat) (hhi : hi ≤ k)
    (hle : ∀ r (hr : r ≤ k), lo < r → r < hi →
      Hex.GramSchmidt.Int.gramDet B' r hr ≤ Hex.GramSchmidt.Int.gramDet B r hr)
    (r0 : Nat) (hr0_lo : lo < r0) (hr0_hi : r0 < hi)
    (hdrop : 100 * Hex.GramSchmidt.Int.gramDet B' r0 (by omega) <
      99 * Hex.GramSchmidt.Int.gramDet B r0 (by omega)) :
    100 * windowPotential B' lo hi hhi < 99 * windowPotential B lo hi hhi := by
  have hr0_mem : r0 ∈ Finset.Ioo lo hi := Finset.mem_Ioo.mpr ⟨hr0_lo, hr0_hi⟩
  let f : Nat → Nat := fun r => if hr : r ≤ k then Hex.GramSchmidt.Int.gramDet B r hr else 1
  let f' : Nat → Nat := fun r => if hr : r ≤ k then Hex.GramSchmidt.Int.gramDet B' r hr else 1
  have hrest_pos : 0 < ∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r := by
    refine Finset.prod_pos fun r hr => ?_
    have hmem := Finset.mem_of_mem_erase hr
    have hr_le : r ≤ k := by have := (Finset.mem_Ioo.mp hmem).2; omega
    simp only [f', dite_eq_left hr_le]
    exact gramDet_pos_all B' hind' r hr_le
  have hrest_le : (∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r) ≤
      ∏ r ∈ (Finset.Ioo lo hi).erase r0, f r := by
    have hprod_le : ∀ (S : Finset Nat),
        (∀ r ∈ S, f' r ≤ f r) → (∏ r ∈ S, f' r) ≤ ∏ r ∈ S, f r := by
      intro S
      induction S using Finset.induction_on with
      | empty => intros; simp
      | insert x s hx ih =>
        intro hle'
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hxle := hle' x (Finset.mem_insert_self _ _)
        have hsle : ∀ r ∈ s, f' r ≤ f r := fun r hr => hle' r (Finset.mem_insert_of_mem hr)
        exact Nat.mul_le_mul hxle (ih hsle)
    refine hprod_le _ fun r hr => ?_
    have hmem := Finset.mem_of_mem_erase hr
    have ⟨h1, h2⟩ := Finset.mem_Ioo.mp hmem
    have hr_le : r ≤ k := by omega
    simp only [f, f', dite_eq_left hr_le]
    exact hle r hr_le h1 h2
  have hsplit : windowPotential B lo hi hhi = f r0 * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f r :=
    (Finset.mul_prod_erase (Finset.Ioo lo hi) f hr0_mem).symm
  have hsplit' : windowPotential B' lo hi hhi = f' r0 * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r :=
    (Finset.mul_prod_erase (Finset.Ioo lo hi) f' hr0_mem).symm
  have hdrop' : 100 * f' r0 < 99 * f r0 := by
    simp only [f, f', dite_eq_left (show r0 ≤ k by omega)]; exact hdrop
  rw [hsplit, hsplit']
  calc
    100 * (f' r0 * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r)
        = (100 * f' r0) * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r := by ring
    _ < (99 * f r0) * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f' r :=
        Nat.mul_lt_mul_of_pos_right hdrop' hrest_pos
    _ ≤ (99 * f r0) * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f r :=
        Nat.mul_le_mul_left _ hrest_le
    _ = 99 * (f r0 * ∏ r ∈ (Finset.Ioo lo hi).erase r0, f r) := by ring

#print axioms dualInsert_master
#print axioms dualInsert_gramDet_drop_99
#print axioms windowPotential_drop_99

end HermiteSVP.Bkz.DualInsert
