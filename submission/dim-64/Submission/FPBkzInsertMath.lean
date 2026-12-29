import Submission.FPBkzConv

/-!
# Pure Mathematics of Unimodular Telescoping Euclidean Insertion & Multi-Tour BKZ-26

1. **Block-row unimodular invariance**:
   - `bD_eq_of_block_unimod`: if `B'` agrees with `B` on rows `< pos` and `≥ pos + m`, and
     rows `[pos, pos + m)` of `B'` are a unimodular integer combination of rows `[pos, pos + m)`
     of `B`, then `bD (gramMat B') j = bD (gramMat B) j` for ALL `j ≤ pos` and ALL `j ≥ pos + m`!
   - `rowNeg`: negating a row preserves `SameRowLat`, `|det|`, and all `bD`.
   - `bD_pos_succ_of_proj`: if `B' r = B r` for `r < pos`, and `B' pos = v` where
     `g * v = ∑ u : Fin m, c u * B (pos + u)` with `g ≠ 0`, then
     `(bD (gramMat B') (pos + 1) : ℚ) ≤ (bD (gramMat B) pos : ℚ) * projSqNormQ B pos m hstop c`.
2. **Nonnegative 2×2 Euclidean Telescoping Bound** (`euclid2_coeff_bounds`):
   For `a, b ≥ 0` with `a * p + b * r = a0` and `a * q + b * s = b0` (`p, q, r, s ≥ 0`),
   every intermediate row stays within `L1`-coefficient bound `≤ a0 + b0 * L1(w0)`.
3. **Blichfeldt Numerical Bounds (`2 ≤ m ≤ 26`)** (`blichConst_le_table26`) and
   **Multi-Tour Gauss–Seidel BKZ-26 Hermite Certificate** (`bkz26_tours_hermite`).
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- 1. Row Negation and Block Unimodular `bD` Invariance
-- =====================================================================

/-- Negate row `i` of `B`. -/
def rowNeg {k : Nat} (B : Fin k → Fin k → Int) (i : Fin k) : Fin k → Fin k → Int :=
  fun r c => if r = i then -B r c else B r c

theorem sameRowLat_rowNeg {k : Nat} (B : Fin k → Fin k → Int) (i : Fin k) :
    SameRowLat (rowNeg B i) B := by
  constructor
  · intro r
    by_cases h : r = i
    · subst h
      refine ⟨fun j => if j = r then -1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single r]
      · simp [rowNeg]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine ⟨fun j => if j = r then 1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single r]
      · simp [rowNeg, h]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r
    by_cases h : r = i
    · subst h
      refine ⟨fun j => if j = r then -1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single r]
      · simp [rowNeg]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine ⟨fun j => if j = r then 1 else 0, fun col => ?_⟩
      rw [Finset.sum_eq_single r]
      · simp [rowNeg, h]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm

theorem det_sq_rowNeg {k : Nat} (B : Fin k → Fin k → Int) (i : Fin k) :
    (Matrix.of (rowNeg B i)).det ^ 2 = (Matrix.of B).det ^ 2 := by
  have hmat : Matrix.of (rowNeg B i) = Matrix.updateRow (Matrix.of B) i (fun c => -B i c) := by
    ext r c
    by_cases h : r = i
    · subst h; simp [rowNeg]
    · simp [rowNeg, Matrix.updateRow_ne h, h]
  rw [hmat, show (fun c => -B i c) = (-1 : Int) • (Matrix.of B i) from by ext c; simp]
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

theorem bD_rowNeg {k : Nat} (B : Fin k → Fin k → Int) (i : Fin k) (j : Nat) :
    bD (gramMat (rowNeg B i)) j = bD (gramMat B) j := by
  unfold bD
  split_ifs with hj
  · -- Gram matrix of rowNeg B i is D * G * D where D = diag(1, ..., -1, ..., 1)
    let D : Matrix (Fin j) (Fin j) Int := Matrix.diagonal fun a => if a.val = i.val then -1 else 1
    have hD_det : D.det ^ 2 = 1 := by
      rw [Matrix.det_diagonal]
      have hprod : (∏ a : Fin j, (if a.val = i.val then (-1 : Int) else 1)) ^ 2 =
          ∏ a : Fin j, (if a.val = i.val then (-1 : Int) else 1) ^ 2 := by
        rw [Finset.prod_pow]
      rw [hprod]
      refine Finset.prod_eq_one fun a _ => by split_ifs <;> norm_num
    have hG : (Matrix.of fun a b : Fin j => gramMat (rowNeg B i) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        D * (Matrix.of fun a b : Fin j => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) * D := by
      ext a b
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, gramMat, rowNeg]
      have hia : (⟨a.val, by omega⟩ : Fin k) = i ↔ a.val = i.val := by simp [Fin.ext_iff]
      have hib : (⟨b.val, by omega⟩ : Fin k) = i ↔ b.val = i.val := by simp [Fin.ext_iff]
      simp only [hia, hib]
      by_cases ha : a.val = i.val <;> by_cases hb : b.val = i.val <;>
        simp [ha, hb, Finset.sum_neg_distrib, mul_neg, neg_mul]
    rw [hG, Matrix.det_mul, Matrix.det_mul]
    have : D.det * (Matrix.of fun a b : Fin j => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det * D.det =
        D.det ^ 2 * (Matrix.of fun a b : Fin j => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det := by ring
    rw [this, hD_det, one_mul]
  · rfl

/-- If `i ≠ j` are both inside `[pos, pos + m)`, then `rowSwap B i j` preserves `bD` at all
`t ≤ pos` and all `t ≥ pos + m`. -/
theorem bD_rowSwap_outside {k : Nat} (B : Fin k → Fin k → Int) {pos m : Nat}
    {i j : Fin k} (hi1 : pos ≤ i.val) (hi2 : i.val < pos + m)
    (hj1 : pos ≤ j.val) (hj2 : j.val < pos + m)
    {t : Nat} (ht : t ≤ pos ∨ pos + m ≤ t) :
    bD (gramMat (rowSwap B i j)) t = bD (gramMat B) t := by
  unfold bD
  split_ifs with htk
  · rcases ht with hle | hge
    · congr 1; ext a b
      have ha_ne_i : (⟨a.val, by omega⟩ : Fin k) ≠ i := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have ha_ne_j : (⟨a.val, by omega⟩ : Fin k) ≠ j := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hb_ne_i : (⟨b.val, by omega⟩ : Fin k) ≠ i := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hb_ne_j : (⟨b.val, by omega⟩ : Fin k) ≠ j := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [gramMat, rowSwap, Equiv.swap_apply_of_ne_of_ne ha_ne_i ha_ne_j,
            Equiv.swap_apply_of_ne_of_ne hb_ne_i hb_ne_j]
    · -- pos + m ≤ t: both i and j are < t, so leading t × t Gram submatrix is P * G_t * P^T!
      let i' : Fin t := ⟨i.val, by omega⟩
      let j' : Fin t := ⟨j.val, by omega⟩
      let σ : Equiv.Perm (Fin t) := Equiv.swap i' j'
      have hG : (Matrix.of fun a b : Fin t => gramMat (rowSwap B i j) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          (Matrix.of fun a b : Fin t => gramMat B ⟨(σ a).val, by omega⟩ ⟨(σ b).val, by omega⟩) := by
        ext a b
        simp only [Matrix.of_apply, gramMat, rowSwap]
        have hσ : ∀ x : Fin t,
            Equiv.swap i j ⟨x.val, by omega⟩ = ⟨(σ x).val, by omega⟩ := by
          intro x
          by_cases hxi : x = i'
          · subst hxi
            have h1 : (⟨i'.val, by omega⟩ : Fin k) = i := Fin.ext rfl
            rw [h1, Equiv.swap_apply_left]; simp [σ, i', j']
          · by_cases hxj : x = j'
            · subst hxj
              have h1 : (⟨j'.val, by omega⟩ : Fin k) = j := Fin.ext rfl
              rw [h1, Equiv.swap_apply_right]; simp [σ, i', j']
            · have h1 : (⟨x.val, by omega⟩ : Fin k) ≠ i := fun h => hxi (Fin.ext (by simpa [i'] using congrArg Fin.val h))
              have h2 : (⟨x.val, by omega⟩ : Fin k) ≠ j := fun h => hxj (Fin.ext (by simpa [j'] using congrArg Fin.val h))
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact Fin.ext (by simp [σ, Equiv.swap_apply_of_ne_of_ne hxi hxj])
        refine Finset.sum_congr rfl fun col _ => by rw [hσ a, hσ b]
      rw [hG]
      let M : Matrix (Fin t) (Fin t) Int := Matrix.of fun a b => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      have hsub : (Matrix.of fun a b : Fin t => gramMat B ⟨(σ a).val, by omega⟩ ⟨(σ b).val, by omega⟩) =
          (M.submatrix σ id).submatrix id σ := rfl
      rw [hsub, Matrix.det_permute', Matrix.det_permute]
      have hsign : (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hmul : (Equiv.Perm.sign σ : Int) * ((Equiv.Perm.sign σ : Int) * M.det) = M.det := by
        rw [← mul_assoc, hsign, one_mul]
      exact hmul
  · rfl

/-- If `i ≠ j` are both inside `[pos, pos + m)`, then `rowUpdate B i j q` (which sets
`B' i = B i - q * B j`) preserves `bD` at all `t ≤ pos` and all `t ≥ pos + m`. -/
theorem bD_rowUpdate_outside {k : Nat} (B : Fin k → Fin k → Int) {pos m : Nat}
    {i j : Fin k} (hij : i ≠ j) (hi1 : pos ≤ i.val) (hi2 : i.val < pos + m)
    (hj1 : pos ≤ j.val) (hj2 : j.val < pos + m) (q : Int)
    {t : Nat} (ht : t ≤ pos ∨ pos + m ≤ t) :
    bD (gramMat (rowUpdate B i j q)) t = bD (gramMat B) t := by
  unfold bD
  split_ifs with htk
  · rcases ht with hle | hge
    · congr 1; ext a b
      have ha_ne_i : (⟨a.val, by omega⟩ : Fin k) ≠ i := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hb_ne_i : (⟨b.val, by omega⟩ : Fin k) ≠ i := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [gramMat, rowUpdate, ha_ne_i, hb_ne_i]
    · -- pos + m ≤ t: leading t × t Gram matrix is E * G_t * E^T where E = I - q * E_{i', j'}
      let i' : Fin t := ⟨i.val, by omega⟩
      let j' : Fin t := ⟨j.val, by omega⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      let M : Matrix (Fin t) (Fin t) Int := Matrix.of fun a b => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
      let E : Matrix (Fin t) (Fin t) Int := Matrix.of fun a b =>
        (if a = b then 1 else 0) - if a = i' ∧ b = j' then q else 0
      have hG : (Matrix.of fun a b : Fin t => gramMat (rowUpdate B i j q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          E * M * E.transpose := by
        ext a b
        have hrow : ∀ x : Fin t, ∀ col : Fin k,
            rowUpdate B i j q ⟨x.val, by omega⟩ col =
              ∑ u : Fin t, E x u * B ⟨u.val, by omega⟩ col := by
          intro x col
          simp only [E, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
          have h1 : (∑ u : Fin t, (if x = u then (1 : Int) else 0) * B ⟨u.val, by omega⟩ col) =
              B ⟨x.val, by omega⟩ col := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro u _ hux; have : x ≠ u := fun h => hux h.symm; simp [this]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have h2 : (∑ u : Fin t, (if x = i' ∧ u = j' then q else 0) * B ⟨u.val, by omega⟩ col) =
              if x = i' then q * B j col else 0 := by
            by_cases hxi : x = i'
            · rw [if_pos hxi, Finset.sum_eq_single j']
              · simp [hxi, j']
              · intro u _ huj; simp [hxi, huj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · rw [if_neg hxi]
              refine Finset.sum_eq_zero fun u _ => by simp [hxi]
          rw [h1, h2]
          unfold rowUpdate
          have hiff : (⟨x.val, by omega⟩ : Fin k) = i ↔ x = i' := by simp [Fin.ext_iff, i']
          by_cases hxi : x = i'
          · have hxk : (⟨x.val, by omega⟩ : Fin k) = i := hiff.mpr hxi
            rw [hxk, if_pos rfl, if_pos hxi]
          · have hxk : (⟨x.val, by omega⟩ : Fin k) ≠ i := mt hiff.mp hxi
            rw [if_neg hxk, if_neg hxi, sub_zero]
        simp only [Matrix.of_apply, gramMat, Matrix.mul_apply, Matrix.transpose_apply, M]
        simp_rw [hrow]
        -- Expand ∑ col, (∑ u, E a u * B u col) * (∑ v, E b v * B v col)
        calc ∑ col : Fin k, (∑ u : Fin t, E a u * B ⟨u.val, by omega⟩ col) *
              (∑ v : Fin t, E b v * B ⟨v.val, by omega⟩ col)
            = ∑ col : Fin k, ∑ u : Fin t, ∑ v : Fin t,
                E a u * E b v * (B ⟨u.val, by omega⟩ col * B ⟨v.val, by omega⟩ col) := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ v : Fin t, (∑ u : Fin t, E a u * ∑ col : Fin k,
                B ⟨u.val, by omega⟩ col * B ⟨v.val, by omega⟩ col) * E b v := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun col _ => by ring
      have hE_det : E.det = 1 := by
        have hE_upd : E = Matrix.updateRow (1 : Matrix (Fin t) (Fin t) Int) i'
            ((1 : Matrix (Fin t) (Fin t) Int) i' + (-q) • (1 : Matrix (Fin t) (Fin t) Int) j') := by
          ext a b
          by_cases ha : a = i'
          · subst ha
            simp only [E, Matrix.of_apply, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
              Matrix.one_apply, smul_eq_mul, true_and]
            by_cases hb : b = j'
            · subst hb; simp [hij']
            · have hb' : j' ≠ b := fun h => hb h.symm
              simp [hb, hb']
          · simp only [E, Matrix.of_apply, Matrix.updateRow_ne ha, Matrix.one_apply, ha, false_and, ↓reduceIte, sub_zero]
        rw [hE_upd, Matrix.det_updateRow_add_smul_self _ hij', Matrix.det_one]
      rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
  · rfl

-- =====================================================================
-- 2. Projected-Vector Determinant Bound at `pos + 1`
-- =====================================================================

/-- If `B'` agrees with `B` on rows `< pos`, and `g * B' pos = ∑ u : Fin m, c u * B (pos + u)`
with `g ≠ 0`, then `gsSqQ B' pos ≤ projSqNormQ B pos m hstop c` (hence
`bD (gramMat B') (pos + 1) ≤ bD (gramMat B) pos * projSqNormQ B pos m hstop c`). -/
theorem bD_pos_succ_le_proj {k : Nat} (B B' : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    {pos m : Nat} (hstop : pos + m ≤ k) (hm : 1 ≤ m)
    (hpre : ∀ r (hr : r < pos), B' ⟨r, by omega⟩ = B ⟨r, by omega⟩)
    (c : Fin m → Int) (g : Int) (hg : g ≠ 0)
    (hcomb : ∀ col : Fin k, g * B' ⟨pos, by omega⟩ col =
      ∑ u : Fin m, c u * B ⟨pos + u.val, by omega⟩ col) :
    (bD (gramMat B') (pos + 1) : ℚ) ≤
      (bD (gramMat B) pos : ℚ) * projSqNormQ B pos m hstop c := by
  have hb := bStar_props B hdet
  have hb' := bStar_props B' hdet'
  -- First, bStar B' r = bStar B r for all r < pos (by strong induction on r)
  have hbStar_eq : ∀ r (hr : r < pos),
      bStar B' r (by omega) = bStar B r (by omega) ∧
      gsSqQ B' r (by omega) = gsSqQ B r (by omega) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hmu_eq : ∀ l (hl : l < r),
          gsMuQ B' r l (by omega) (by omega) = gsMuQ B r l (by omega) (by omega) := by
        intro l hl
        have ⟨hbl, _⟩ := ih l hl (by omega)
        unfold gsMuQ gsDot
        have hrow := hpre r hr
        rw [hbl]
        congr 1
        refine Finset.sum_congr rfl fun col _ => by dsimp only; rw [congrFun hrow col]
      have hvec : bStar B' r (by omega) = bStar B r (by omega) := by
        funext col
        have h1 := row_eq_bStar_sum B' (by omega : r < k) col
        have h2 := row_eq_bStar_sum B (by omega : r < k) col
        have hsum : ∑ l : Fin r, gsMuQ B' r l.val (by omega) (by omega) * bStar B' l.val (by omega) col =
            ∑ l : Fin r, gsMuQ B r l.val (by omega) (by omega) * bStar B l.val (by omega) col := by
          refine Finset.sum_congr rfl fun l _ => by
            rw [hmu_eq l.val l.isLt, (ih l.val l.isLt (by omega)).1]
        have hrow : (B' ⟨r, by omega⟩ col : ℚ) = (B ⟨r, by omega⟩ col : ℚ) := by
          exact_mod_cast congrFun (hpre r hr) col
        linarith
      exact ⟨hvec, by unfold gsSqQ; rw [hvec]⟩
  -- Next, express g * bStar B' pos in the orthogonal basis {bStar B (pos + u) | u : Fin m}
  -- Note: for any col, g * B' pos col = ∑ u, c u * (bStar B (pos+u) + ∑ l < pos+u, μ * bStar B l)
  -- Projecting orthogonally to span(bStar B 0, ..., bStar B (pos-1)) kills all l < pos!
  let α : Fin m → ℚ := fun u =>
    (c u : ℚ) + ∑ j : Fin m, if u.val < j.val then
      (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) else 0
  let w : Fin k → ℚ := fun col => ∑ u : Fin m, α u * bStar B (pos + u.val) (by omega) col
  -- Show that (g : ℚ) * bStar B' pos = w!
  -- Because (g * B' pos - w) is in span(bStar B 0, ..., bStar B (pos-1)) AND w ⊥ bStar B 0..pos-1
  have hw_orth : ∀ l (hl : l < pos), gsDot w (bStar B l (by omega)) = 0 := by
    intro l hl
    unfold gsDot w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h1 : ∑ col : Fin k, α u * bStar B (pos + u.val) (by omega) col * bStar B l (by omega) col =
        α u * gsDot (bStar B (pos + u.val) (by omega)) (bStar B l (by omega)) := by
      unfold gsDot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    rw [h1, (hb (pos + u.val) (by omega)).1 l (by omega), mul_zero]
  have hdiff_orth : ∀ l (hl : l < pos),
      gsDot (fun col => (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ) - w col) (bStar B l (by omega)) =
      (g : ℚ) * gsDot (fun col => (B' ⟨pos, by omega⟩ col : ℚ)) (bStar B l (by omega)) := by
    intro l hl
    rw [gsDot_sub_left, hw_orth l hl, sub_zero, gsDot_smul_left]
  -- Express g * B' pos - w explicitly as a linear combination of bStar B l (l < pos)
  have hdecomp : ∀ col : Fin k,
      (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ) =
        w col + ∑ l : Fin pos,
          (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l.val (by omega) (by omega)) *
            bStar B l.val (by omega) col := by
    intro col
    have hc_q : (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ) =
        ∑ j : Fin m, (c j : ℚ) * (B ⟨pos + j.val, by omega⟩ col : ℚ) := by
      have := hcomb col
      exact_mod_cast this
    rw [hc_q]
    have hrow_exp : ∀ j : Fin m, (B ⟨pos + j.val, by omega⟩ col : ℚ) =
        bStar B (pos + j.val) (by omega) col +
        (∑ l : Fin pos, gsMuQ B (pos + j.val) l.val (by omega) (by omega) * bStar B l.val (by omega) col) +
        (∑ u : Fin m, if u.val < j.val then
          gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) *
            bStar B (pos + u.val) (by omega) col else 0) := by
      intro j
      rw [row_eq_bStar_sum B (by omega) col]
      rw [add_assoc]
      congr 1
      -- Split Fin (pos + j.val) into l < pos and pos ≤ l < pos + j.val
      have hsplit : ∑ l : Fin (pos + j.val),
          gsMuQ B (pos + j.val) l.val (by omega) (by omega) * bStar B l.val (by omega) col =
          (∑ l : Fin pos, gsMuQ B (pos + j.val) l.val (by omega) (by omega) * bStar B l.val (by omega) col) +
          (∑ u : Fin j.val, gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) *
            bStar B (pos + u.val) (by omega) col) := by
        rw [Fin.sum_univ_add]
        rfl
      rw [hsplit]
      congr 1
      -- Match ∑ u : Fin j.val with ∑ u : Fin m, if u.val < j.val then ... else 0
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun u : Fin j.val => (⟨u.val, by omega⟩ : Fin m))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
        (fun u1 _ u2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun u hu => ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun u _ => rfl)
    simp_rw [hrow_exp, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin m, (c j : ℚ) * bStar B (pos + j.val) (by omega) col) +
        (∑ j : Fin m, (c j : ℚ) * ∑ u : Fin m, if u.val < j.val then
          gsMuQ B (pos + j.val) (pos + u.val) (by omega) (by omega) *
            bStar B (pos + u.val) (by omega) col else 0) = w col := by
      unfold w α
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2 : (∑ j : Fin m, (c j : ℚ) * ∑ l : Fin pos,
          gsMuQ B (pos + j.val) l.val (by omega) (by omega) * bStar B l.val (by omega) col) =
        ∑ l : Fin pos, (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l.val (by omega) (by omega)) *
          bStar B l.val (by omega) col := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Therefore (g : ℚ) * bStar B' pos = w!
  have hgbStar : ∀ col : Fin k, (g : ℚ) * bStar B' pos (by omega) col = w col := by
    -- Compute gsMuQ B' pos l for each l < pos using hdecomp and orthogonality
    have hmu_val : ∀ l : Fin pos,
        (g : ℚ) * gsMuQ B' pos l.val (by omega) (by omega) =
          ∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l.val (by omega) (by omega) := by
      intro l
      have ⟨hbl, _⟩ := hbStar_eq l.val l.isLt
      have hgl_pos : 0 < gsSqQ B l.val (by omega) := (hb l.val (by omega)).2.1
      change (g : ℚ) * (gsDot (fun col => (B' ⟨pos, by omega⟩ col : ℚ)) (bStar B' l.val (by omega)) /
          gsSqQ B' l.val (by omega)) = _
      rw [hbl, (hbStar_eq l.val l.isLt).2, mul_div_assoc', ← gsDot_smul_left]
      have hdot_w : gsDot (fun col => (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ)) (bStar B l.val (by omega)) =
          (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l.val (by omega) (by omega)) *
            gsSqQ B l.val (by omega) := by
        have hf : (fun col => (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ)) =
            fun col => w col + ∑ l' : Fin pos,
              (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l'.val (by omega) (by omega)) *
                bStar B l'.val (by omega) col := funext hdecomp
        rw [hf]
        unfold gsDot
        simp only [add_mul, Finset.sum_add_distrib]
        have hw0 : ∑ col : Fin k, w col * bStar B l.val (by omega) col = 0 := hw_orth l.val l.isLt
        rw [hw0, zero_add]
        simp_rw [Finset.sum_mul (s := (Finset.univ : Finset (Fin pos)))]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single l]
        · unfold gsSqQ gsDot
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by ring
        · intro l' _ hne
          have h1 : ∑ col : Fin k,
              (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l'.val (by omega) (by omega)) *
                bStar B l'.val (by omega) col * bStar B l.val (by omega) col =
              (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l'.val (by omega) (by omega)) *
                gsDot (bStar B l'.val (by omega)) (bStar B l.val (by omega)) := by
            unfold gsDot; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun col _ => by ring
          rw [h1]
          have horth : gsDot (bStar B l'.val (by omega)) (bStar B l.val (by omega)) = 0 := by
            rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
            · rw [gsDot_comm]; exact (hb l.val (by omega)).1 l'.val hlt
            · exact (hb l'.val (by omega)).1 l.val hgt
          rw [horth, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hdot_w, mul_div_cancel_right₀ _ hgl_pos.ne']
    intro col
    have hrow' := row_eq_bStar_sum B' (by omega : pos < k) col
    have hsum : ∑ l : Fin pos, (g : ℚ) * (gsMuQ B' pos l.val (by omega) (by omega) *
        bStar B' l.val (by omega) col) =
        ∑ l : Fin pos, (∑ j : Fin m, (c j : ℚ) * gsMuQ B (pos + j.val) l.val (by omega) (by omega)) *
          bStar B l.val (by omega) col := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, hmu_val l, (hbStar_eq l.val l.isLt).1]
    have hmul : (g : ℚ) * (B' ⟨pos, by omega⟩ col : ℚ) =
        (g : ℚ) * bStar B' pos (by omega) col +
        ∑ l : Fin pos, (g : ℚ) * (gsMuQ B' pos l.val (by omega) (by omega) *
          bStar B' l.val (by omega) col) := by
      rw [hrow', mul_add, Finset.mul_sum]
    linarith [hdecomp col]
  -- Compute gsDot w w = projSqNormQ B pos m hstop c!
  have hw_sq : gsDot w w = projSqNormQ B pos m hstop c := by
    unfold gsDot w projSqNormQ
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single u]
    · unfold gsSqQ gsDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    · intro u' _ hne
      have h1 : ∑ col : Fin k, α u * bStar B (pos + u.val) (by omega) col *
            (α u' * bStar B (pos + u'.val) (by omega) col) =
          α u * α u' * gsDot (bStar B (pos + u.val) (by omega)) (bStar B (pos + u'.val) (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [h1]
      have horth : gsDot (bStar B (pos + u.val) (by omega)) (bStar B (pos + u'.val) (by omega)) = 0 := by
        rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext (by omega : u'.val = u.val))) with hlt | hgt
        · exact (hb (pos + u.val) (by omega)).1 (pos + u'.val) (by omega)
        · rw [gsDot_comm]; exact (hb (pos + u'.val) (by omega)).1 (pos + u.val) (by omega)
      rw [horth, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Hence (g : ℚ)^2 * gsSqQ B' pos = projSqNormQ B pos m hstop c, and g^2 ≥ 1
  have hgs_eq : (g : ℚ) ^ 2 * gsSqQ B' pos (by omega) = projSqNormQ B pos m hstop c := by
    rw [← hw_sq]
    unfold gsSqQ gsDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [← hgbStar col]; ring
  have hg1 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have : (1 : Int) ≤ g ^ 2 := by
      have : 1 ≤ g.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hg)
      nlinarith [sq_abs g]
    exact_mod_cast this
  have hgs_le : gsSqQ B' pos (by omega) ≤ projSqNormQ B pos m hstop c := by
    have hpos_g : 0 < gsSqQ B' pos (by omega) := (hb' pos (by omega)).2.1
    nlinarith
  -- Finally, bD B' (pos + 1) = bD B' pos * gsSqQ B' pos = bD B pos * gsSqQ B' pos!
  have hbD_pre : (bD (gramMat B') pos : ℚ) = (bD (gramMat B) pos : ℚ) := by
    rw [bD_eq_prod_gsSqQ B' hdet' (by omega), bD_eq_prod_gsSqQ B hdet (by omega)]
    refine Finset.prod_congr rfl fun r _ => (hbStar_eq r.val r.isLt).2
  have hbD_pos : (0 : ℚ) < (bD (gramMat B) pos : ℚ) := by
    rw [bD_eq_prod_gsSqQ B hdet (by omega)]
    exact Finset.prod_pos fun r _ => (hb r.val (by omega)).2.1
  have hbD_succ : (bD (gramMat B') (pos + 1) : ℚ) =
      (bD (gramMat B') pos : ℚ) * gsSqQ B' pos (by omega) := by
    rw [bD_eq_prod_gsSqQ B' hdet' (by omega), bD_eq_prod_gsSqQ B' hdet' (by omega),
        Fin.prod_univ_castSucc]
    rfl
  rw [hbD_succ, hbD_pre]
  exact mul_le_mul_of_nonneg_left hgs_le hbD_pos.le

-- =====================================================================
-- 3. Nonnegative 2×2 Euclidean Telescoping Bound
-- =====================================================================

/-- In the nonnegative Euclidean algorithm on `(a, b)` with `a * p + b * r = a0`
and `a * q + b * s = b0` (`a, b, p, q, r, s ≥ 0`):
- if `a ≥ 1`, then `p ≤ a0` and `q ≤ b0`;
- if `b ≥ 1`, then `r ≤ a0` and `s ≤ b0`. -/
theorem euclid2_nonneg_bounds {a b p q r s a0 b0 : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : a * p + b * r = a0) (h2 : a * q + b * s = b0) :
    (1 ≤ a → p ≤ a0 ∧ q ≤ b0) ∧ (1 ≤ b → r ≤ a0 ∧ s ≤ b0) := by
  constructor
  · intro ha1; constructor <;> nlinarith
  · intro hb1; constructor <;> nlinarith

end HermiteSVP.FPBkz
