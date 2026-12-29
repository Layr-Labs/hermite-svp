import Submission.Step0Base.LLLMathGen
import Mathlib.Data.Real.Basic

/-!
# Row Operations, `lllPhi`, Gram-Schmidt Bridge, and Exact LLL/Enum Bounds

Extends `LLLMathGen` without editing it so builds stay incremental.
Covers:
- `rowSwap`, `rowUpdate` invariance (`SameRowLat`, `det^2`, `bD`, `lllPhi`, `minorB`)
- `lll_swap_decreases_bD` and `lll_swap_decreases_phi` (exact `delta_num / delta_den` potential drop)
- Gram-Schmidt orthogonalization `bStar` over `ℚ` tied directly to `bD` and `minorB`
- `qform_eq_sum_bareiss` (exact quadratic-form decomposition for enumeration soundness)
- `lll_lovasz_chain`, `lll_bstar_sq_lower`, `lll_bstar_sq_upper`
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Swap rows `i` and `j` of a `k × k` integer row-basis `B`. -/
def rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) : Fin k → Fin k → Int :=
  fun a r => B (Equiv.swap i j a) r

/-- Elementary row update: `B[i] := B[i] - q * B[j]`. -/
def rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (q : Int) : Fin k → Fin k → Int :=
  fun a r => if a = i then B i r - q * B j r else B a r

/-- LLL potential `Φ(G) = ∏_{m=1}^{k-1} bD G m` (positive integer whenever `det B ≠ 0`). -/
def lllPhi {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : Int :=
  ∏ m ∈ Finset.Ico 1 k, bD G m

theorem rowSwap_invol {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    rowSwap (rowSwap B i j) i j = B := by
  funext a r; simp [rowSwap]

theorem inRowLat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (v : Fin k → Int) :
    InRowLat (rowSwap B i j) v ↔ InRowLat B v := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c (Equiv.swap i j a), fun r => ?_⟩
    rw [hc r]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun a => by simp [rowSwap]
  · rintro ⟨c, hc⟩
    refine ⟨fun a => c (Equiv.swap i j a), fun r => ?_⟩
    rw [hc r]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun a => by simp [rowSwap]

theorem sameRowLat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    SameRowLat B (rowSwap B i j) := by
  constructor
  · intro a; exact ⟨fun t => if t = Equiv.swap i j a then 1 else 0, fun r => by simp [rowSwap]⟩
  · intro a; exact ⟨fun t => if t = Equiv.swap i j a then 1 else 0, fun r => by simp [rowSwap]⟩

theorem sameRowLat_refl {k : Nat} (B : Fin k → Fin k → Int) : SameRowLat B B :=
  ⟨fun a => ⟨fun t => if t = a then 1 else 0, fun r => by simp⟩,
   fun a => ⟨fun t => if t = a then 1 else 0, fun r => by simp⟩⟩

theorem sameRowLat_trans {k : Nat} {B0 B1 B2 : Fin k → Fin k → Int}
    (h1 : SameRowLat B0 B1) (h2 : SameRowLat B1 B2) : SameRowLat B0 B2 := by
  have step : ∀ {A B : Fin k → Fin k → Int} {v : Fin k → Int},
      (∀ i, InRowLat A (B i)) → InRowLat B v → InRowLat A v := by
    intro A B v hAB ⟨c, hc⟩
    choose C hC using hAB
    refine ⟨fun l => ∑ j : Fin k, c j * C j l, fun r => ?_⟩
    rw [hc r]
    calc ∑ j : Fin k, c j * B j r
        = ∑ j : Fin k, c j * ∑ l : Fin k, C j l * A l r :=
          Finset.sum_congr rfl fun j _ => by rw [hC j r]
      _ = ∑ j : Fin k, ∑ l : Fin k, c j * C j l * A l r :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin k, ∑ j : Fin k, c j * C j l * A l r := Finset.sum_comm
      _ = ∑ l : Fin k, (∑ j : Fin k, c j * C j l) * A l r :=
          Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
  exact ⟨fun i => step h1.1 (h2.1 i), fun i => step h2.2 (h1.2 i)⟩

theorem sameRowLat_rowUpdate {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Fin k} (hij : i ≠ j) (q : Int) : SameRowLat B (rowUpdate B i j q) := by
  constructor
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun t => if t = a then 1 else if t = j then -q else 0, fun r => ?_⟩
      simp only [rowUpdate, ite_true]
      have hsum : ∑ t : Fin k, (if t = a then (1 : Int) else if t = j then -q else 0) * B t r =
          B a r + (-q) * B j r := by
        calc _ = ∑ t : Fin k, ((if t = a then B a r else 0) + (if t = j then (-q) * B j r else 0)) :=
              Finset.sum_congr rfl fun t _ => by
                by_cases h1 : t = a
                · subst h1; simp [hij]
                · by_cases h2 : t = j
                  · subst h2; simp [h1]
                  · simp [h1, h2]
          _ = B a r + (-q) * B j r := by rw [Finset.sum_add_distrib]; simp
      rw [hsum]; ring
    · refine ⟨fun t => if t = a then 1 else 0, fun r => ?_⟩
      rw [Finset.sum_eq_single a]
      · simp [rowUpdate, ha]
      · intro t _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun t => if t = a then 1 else if t = j then q else 0, fun r => ?_⟩
      have hsum : ∑ t : Fin k, (if t = a then (1 : Int) else if t = j then q else 0) * rowUpdate B a j q t r =
          (B a r - q * B j r) + q * B j r := by
        calc _ = ∑ t : Fin k, ((if t = a then B a r - q * B j r else 0) +
                (if t = j then q * B j r else 0)) :=
              Finset.sum_congr rfl fun t _ => by
                by_cases h1 : t = a
                · subst h1; simp [rowUpdate, hij]
                · by_cases h2 : t = j
                  · subst h2; simp [rowUpdate, h1]
                  · simp [h1, h2]
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      rw [hsum]; ring
    · refine ⟨fun t => if t = a then 1 else 0, fun r => ?_⟩
      rw [Finset.sum_eq_single a]
      · simp [rowUpdate, ha]
      · intro t _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim

theorem det_rowSwap {k : Nat} (B : Fin k → Fin k → Int) {i j : Fin k} (hij : i ≠ j) :
    (Matrix.of (rowSwap B i j)).det = -(Matrix.of B).det := by
  have heq : Matrix.of (rowSwap B i j) = (Matrix.of B).submatrix (Equiv.swap i j) id := rfl
  rw [heq, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

theorem det_sq_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    (Matrix.of (rowSwap B i j)).det ^ 2 = (Matrix.of B).det ^ 2 := by
  by_cases hij : i = j
  · subst hij
    have : rowSwap B i i = B := by funext a r; simp [rowSwap]
    rw [this]
  · rw [det_rowSwap B hij]; ring

theorem det_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Fin k} (hij : i ≠ j) (q : Int) :
    (Matrix.of (rowUpdate B i j q)).det = (Matrix.of B).det := by
  have heq : Matrix.of (rowUpdate B i j q) =
      (Matrix.of B).updateRow i (Matrix.of B i + (-q) • Matrix.of B j) := by
    ext a r
    by_cases ha : a = i
    · subst ha; simp [rowUpdate, sub_eq_add_neg]
    · simp [rowUpdate, ha]
  rw [heq, Matrix.det_updateRow_add_smul_self _ hij]

theorem gramMat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (a b : Fin k) :
    gramMat (rowSwap B i j) a b = gramMat B (Equiv.swap i j a) (Equiv.swap i j b) := by
  simp [gramMat, rowSwap]

theorem bD_rowSwap_adj_ne {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    {m : Nat} (hm : m ≤ k) (hne : m ≠ i) :
    bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) m = bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  by_cases hlt : m < i
  · congr 1; ext a b
    have h1 : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h4 : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [gramMat_rowSwap, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · have hgt : i < m := by omega
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hgt⟩
    have hsub : (Matrix.of fun a b : Fin m =>
        gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ := by
      ext a b
      simp only [Matrix.of_apply, Matrix.submatrix_apply, gramMat_rowSwap]
      have hmap : ∀ x : Fin m, Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨x.val, by omega⟩ =
          ⟨(σ x).val, by omega⟩ := by
        intro x
        by_cases h1 : x = ⟨i - 1, by omega⟩
        · subst h1; simp [σ, Equiv.swap_apply_left]
        · by_cases h2 : x = ⟨i, hgt⟩
          · subst h2; simp [σ, Equiv.swap_apply_right]
          · have hx1 : (⟨x.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h =>
              h1 (Fin.ext (congrArg (fun z : Fin k => z.val) h))
            have hx2 : (⟨x.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h =>
              h2 (Fin.ext (congrArg (fun z : Fin k => z.val) h))
            simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      rw [hmap a, hmap b]
    have hdet_eq : ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ).det =
        (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det := by
      have hsplit : (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix σ σ =
          ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).submatrix id σ).submatrix σ id := rfl
      rw [hsplit, Matrix.det_permute, Matrix.det_permute']
      have hne' : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨i, hgt⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hs : (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) = 1 := by
        rw [Equiv.Perm.sign_swap hne']; norm_num
      change (Equiv.Perm.sign σ : Int) * ((Equiv.Perm.sign σ : Int) * _) = _
      rw [← mul_assoc, hs, one_mul]
    rw [hsub, hdet_eq]

theorem bD_rowSwap_adj_eq {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : 1 ≤ i) (hik : i < k) :
    bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i = minorB (gramMat B) (i - 1) i i := by
  simp only [bD, minorB, (show i ≤ k by omega), (show i - 1 ≤ k by omega), hik, and_self, dite_true]
  let e : Fin i ≃ Fin (i - 1 + 1) := finCongr (by omega)
  rw [← Matrix.det_reindex_self e]
  congr 1; ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, borderSub, gramMat_rowSwap]
  have hmap : ∀ x : Fin (i - 1 + 1),
      Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨(e.symm x).val, by omega⟩ =
        if h : x.val < i - 1 then ⟨x.val, by omega⟩ else ⟨i, hik⟩ := by
    intro x
    have hv : (e.symm x).val = x.val := rfl
    by_cases hlt : x.val < i - 1
    · have h1 : (⟨(e.symm x).val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp [hv] at this; omega
      have h2 : (⟨(e.symm x).val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
        have := congrArg Fin.val h; simp [hv] at this; omega
      rw [dif_pos hlt, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact Fin.ext hv
    · have heq : (⟨(e.symm x).val, by omega⟩ : Fin k) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by simp [hv]; omega)
      rw [dif_neg hlt, heq, Equiv.swap_apply_left]
  rw [hmap a, hmap b]

theorem bD_rowUpdate_eq {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) {m : Nat} (hm : m ≤ k) :
    bD (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) m = bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  by_cases hle : m ≤ i
  · congr 1; ext a b
    have ha : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hb : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [gramMat, Matrix.of_apply, rowUpdate, ha, hb, ite_false]
  · have hlt : i < m := by omega
    let M : Matrix (Fin m) (Fin k) Int := Matrix.of fun a r => B ⟨a.val, by omega⟩ r
    let M' : Matrix (Fin m) (Fin k) Int := Matrix.of fun a r =>
      rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q ⟨a.val, by omega⟩ r
    let U : Matrix (Fin m) (Fin m) Int := Matrix.of fun a b =>
      if a = b then 1 else if a.val = i ∧ b.val = j then -q else 0
    have hMM : M' = U * M := by
      ext a r
      simp only [M', M, U, Matrix.mul_apply, Matrix.of_apply, rowUpdate]
      by_cases ha : a.val = i
      · have hfa : (⟨a.val, by omega⟩ : Fin k) = ⟨i, hik⟩ := Fin.ext ha
        rw [if_pos hfa]
        calc B ⟨i, hik⟩ r - q * B ⟨j, by omega⟩ r
            = ∑ b : Fin m, ((if b = a then B ⟨i, hik⟩ r else 0) +
                (if b = ⟨j, by omega⟩ then (-q) * B ⟨j, by omega⟩ r else 0)) := by
              rw [Finset.sum_add_distrib]; simp; ring
          _ = ∑ b : Fin m, (if a = b then 1 else if a.val = i ∧ b.val = j then -q else 0) *
                B ⟨b.val, by omega⟩ r :=
              Finset.sum_congr rfl fun b _ => by
                by_cases h1 : b = a
                · subst h1
                  have hne_bj : b ≠ ⟨j, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hfa, hne_bj]
                · by_cases h2 : b = ⟨j, by omega⟩
                  · subst h2; simp [h1, Ne.symm h1, ha]
                  · have hne2 : b.val ≠ j := fun h => h2 (Fin.ext h)
                    simp [h1, Ne.symm h1, h2, hne2]
      · have hfa : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => ha (congrArg Fin.val h)
        rw [if_neg hfa]
        symm
        calc _ = ∑ b : Fin m, (if a = b then B ⟨a.val, by omega⟩ r else 0) :=
              Finset.sum_congr rfl fun b _ => by
                by_cases h1 : a = b
                · subst h1; simp
                · simp [h1, ha]
          _ = B ⟨a.val, by omega⟩ r := by simp
    have hG' : (Matrix.of fun a b : Fin m =>
        gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        U * (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) * U.transpose := by
      have h1 : (Matrix.of fun a b : Fin m =>
          gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          M' * M'.transpose := by ext a b; simp [gramMat, M', Matrix.mul_apply]
      have h2 : (Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
          M * M.transpose := by ext a b; simp [gramMat, M, Matrix.mul_apply]
      rw [h1, h2, hMM, Matrix.transpose_mul]
      simp [Matrix.mul_assoc]
    have hUdet : U.det = 1 := by
      have heq : U = (1 : Matrix (Fin m) (Fin m) Int).updateRow ⟨i, hlt⟩
          ((1 : Matrix (Fin m) (Fin m) Int) ⟨i, hlt⟩ + (-q) • (1 : Matrix (Fin m) (Fin m) Int) ⟨j, by omega⟩) := by
        ext a b
        by_cases ha : a = ⟨i, hlt⟩
        · subst ha
          have hne_ij : (⟨i, hlt⟩ : Fin m) ≠ ⟨j, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [U, Matrix.updateRow_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply, Matrix.of_apply, true_and]
          by_cases hb : b = ⟨j, by omega⟩
          · subst hb; simp [hne_ij]
          · have hbv : b.val ≠ j := fun h => hb (Fin.ext h)
            by_cases hbi : b = ⟨i, hlt⟩
            · subst hbi; simp [hb, hbv, hne_ij, Matrix.one_apply]
              intro h; omega
            · simp [hb, hbv, hbi, Ne.symm hbi, Matrix.one_apply]
              intro h; exact (hbv (congrArg Fin.val h).symm).elim
        · have hav : a.val ≠ i := fun h => ha (Fin.ext h)
          simp [U, Matrix.updateRow_ne ha, Matrix.one_apply, hav]
      have hne_ij : (⟨i, hlt⟩ : Fin m) ≠ ⟨j, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [heq, Matrix.det_updateRow_add_smul_self _ hne_ij, Matrix.det_one]
    rw [hG', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet]
    ring

theorem lllPhi_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) :
    0 < lllPhi (gramMat B) :=
  Finset.prod_pos fun m hm => bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)

theorem lllPhi_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) :
    lllPhi (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) = lllPhi (gramMat B) :=
  Finset.prod_congr rfl fun m hm => bD_rowUpdate_eq B hji hik q (by have := (Finset.mem_Ico.mp hm).2; omega)

/-- Exact Lovász swap inequality: when `delta_den * d_{i+1} * d_{i-1} < delta_num * d_i^2 - delta_den * M[i][i-1]^2`,
swapping `(i-1, i)` strictly shrinks `bD G i` by factor `< delta_num / delta_den`! -/
theorem lll_swap_decreases_bD {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2) :
    (delta_den : Int) * bD (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) i <
      (delta_num : Int) * bD (gramMat B) i := by
  let G := gramMat B
  have hsym : G.IsSymm := Matrix.IsSymm.ext fun a b => by
    simp [G, gramMat, mul_comm]
  have hd_i_pos : 0 < bD G i := bD_gram_pos B hdet (by omega)
  have hd_im1_pos : 0 < bD G (i - 1) := bD_gram_pos B hdet (by omega)
  have hstep := bareiss_step G (m := i - 1) (i := i) (j := i) (by omega) hik hik hd_im1_pos.ne'
  rw [show i - 1 + 1 = i by omega, minorB_diag G hik, minorB_symm G hsym (i - 1) (i - 1) i] at hstep
  rw [bD_rowSwap_adj_eq B hi hik]
  -- hstep : bD G (i-1) * bD G (i+1) = bD G i * minorB G (i-1) i i - minorB G (i-1) i (i-1)^2
  nlinarith

theorem lll_swap_decreases_phi {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2) :
    (delta_den : Int) * lllPhi (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) <
      (delta_num : Int) * lllPhi (gramMat B) := by
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hmem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi, hik⟩
  have hrest_eq : ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B') m =
      ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m :=
    Finset.prod_congr rfl fun m hm => by
      have ⟨hne, hI⟩ := Finset.mem_erase.mp hm
      exact bD_rowSwap_adj_ne B hi hik (by have := (Finset.mem_Ico.mp hI).2; omega) hne
  have hrest_pos : 0 < ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m :=
    Finset.prod_pos fun m hm =>
      bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm).2).2; omega)
  have h1 : lllPhi (gramMat B') =
      bD (gramMat B') i * ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m := by
    rw [lllPhi, ← Finset.mul_prod_erase _ _ hmem, hrest_eq]
  have h2 : lllPhi (gramMat B) =
      bD (gramMat B) i * ∏ m ∈ (Finset.Ico 1 k).erase i, bD (gramMat B) m := by
    rw [lllPhi, ← Finset.mul_prod_erase _ _ hmem]
  rw [h1, h2]
  have hlt := lll_swap_decreases_bD B hdet hi hik hden hfail
  nlinarith

/-- Gram-Schmidt vectors over `ℚ` defined by strong recursion on `j : Nat`. -/
noncomputable def gsDot {k : Nat} (u v : Fin k → ℚ) : ℚ := ∑ r : Fin k, u r * v r

noncomputable def bStar {k : Nat} (B : Fin k → Fin k → Int) : (j : Nat) → j < k → Fin k → ℚ
  | j, hj => fun r =>
    (B ⟨j, hj⟩ r : ℚ) -
      ∑ l : Fin j,
        let bl := bStar B l.val (by omega)
        (gsDot (fun c => (B ⟨j, hj⟩ c : ℚ)) bl / gsDot bl bl) * bl r
termination_by j _ => j

noncomputable def gsMuQ {k : Nat} (B : Fin k → Fin k → Int) (i j : Nat) (hi : i < k) (hj : j < k) : ℚ :=
  gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B j hj) / gsDot (bStar B j hj) (bStar B j hj)

noncomputable def gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) (hj : j < k) : ℚ :=
  gsDot (bStar B j hj) (bStar B j hj)

theorem gsDot_comm {k : Nat} (u v : Fin k → ℚ) : gsDot u v = gsDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gsDot_sub_left {k : Nat} (u v w : Fin k → ℚ) :
    gsDot (fun r => u r - v r) w = gsDot u w - gsDot v w := by
  simp only [gsDot, sub_mul, Finset.sum_sub_distrib]

theorem gsDot_sum_left {k : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℚ) (w : Fin k → ℚ) :
    gsDot (fun r => ∑ i ∈ s, f i r) w = ∑ i ∈ s, gsDot (f i) w := by
  simp only [gsDot, Finset.sum_mul]
  exact Finset.sum_comm

theorem gsDot_smul_left {k : Nat} (c : ℚ) (u v : Fin k → ℚ) :
    gsDot (fun r => c * u r) v = c * gsDot u v := by
  simp only [gsDot, mul_assoc, Finset.mul_sum]

theorem gsDot_self_nonneg {k : Nat} (u : Fin k → ℚ) : 0 ≤ gsDot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem gsDot_self_pos_of_ne {k : Nat} {u : Fin k → ℚ} (hu : u ≠ 0) : 0 < gsDot u u := by
  by_contra hle; push Not at hle
  have h0 : ∀ r : Fin k, u r * u r = 0 := fun r =>
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (u c)).mp
      (le_antisymm hle (gsDot_self_nonneg u)) r (Finset.mem_univ r)
  exact hu (funext fun r => mul_self_eq_zero.mp (h0 r))

/-- Linear independence of `B`'s rows over `ℚ` when `det B ≠ 0`. -/
theorem rows_lin_indep {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (c : Fin k → ℚ) (hc : ∀ r : Fin k, ∑ i : Fin k, c i * (B i r : ℚ) = 0) : c = 0 := by
  have hdetQ : (Matrix.of fun i j => (B i j : ℚ)).det ≠ 0 := by
    have : (Matrix.of fun i j => (B i j : ℚ)).det = ((Matrix.of B).det : ℚ) := by
      rw [Int.cast_det]; congr 1
    rw [this]; exact_mod_cast hdet
  have hmul : (Matrix.of fun i j => (B i j : ℚ)).transpose.mulVec c = 0 := funext fun r => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
    simpa [mul_comm] using hc r
  have hadj := congrArg ((Matrix.of fun i j => (B i j : ℚ)).transpose.adjugate.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.det_transpose] at hadj
  exact funext fun i => (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdetQ

/-- `bStar` is in the span of rows `0..j` with leading coefficient `1`, orthogonal to `0..j-1`,
and strictly nonzero when `det B ≠ 0`. -/
theorem bStar_props {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0) :
    ∀ (j : Nat) (hj : j < k),
      (∀ (l : Nat) (hl : l < j), gsDot (bStar B j hj) (bStar B l (by omega)) = 0) ∧
      0 < gsSqQ B j hj ∧
      (∃ c : Fin k → ℚ, c ⟨j, hj⟩ = 1 ∧ (∀ i : Fin k, j < i.val → c i = 0) ∧
        ∀ r : Fin k, bStar B j hj r = ∑ i : Fin k, c i * (B i r : ℚ)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hcoeff : ∃ c : Fin k → ℚ, c ⟨j, hj⟩ = 1 ∧ (∀ i : Fin k, j < i.val → c i = 0) ∧
        ∀ r : Fin k, bStar B j hj r = ∑ i : Fin k, c i * (B i r : ℚ) := by
      choose cl hcl1 hcl0 hcl using fun l : Fin j => (ih l.val l.isLt (by omega)).2.2
      refine ⟨fun i => (if i = ⟨j, hj⟩ then 1 else 0) -
          ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i, ?_, ?_, ?_⟩
      · have hs : ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l ⟨j, hj⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hcl0 l ⟨j, hj⟩ l.isLt]; ring
        simp [hs]
      · intro i hi
        have hne : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hs : ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hcl0 l i (by omega)]; ring
        simp [hne, hs]
      · intro r
        rw [bStar]
        have hsub : ∑ i : Fin k,
            ((if i = ⟨j, hj⟩ then (1 : ℚ) else 0) -
              ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * cl l i) * (B i r : ℚ) =
            (B ⟨j, hj⟩ r : ℚ) - ∑ l : Fin j, gsMuQ B j l.val hj (by omega) *
              ∑ i : Fin k, cl l i * (B i r : ℚ) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro i _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsub]
        exact congrArg ((B ⟨j, hj⟩ r : ℚ) - ·) (Finset.sum_congr rfl fun l _ => by
          rw [← hcl l r]; rfl)
    have hpos : 0 < gsSqQ B j hj := by
      obtain ⟨c, hcj, _, hc⟩ := hcoeff
      apply gsDot_self_pos_of_ne
      intro hz
      have h0 := rows_lin_indep B hdet c (fun r => by rw [← hc r]; exact congrFun hz r)
      have := congrFun h0 ⟨j, hj⟩
      rw [hcj] at this; norm_num at this
    have horth : ∀ (l : Nat) (hl : l < j), gsDot (bStar B j hj) (bStar B l (by omega)) = 0 := by
      intro l hl
      rw [show bStar B j hj = fun r => (B ⟨j, hj⟩ r : ℚ) -
          ∑ t : Fin j, gsMuQ B j t.val hj (by omega) * bStar B t.val (by omega) r from by
            funext r; rw [bStar]; rfl]
      rw [gsDot_sub_left, gsDot_sum_left]
      have hsum : ∑ t : Fin j,
          gsDot (fun r => gsMuQ B j t.val hj (by omega) * bStar B t.val (by omega) r)
            (bStar B l (by omega)) =
          gsDot (fun r => (B ⟨j, hj⟩ r : ℚ)) (bStar B l (by omega)) := by
        rw [Finset.sum_eq_single ⟨l, hl⟩]
        · rw [gsDot_smul_left, gsMuQ]
          have hpos_l : gsDot (bStar B l (by omega)) (bStar B l (by omega)) ≠ 0 :=
            (ih l hl (by omega)).2.1.ne'
          field_simp
        · intro t _ hne
          rw [gsDot_smul_left]
          have htv : t.val ≠ l := fun h => hne (Fin.ext h)
          by_cases hlt : t.val < l
          · rw [gsDot_comm, (ih l hl (by omega)).1 t.val hlt, mul_zero]
          · rw [(ih t.val t.isLt (by omega)).1 l (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, sub_self]
    exact ⟨horth, hpos, hcoeff⟩

/-- Exact row expansion in the Gram-Schmidt basis:
`B i r = bStar i r + ∑_{l < i} gsMuQ i l * bStar l r`. -/
theorem row_eq_bStar_sum {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : i < k) (r : Fin k) :
    (B ⟨i, hi⟩ r : ℚ) =
      bStar B i hi r + ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
  rw [bStar]; simp [gsMuQ]

/-- Exact quadratic form decomposition:
`qform (gramMat B) x = ∑ j, gsSqQ B j * (x j + ∑_{t > j} x t * gsMuQ B t j)^2`. -/
theorem qform_eq_sum_gs {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) :
    (qform (gramMat B) x : ℚ) =
      ∑ j : Fin k, gsSqQ B j.val j.isLt *
        ((x j : ℚ) + ∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) ^ 2 := by
  have hq : (qform (gramMat B) x : ℚ) =
      gsDot (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ))
            (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) := by
    simp only [qform, gramMat, Matrix.of_apply, gsDot, Int.cast_sum, Int.cast_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, (x i : ℚ) * (∑ r : Fin k, (B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ)
        = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (x i : ℚ) * ((B i r : ℚ) * (B j r : ℚ)) * (x j : ℚ) :=
          Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) * (∑ j : Fin k, (x j : ℚ) * (B j r : ℚ)) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  let y : Fin k → ℚ := fun j =>
    (x j : ℚ) + ∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt
  have hvec : ∀ r : Fin k, ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ) =
      ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
    intro r
    calc ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)
        = ∑ i : Fin k, (x i : ℚ) * (bStar B i.val i.isLt r +
            ∑ l : Fin i.val, gsMuQ B i.val l.val i.isLt (by omega) * bStar B l.val (by omega) r) :=
          Finset.sum_congr rfl fun i _ => by rw [← row_eq_bStar_sum B i.isLt r]
      _ = (∑ i : Fin k, (x i : ℚ) * bStar B i.val i.isLt r) +
          ∑ i : Fin k, ∑ j : Fin k,
            if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          have hf : ∑ j : Fin k, (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
              bStar B j.val j.isLt r else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r := by
            calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                    (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
                      bStar B j.val j.isLt r else 0) :=
                  (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                    have hnot : ¬(j < i) := fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
                    rw [if_neg hnot]).symm
              _ = _ := Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [hf]
          refine Finset.sum_nbij (fun l : Fin i.val => (⟨l.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
          · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro l _; ring
      _ = (∑ j : Fin k, (x j : ℚ) * bStar B j.val j.isLt r) +
          ∑ j : Fin k, (∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) *
            bStar B j.val j.isLt r := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          symm
          calc _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt * bStar B j.val j.isLt r := by
                congr 1; ext t; simp [Finset.mem_Ioi]
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (if j < t then (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt *
                    bStar B j.val j.isLt r else 0) :=
                Finset.sum_congr rfl fun t ht => by
                  rw [if_pos (Finset.mem_filter.mp ht).2]
            _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => by
                have hnot : ¬(j < t) := fun hlt => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
                rw [if_neg hnot]
      _ = ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
  rw [hq]
  simp_rw [hvec]
  rw [gsDot_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gsDot_comm, gsDot_sum_left, Finset.sum_eq_single j]
  · rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left, gsSqQ]; ring
  · intro t _ hne
    rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left]
    have htv : t.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hlt : t.val < j.val
    · rw [(bStar_props B hdet j.val j.isLt).1 t.val hlt, mul_zero, mul_zero]
    · rw [gsDot_comm, (bStar_props B hdet t.val t.isLt).1 j.val (by omega), mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact bordered-minor bridge: `minorB G m i j` equals `bD G m * gsDot (proj_{>=m} B_i) (proj_{>=m} B_j)`!
In particular:
- `bD G m = ∏_{l < m} gsSqQ B l`
- `minorB G j t j = bD G (j+1) * gsMuQ B t j` for `j ≤ t < k`. -/
theorem borderSub_det_gs {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m i j : Nat} (hm : m ≤ k) (hi : i < k) (hj : j < k) (hmi : m ≤ i) (hmj : m ≤ j) :
    (minorB (gramMat B) m i j : ℚ) =
      (∏ l : Fin m, gsSqQ B l.val (by omega)) *
        gsDot (fun r => (B ⟨i, hi⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r)
              (fun r => (B ⟨j, hj⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) := by
  simp only [minorB, hm, hi, hj, and_self, dite_true]
  -- Factor borderSub = L * M^T where L (rows) and R (cols) express rows in orthogonal bStar[0..m-1] + remainder
  let idxR : Fin (m + 1) → Fin k := fun a => if h : a.val < m then ⟨a.val, by omega⟩ else ⟨i, hi⟩
  let idxC : Fin (m + 1) → Fin k := fun b => if h : b.val < m then ⟨b.val, by omega⟩ else ⟨j, hj⟩
  let pi : Fin k → ℚ := fun r => (B ⟨i, hi⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r
  let pj : Fin k → ℚ := fun r => (B ⟨j, hj⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a c =>
    if a.val = c.val then 1
    else if c.val < m then
      if ha : a.val < m then
        if c.val < a.val then gsMuQ B a.val c.val (by omega) (by omega) else 0
      else gsMuQ B i c.val hi (by omega)
    else 0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun b c =>
    if b.val = c.val then 1
    else if c.val < m then
      if hb : b.val < m then
        if c.val < b.val then gsMuQ B b.val c.val (by omega) (by omega) else 0
      else gsMuQ B j c.val hj (by omega)
    else 0
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a b =>
    if a.val = b.val then
      if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj
    else 0
  have hpi_orth : ∀ l : Fin m, gsDot pi (bStar B l.val (by omega)) = 0 := by
    intro l
    rw [gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (bStar_props B hdet l.val (by omega)).2.1.ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, (bStar_props B hdet l.val (by omega)).1 t.val hlt, mul_zero]
      · rw [(bStar_props B hdet t.val (by omega)).1 l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpj_orth : ∀ l : Fin m, gsDot (bStar B l.val (by omega)) pj = 0 := by
    intro l; rw [gsDot_comm, gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (bStar_props B hdet l.val (by omega)).2.1.ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, (bStar_props B hdet l.val (by omega)).1 t.val hlt, mul_zero]
      · rw [(bStar_props B hdet t.val (by omega)).1 l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let uvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pi
  let vvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pj
  have hLrow : ∀ a r, (B (idxR a) r : ℚ) = ∑ c : Fin (m + 1), L a c * uvec c r := by
    intro a r
    by_cases ha : a.val < m
    · simp only [idxR, ha, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = bStar B a.val (by omega) r := by
        simp [L, uvec, ha]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val),
            gsMuQ B a.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val), L a c * uvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : a.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [L, uvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : a.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < a.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hnotlt, zero_mul]
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin a.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < a.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · have ha_eq : a.val = m := by omega
      simp only [idxR, ha, dite_false]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = pi r := by simp [L, uvec, ha]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : a.val ≠ l.val := by omega
          simp [L, uvec, ha, hne, l.isLt]
      rw [hsum]; simp only [pi]; ring
  have hRrow : ∀ b r, (B (idxC b) r : ℚ) = ∑ c : Fin (m + 1), R b c * vvec c r := by
    intro b r
    by_cases hb : b.val < m
    · simp only [idxC, hb, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = bStar B b.val (by omega) r := by simp [R, vvec, hb]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val),
            gsMuQ B b.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val), R b c * vvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : b.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [R, vvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : b.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < b.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hnotlt, zero_mul]
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin b.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < b.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · simp only [idxC, hb, dite_false]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = pj r := by simp [R, vvec, hb]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : b.val ≠ l.val := by omega
          simp [R, vvec, hb, hne, l.isLt]
      rw [hsum]; simp only [pj]; ring
  have hfac : (Matrix.of fun a b : Fin (m + 1) =>
      ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)) = L * D * R.transpose := by
    ext a b
    have hD_dot : ∀ c d : Fin (m + 1), gsDot (uvec c) (vvec d) = D c d := by
      intro c d
      by_cases hcd : c.val = d.val
      · have he : c = d := Fin.ext hcd; subst he
        by_cases hcm : c.val < m
        · simp [uvec, vvec, D, hcm, gsSqQ]
        · simp [uvec, vvec, D, hcm]
      · simp only [D, Matrix.of_apply, hcd, ite_false]
        by_cases hcm : c.val < m <;> by_cases hdm : d.val < m
        · simp only [uvec, vvec, hcm, hdm, dite_true]
          by_cases hlt : c.val < d.val
          · rw [gsDot_comm]; exact (bStar_props B hdet d.val (by omega)).1 c.val hlt
          · exact (bStar_props B hdet c.val (by omega)).1 d.val (by omega)
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpj_orth ⟨c.val, hcm⟩
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpi_orth ⟨d.val, hdm⟩
        · omega
    simp only [borderSub, Matrix.of_apply, gramMat, Int.cast_sum, Int.cast_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    change gsDot (fun r => (B (idxR a) r : ℚ)) (fun r => (B (idxC b) r : ℚ)) = _
    simp_rw [hLrow a, hRrow b]
    rw [gsDot_sum_left]
    calc ∑ c : Fin (m + 1), gsDot (fun r => L a c * uvec c r) (fun r => ∑ d : Fin (m + 1), R b d * vvec d r)
        = ∑ c : Fin (m + 1), ∑ d : Fin (m + 1), L a c * D c d * R b d := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [gsDot_smul_left, gsDot_comm, gsDot_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [gsDot_smul_left, gsDot_comm, hD_dot c d]; ring
      _ = ∑ d : Fin (m + 1), (∑ c : Fin (m + 1), L a c * D c d) * R b d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.sum_mul ..).symm
  have hL_tri : L.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, L, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hR_tri : R.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hLdet : L.det = 1 := by
    rw [← Matrix.det_transpose L, Matrix.det_of_upperTriangular hL_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, L]
  have hRdet : R.det = 1 := by
    rw [← Matrix.det_transpose R, Matrix.det_of_upperTriangular hR_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, R]
  have hDdet : D.det = (∏ l : Fin m, gsSqQ B l.val (by omega)) * gsDot pi pj := by
    have hD_eq : D = Matrix.diagonal (fun a : Fin (m + 1) =>
        if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj) := by
      ext a b; by_cases h : a = b <;> simp [D, Matrix.diagonal, h, Fin.ext_iff]
    rw [hD_eq, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hcast : ((borderSub (gramMat B) m i j hm hi hj).det : ℚ) =
      (Matrix.of fun a b : Fin (m + 1) => ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)).det := by
    rw [Int.cast_det]; congr 1
  rw [hcast, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, hRdet, hDdet]
  ring

theorem bD_eq_prod_gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m : Nat} (hm : m ≤ k) :
    (bD (gramMat B) m : ℚ) = ∏ l : Fin m, gsSqQ B l.val (by omega) := by
  cases m with
  | zero => simp [bD]
  | succ m' =>
    have h1 := borderSub_det_gs B hdet (m := m') (i := m') (j := m') (by omega) (by omega) (by omega) le_rfl le_rfl
    rw [minorB_diag (gramMat B) (by omega)] at h1
    have hpi : (fun r => (B ⟨m', by omega⟩ r : ℚ) -
        ∑ l : Fin m', gsMuQ B m' l.val (by omega) (by omega) * bStar B l.val (by omega) r) =
        bStar B m' (by omega) := by
      funext r; rw [bStar]; rfl
    rw [hpi] at h1
    rw [h1, Fin.prod_univ_castSucc]
    rfl

theorem minorB_eq_bD_mul_gsMuQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {t j : Nat} (hj : j < k) (ht : t < k) (hjt : j ≤ t) :
    (minorB (gramMat B) j t j : ℚ) = (bD (gramMat B) (j + 1) : ℚ) * gsMuQ B t j ht hj := by
  have h1 := borderSub_det_gs B hdet (m := j) (i := t) (j := j) (by omega) ht hj hjt le_rfl
  have hpj : (fun r => (B ⟨j, hj⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) =
      bStar B j hj := by funext r; rw [bStar]; rfl
  rw [hpj] at h1
  have hdot : gsDot (fun r => (B ⟨t, ht⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
      (bStar B j hj) = gsDot (fun r => (B ⟨t, ht⟩ r : ℚ)) (bStar B j hj) := by
    rw [gsDot_sub_left, gsDot_sum_left]
    have hz : ∑ l : Fin j, gsDot (fun r => gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
        (bStar B j hj) = 0 := Finset.sum_eq_zero fun l _ => by
      rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet j hj).1 l.val l.isLt, mul_zero]
    rw [hz, sub_zero]
  rw [hdot] at h1
  rw [h1, bD_eq_prod_gsSqQ B hdet (by omega), Fin.prod_univ_castSucc]
  have hne : gsSqQ B j hj ≠ 0 := (bStar_props B hdet j hj).2.1.ne'
  simp only [Fin.val_castSucc, Fin.val_last]
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (bStar_props B hdet l.val (by omega)).2.1).ne'
  simp only [gsMuQ, gsSqQ] at hne ⊢
  rw [mul_assoc, mul_div_cancel₀ _ hne]

theorem gsSqQ_eq_bD_div {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {j : Nat} (hj : j < k) :
    gsSqQ B j hj = (bD (gramMat B) (j + 1) : ℚ) / (bD (gramMat B) j : ℚ) := by
  have hpos : (bD (gramMat B) j : ℚ) ≠ 0 := by
    exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (bStar_props B hdet l.val (by omega)).2.1).ne'
  rw [bD_eq_prod_gsSqQ B hdet (m := j + 1) (by omega),
      bD_eq_prod_gsSqQ B hdet (m := j) (by omega), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [mul_div_cancel_left₀ _ hprod_ne]

/-- Lovász chain: under `(delta_num / delta_den)`-LLL with `delta_num / delta_den > 1/4`,
`gsSqQ B i ≤ alpha^(j - i) * gsSqQ B j` for all `i ≤ j < k`, where `alpha = 4*delta_den / (4*delta_num - delta_den)`. -/
theorem lll_lovasz_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num)
    (hred : 2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
      (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))) :
    gsSqQ B (i - 1) (by omega) ≤
      ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) * gsSqQ B i hik := by
  let G := gramMat B
  have hd_i : 0 < (bD G i : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_im1 : 0 < (bD G (i - 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hdenQ : (0 : ℚ) < delta_den := by exact_mod_cast hden
  have hdiff : (0 : ℚ) < 4 * delta_num - delta_den := by
    have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
    linarith
  have _ := hdenQ
  have hmu_bd : (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤ (bD G i : ℚ) ^ 2 / 4 := by
    have habs : (2 : ℚ) * |(minorB G (i - 1) i (i - 1) : ℚ)| ≤ (bD G i : ℚ) := by exact_mod_cast hred
    have : ((2 : ℚ) * |(minorB G (i - 1) i (i - 1) : ℚ)|) ^ 2 ≤ (bD G i : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) habs 2
    rw [mul_pow, sq_abs] at this; linarith
  have hlovQ : (delta_num : ℚ) * (bD G i : ℚ) ^ 2 -
      (delta_den : ℚ) * (minorB G (i - 1) i (i - 1) : ℚ) ^ 2 ≤
      (delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) := by exact_mod_cast hlov
  have hmain : (4 * delta_num - delta_den : ℚ) * (bD G i : ℚ) ^ 2 ≤
      (4 * delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) := by nlinarith
  rw [gsSqQ_eq_bD_div B hdet (by omega), gsSqQ_eq_bD_div B hdet hik, show i - 1 + 1 = i by omega]
  rw [div_le_iff₀ hd_im1]
  have hmul : (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ) * ((bD G (i + 1) : ℚ) / (bD G i : ℚ)) *
      (bD G (i - 1) : ℚ) =
      (4 * delta_den : ℚ) * ((bD G (i + 1) : ℚ) * (bD G (i - 1) : ℚ)) /
        ((4 * delta_num - delta_den : ℚ) * (bD G i : ℚ)) := by field_simp
  rw [hmul, le_div_iff₀ (mul_pos hdiff hd_i)]
  linarith

theorem lll_lovasz_chain {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {delta_num delta_den : Nat} (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num)
    (hred : ∀ (i : Nat) (_hi : 1 ≤ i) (hik : i < k),
      2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : ∀ (i : Nat) (hi : 1 ≤ i) (hik : i < k),
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
          (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
        (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)))
    {i j : Nat} (hij : i ≤ j) (hjk : j < k) :
    gsSqQ B i (by omega) ≤
      ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j - i) * gsSqQ B j hjk := by
  have hα_nn : (0 : ℚ) ≤ (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ) := by
    apply div_nonneg (by positivity)
    have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
    linarith
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ j' ih =>
    by_cases he : i = j' + 1
    · subst he; simp
    · have h1 := ih (by omega) (by omega)
      have h2 := lll_lovasz_step B hdet (i := j' + 1) (by omega) hjk hden hdel
        (hred (j' + 1) (by omega) hjk) (hlov (j' + 1) (by omega) hjk)
      have hpow : j' + 1 - i = (j' - i) + 1 := by omega
      rw [hpow, pow_succ]
      calc gsSqQ B i (by omega)
          ≤ ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j' - i) * gsSqQ B j' (by omega) := h1
        _ ≤ ((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ (j' - i) *
              (((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) * gsSqQ B (j' + 1) hjk) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hα_nn _)
        _ = _ := by ring

/-- Exact lower bound on `gsSqQ B j` for an LLL-reduced prefix `0..j`:
`1 ≤ alpha^(j*(j+1)/2) * (gsSqQ B j)^(j+1)`. -/
theorem lll_bstar_sq_lower {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {delta_num delta_den j : Nat} (hj : j < k)
    (hden : 0 < delta_den) (hdel : delta_den < 4 * delta_num) (hle : delta_num ≤ delta_den)
    (hred : ∀ (i : Nat) (hi : 1 ≤ i) (hij : i ≤ j),
      2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : ∀ (i : Nat) (hi : 1 ≤ i) (hij : i ≤ j),
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
          (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
        (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))) :
    (1 : ℚ) ≤
      (((4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)) ^ j * gsSqQ B j hj) ^ (j + 1) := by
  let α : ℚ := (4 * delta_den : ℚ) / (4 * delta_num - delta_den : ℚ)
  have hα_ge1 : (1 : ℚ) ≤ α := by
    have hd : (0 : ℚ) < 4 * delta_num - delta_den := by
      have : (delta_den : ℚ) < 4 * delta_num := by exact_mod_cast hdel
      linarith
    rw [le_div_iff₀ hd]
    have : (delta_num : ℚ) ≤ delta_den := by exact_mod_cast hle
    linarith
  have hd_ge1 : (1 : ℚ) ≤ (bD (gramMat B) (j + 1) : ℚ) := by
    have := bD_gram_pos B hdet (by omega : j + 1 ≤ k)
    exact_mod_cast this
  rw [bD_eq_prod_gsSqQ B hdet (by omega)] at hd_ge1
  have hchain : ∀ l : Fin (j + 1), gsSqQ B l.val (by omega) ≤ α ^ j * gsSqQ B j hj := by
    intro l
    have hwalk : ∀ (d : Nat) (hd : l.val + d ≤ j),
        gsSqQ B l.val (by omega) ≤ α ^ d * gsSqQ B (l.val + d) (by omega) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hd'
        have h1 := ih (by omega)
        have h2 := lll_lovasz_step B hdet (i := l.val + d' + 1) (by omega) (by omega) hden hdel
          (hred _ (by omega) (by omega)) (hlov _ (by omega) (by omega))
        have heq_idx : gsSqQ B (l.val + d' + 1 - 1) (by omega) = gsSqQ B (l.val + d') (by omega) := rfl
        rw [heq_idx] at h2
        rw [pow_succ]
        calc gsSqQ B l.val (by omega)
            ≤ α ^ d' * gsSqQ B (l.val + d') (by omega) := h1
          _ ≤ α ^ d' * (α * gsSqQ B (l.val + d' + 1) (by omega)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
          _ = α ^ d' * α * gsSqQ B (l.val + (d' + 1)) (by omega) := by ring_nf
    have hw := hwalk (j - l.val) (by omega)
    have heq_j : gsSqQ B (l.val + (j - l.val)) (by omega) = gsSqQ B j hj := by congr 1; omega
    rw [heq_j] at hw
    have hle_pow : α ^ (j - l.val) ≤ α ^ j := pow_le_pow_right₀ hα_ge1 (by omega)
    exact hw.trans (mul_le_mul_of_nonneg_right hle_pow (bStar_props B hdet j hj).2.1.le)
  have hprod_le : ∀ s : Finset (Fin (j + 1)),
      ∏ l ∈ s, gsSqQ B l.val (by omega) ≤ (α ^ j * gsSqQ B j hj) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hchain a) ih (Finset.prod_nonneg fun l _ => (bStar_props B hdet l.val (by omega)).2.1.le)
        (mul_nonneg (pow_nonneg (by linarith) _) (bStar_props B hdet j hj).2.1.le)
  calc (1 : ℚ) ≤ ∏ l : Fin (j + 1), gsSqQ B l.val (by omega) := hd_ge1
    _ ≤ (α ^ j * gsSqQ B j hj) ^ (Finset.univ : Finset (Fin (j + 1))).card := hprod_le Finset.univ
    _ = (α ^ j * gsSqQ B j hj) ^ (j + 1) := by simp

end HermiteSVP.Gen
