import Submission.Bareiss
import Challenge

/-!
# Dedicated `k ≤ 4` Exact-Integer LLL Specification, Invariants, and Termination

Proves exact column-operation identities (`colSub`, `colSwap`), `max_j ‖b*_j‖²` monotonicity,
`‖b_j‖² < 2^37` norm invariance, potential decay (`≤ 521` swaps, `≤ 1045` iterations),
and `(3/4, 1/2)`-LLL reducedness.
-/

namespace HermiteSVP.Dim4

open scoped Matrix

/-! ## Rounding Division -/

def roundDiv (a b : Int) : Int :=
  if 0 ≤ a then (2 * a + b) / (2 * b)
  else -((2 * (-a) + b) / (2 * b))

theorem roundDiv_spec {a b : Int} (hb : 0 < b) :
    |2 * (a - roundDiv a b * b)| ≤ b := by
  unfold roundDiv
  split_ifs with ha
  · have h2b : 0 < 2 * b := by omega
    have hq := Int.emod_add_mul_ediv (2 * a + b) (2 * b)
    have hlo := Int.emod_nonneg (2 * a + b) (by omega : 2 * b ≠ 0)
    have hhi := Int.emod_lt_of_pos (2 * a + b) h2b
    rw [abs_le]; constructor <;> linarith
  · have h2b : 0 < 2 * b := by omega
    have hq := Int.emod_add_mul_ediv (2 * (-a) + b) (2 * b)
    have hlo := Int.emod_nonneg (2 * (-a) + b) (by omega : 2 * b ≠ 0)
    have hhi := Int.emod_lt_of_pos (2 * (-a) + b) h2b
    rw [abs_le]; constructor <;> linarith

theorem roundDiv_abs_le {a b : Int} (hb : 0 < b) :
    |roundDiv a b| * b ≤ |a| + b := by
  have h := roundDiv_spec (a := a) hb
  rw [abs_le] at h
  rcases le_total 0 (roundDiv a b) with hq | hq
  · rw [abs_of_nonneg hq]; linarith [le_abs_self a]
  · rw [abs_of_nonpos hq]; linarith [neg_le_abs a]

/-! ## Elementary Unimodular Column Operations -/

def colSub (B : Mat4) (m j : Fin 4) (q : Int) : Mat4 :=
  fun c r => if c = m then B m r - q * B j r else B c r

def colSwap (B : Mat4) (i j : Fin 4) : Mat4 :=
  fun c r => if c = i then B j r else if c = j then B i r else B c r

def ColumnsInLattice {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) (B : Mat4) : Prop :=
  ∀ c : Fin k, InLattice basis (fun r : Fin k => B ⟨c.val, by omega⟩ ⟨r.val, by omega⟩)

theorem columnsInLattice_embed {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) :
    ColumnsInLattice hk basis (embedBasis hk basis) := by
  intro c
  refine ⟨fun j => if j = c then 1 else 0, fun r => ?_⟩
  simp [embedBasis, c.isLt, r.isLt, mul_ite]

theorem columnsInLattice_colSub {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int)
    (B : Mat4) (hL : ColumnsInLattice hk basis B) (m j : Fin 4) (hm : m.val < k) (hj : j.val < k)
    (q : Int) :
    ColumnsInLattice hk basis (colSub B m j q) := by
  intro c
  by_cases hcm : (⟨c.val, by omega⟩ : Fin 4) = m
  · obtain ⟨cm, hcm_eq⟩ := hL ⟨m.val, hm⟩
    obtain ⟨cj, hcj_eq⟩ := hL ⟨j.val, hj⟩
    refine ⟨fun t => cm t - q * cj t, fun r => ?_⟩
    simp only [colSub, hcm, ↓reduceIte]
    have hm_r := hcm_eq r
    have hj_r := hcj_eq r
    simp only [Fin.eta] at hm_r hj_r
    rw [hm_r, hj_r]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ q, ← Finset.mul_sum]
  · simpa [colSub, hcm] using hL c

theorem columnsInLattice_colSwap {k : Nat} (hk : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int)
    (B : Mat4) (hL : ColumnsInLattice hk basis B) (i j : Fin 4) (hi : i.val < k) (hj : j.val < k) :
    ColumnsInLattice hk basis (colSwap B i j) := by
  intro c
  by_cases hci : (⟨c.val, by omega⟩ : Fin 4) = i
  · simpa [colSwap, hci] using hL ⟨j.val, hj⟩
  · by_cases hcj : (⟨c.val, by omega⟩ : Fin 4) = j
    · have hne : j ≠ i := fun h => hci (hcj.trans h)
      simpa [colSwap, hci, hcj, hne] using hL ⟨i.val, hi⟩
    · simpa [colSwap, hci, hcj] using hL c

theorem rowPadded_colSub {k : Nat} (B : Mat4) (hpad : RowPadded k B) (m j : Fin 4)
    (hj : j.val < k) (q : Int) : RowPadded k (colSub B m j q) := by
  intro c r hc hr
  unfold colSub
  split_ifs with hcm
  · rw [hpad m r (hcm ▸ hc) hr, hpad j r hj hr]; ring
  · exact hpad c r hc hr

theorem rowPadded_colSwap {k : Nat} (B : Mat4) (hpad : RowPadded k B) (i j : Fin 4)
    (hi : i.val < k) (hj : j.val < k) : RowPadded k (colSwap B i j) := by
  intro c r hc hr
  unfold colSwap
  split_ifs
  · exact hpad j r hj hr
  · exact hpad i r hi hr
  · exact hpad c r hc hr

theorem det_colSub {k : Nat} (hk : k ≤ 4) (B : Mat4) (m j : Fin 4)
    (hm : m.val < k) (hj : j.val < k) (hne : j ≠ m) (q : Int) :
    (extractBasis hk (colSub B m j q)).det = (extractBasis hk B).det := by
  let M := extractBasis hk B
  have hne' : (⟨m.val, hm⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
    intro h; apply hne; exact Fin.ext (by simpa using (congrArg Fin.val h).symm)
  let colM : Fin k → Int := fun r => M r ⟨m.val, hm⟩
  let colJ : Fin k → Int := fun r => M r ⟨j.val, hj⟩
  have hupd : extractBasis hk (colSub B m j q) = M.updateCol ⟨m.val, hm⟩ (colM + (-q) • colJ) := by
    ext r c
    by_cases hc : c = ⟨m.val, hm⟩
    · subst hc
      simp only [extractBasis, colSub, Matrix.of_apply, Matrix.updateCol_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, colM, colJ, M]
      have : (⟨m.val, by omega⟩ : Fin 4) = m := Fin.ext rfl
      simp only [this, ↓reduceIte]; ring
    · have hc4 : (⟨c.val, by omega⟩ : Fin 4) ≠ m := by
        intro h; apply hc; exact Fin.ext (by simpa using congrArg Fin.val h)
      simp only [extractBasis, colSub, Matrix.of_apply, Matrix.updateCol_ne hc, hc4, ↓reduceIte, M]
  have hzero : (M.updateCol ⟨m.val, hm⟩ colJ).det = 0 :=
    Matrix.det_zero_of_column_eq hne' (fun r => by simp [Matrix.updateCol_self, Matrix.updateCol_ne hne'.symm, colJ])
  rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hzero, mul_zero, add_zero]
  congr 1
  ext r c
  by_cases hc : c = ⟨m.val, hm⟩
  · subst hc; simp [Matrix.updateCol_self, colM, M]
  · simp [Matrix.updateCol_ne hc, M]

theorem det_colSwap {k : Nat} (hk : k ≤ 4) (B : Mat4) (i j : Fin 4)
    (hi : i.val < k) (hj : j.val < k) (hne : i ≠ j) :
    (extractBasis hk (colSwap B i j)).det = -(extractBasis hk B).det := by
  let M := extractBasis hk B
  let i' : Fin k := ⟨i.val, hi⟩
  let j' : Fin k := ⟨j.val, hj⟩
  have hne' : i' ≠ j' := by intro h; apply hne; exact Fin.ext (by simpa [i', j'] using congrArg Fin.val h)
  have hswap : extractBasis hk (colSwap B i j) = M.submatrix id (Equiv.swap i' j') := by
    ext r c
    simp only [extractBasis, colSwap, Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
    by_cases hci : c = i'
    · subst hci
      have h4 : (⟨i'.val, by omega⟩ : Fin 4) = i := Fin.ext rfl
      simp [h4, Equiv.swap_apply_left, j']
    · by_cases hcj : c = j'
      · subst hcj
        have h4j : (⟨j'.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
        simp [h4j, Equiv.swap_apply_right, i', hne.symm]
      · have h4i : (⟨c.val, by omega⟩ : Fin 4) ≠ i := by intro h; exact hci (Fin.ext (by simpa [i'] using congrArg Fin.val h))
        have h4j : (⟨c.val, by omega⟩ : Fin 4) ≠ j := by intro h; exact hcj (Fin.ext (by simpa [j'] using congrArg Fin.val h))
        simp [h4i, h4j, Equiv.swap_apply_of_ne_of_ne hci hcj]
  rw [hswap, Matrix.det_permute', Equiv.Perm.sign_swap hne']
  simp [M]

/-! ## Exact Effect of `colSub` and `colSwap` on `barD` and `barNu` -/

theorem gram_colSub_self (B : Mat4) (m j : Fin 4) (q : Int) :
    gram (colSub B m j q) m m = gram B m m - 2 * q * gram B m j + q * q * gram B j j := by
  unfold gram dot4 colSub; simp; ring

theorem gram_colSub_left (B : Mat4) (m j t : Fin 4) (ht : t ≠ m) (q : Int) :
    gram (colSub B m j q) m t = gram B m t - q * gram B j t := by
  unfold gram dot4 colSub; simp [ht]; ring

theorem gram_colSub_right (B : Mat4) (m j t : Fin 4) (ht : t ≠ m) (q : Int) :
    gram (colSub B m j q) t m = gram B t m - q * gram B t j := by
  rw [gram_symm, gram_colSub_left B m j t ht q, gram_symm B m t, gram_symm B j t]

theorem gram_colSub_other (B : Mat4) (m j a b : Fin 4) (ha : a ≠ m) (hb : b ≠ m) (q : Int) :
    gram (colSub B m j q) a b = gram B a b := by
  unfold gram dot4 colSub; simp [ha, hb]

/-- Helper for finite case splits on `Fin 4` without introducing `(fun i => i)` wrappers. -/
private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x := fun x => by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

private theorem fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ x : Fin 5, P x := fun x => by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

theorem barD_colSub (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int) (p : Fin 5) :
    barD (colSub B m j q) p = barD B p := by
  revert p
  apply fin5_cases
  · rfl
  · have hm0 : (0 : Fin 4) ≠ m := by intro h; subst h; omega
    exact gram_colSub_other B m j 0 0 hm0 hm0 q
  · revert j m
    refine fin4_cases ?_ ?_ ?_ ?_ <;> intro j hjm
    · omega
    · revert j hjm; refine fin4_cases ?_ (fun h => by omega) (fun h => by omega) (fun h => by omega)
      intro _; unfold barD barD2 barU1
      rw [gram_colSub_other B 1 0 0 0 (by decide) (by decide),
          gram_colSub_self B 1 0, gram_colSub_left B 1 0 0 (by decide)]
      have := gram_symm B 1 0; ring
    · unfold barD barD2 barU1
      rw [gram_colSub_other B 2 j 0 0 (by decide) (by decide),
          gram_colSub_other B 2 j 1 1 (by decide) (by decide),
          gram_colSub_other B 2 j 1 0 (by decide) (by decide)]
    · unfold barD barD2 barU1
      rw [gram_colSub_other B 3 j 0 0 (by decide) (by decide),
          gram_colSub_other B 3 j 1 1 (by decide) (by decide),
          gram_colSub_other B 3 j 1 0 (by decide) (by decide)]
  · revert j m
    refine fin4_cases ?_ ?_ ?_ ?_ <;> intro j hjm
    · omega
    · revert j hjm; refine fin4_cases ?_ (fun h => by omega) (fun h => by omega) (fun h => by omega)
      intro _; unfold barD barD3 barU2
      rw [gram_colSub_other B 1 0 0 0 (by decide) (by decide),
          gram_colSub_self B 1 0, gram_colSub_other B 1 0 2 2 (by decide) (by decide),
          gram_colSub_right B 1 0 2 (by decide), gram_colSub_other B 1 0 2 0 (by decide) (by decide),
          gram_colSub_left B 1 0 0 (by decide)]
      have h10 := gram_symm B 1 0; have h20 := gram_symm B 2 0; ring
    · revert j hjm; refine fin4_cases ?_ ?_ (fun h => by omega) (fun h => by omega)
      · intro _; unfold barD barD3 barU2
        rw [gram_colSub_other B 2 0 0 0 (by decide) (by decide),
            gram_colSub_other B 2 0 1 1 (by decide) (by decide),
            gram_colSub_self B 2 0, gram_colSub_left B 2 0 1 (by decide),
            gram_colSub_left B 2 0 0 (by decide), gram_colSub_other B 2 0 1 0 (by decide) (by decide)]
        have h01 := gram_symm B 0 1; have h02 := gram_symm B 0 2; have h12 := gram_symm B 1 2
        rw [h01]; ring
      · intro _; unfold barD barD3 barU2
        rw [gram_colSub_other B 2 1 0 0 (by decide) (by decide),
            gram_colSub_other B 2 1 1 1 (by decide) (by decide),
            gram_colSub_self B 2 1, gram_colSub_left B 2 1 1 (by decide),
            gram_colSub_left B 2 1 0 (by decide), gram_colSub_other B 2 1 1 0 (by decide) (by decide)]
        have h01 := gram_symm B 0 1; have h02 := gram_symm B 0 2; have h12 := gram_symm B 1 2
        ring
    · unfold barD barD3 barU2
      rw [gram_colSub_other B 3 j 0 0 (by decide) (by decide),
          gram_colSub_other B 3 j 1 1 (by decide) (by decide),
          gram_colSub_other B 3 j 2 2 (by decide) (by decide),
          gram_colSub_other B 3 j 2 1 (by decide) (by decide),
          gram_colSub_other B 3 j 2 0 (by decide) (by decide),
          gram_colSub_other B 3 j 1 0 (by decide) (by decide)]
  · have h4a := barD_eq_det_sq (k := 4) (by decide) (by decide) (colSub B m j q) (fun _ _ _ hr => by omega)
    have h4b := barD_eq_det_sq (k := 4) (by decide) (by decide) B (fun _ _ _ hr => by omega)
    have hne : j ≠ m := by intro h; subst h; omega
    have hdet := det_colSub (k := 4) (by decide) B m j m.isLt j.isLt hne q
    change barD (colSub B m j q) ⟨4, by decide⟩ = barD B ⟨4, by decide⟩
    rw [h4a, h4b, hdet]

theorem barNu_colSub_eq (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int) :
    barNu (colSub B m j q) m j = barNu B m j - q * barD B ⟨j.val + 1, by omega⟩ := by
  revert j m
  refine fin4_cases ?_ ?_ ?_ ?_
  · intro j hjm; omega
  · refine fin4_cases ?_ (fun h => by omega) (fun h => by omega) (fun h => by omega)
    intro _; change gram (colSub B 1 0 q) 1 0 = gram B 1 0 - q * gram B 0 0
    rw [gram_colSub_left B 1 0 0 (by decide)]
  · refine fin4_cases ?_ ?_ (fun h => by omega) (fun h => by omega)
    · intro _; change gram (colSub B 2 0 q) 2 0 = gram B 2 0 - q * gram B 0 0
      rw [gram_colSub_left B 2 0 0 (by decide)]
    · intro _; change barU1 (colSub B 2 1 q) 2 1 = barU1 B 2 1 - q * barD2 B
      unfold barD2 barU1
      rw [gram_colSub_other B 2 1 0 0 (by decide) (by decide),
          gram_colSub_left B 2 1 1 (by decide), gram_colSub_left B 2 1 0 (by decide),
          gram_colSub_other B 2 1 1 0 (by decide) (by decide)]; ring
  · refine fin4_cases ?_ ?_ ?_ (fun h => by omega)
    · intro _; change gram (colSub B 3 0 q) 3 0 = gram B 3 0 - q * gram B 0 0
      rw [gram_colSub_left B 3 0 0 (by decide)]
    · intro _; change barU1 (colSub B 3 1 q) 3 1 = barU1 B 3 1 - q * barD2 B
      unfold barD2 barU1
      rw [gram_colSub_other B 3 1 0 0 (by decide) (by decide),
          gram_colSub_left B 3 1 1 (by decide), gram_colSub_left B 3 1 0 (by decide),
          gram_colSub_other B 3 1 1 0 (by decide) (by decide)]; ring
    · intro _; change barU2 (colSub B 3 2 q) 3 2 = barU2 B 3 2 - q * barD3 B
      unfold barD3 barU2
      rw [gram_colSub_other B 3 2 0 0 (by decide) (by decide),
          gram_colSub_other B 3 2 1 1 (by decide) (by decide),
          gram_colSub_left B 3 2 2 (by decide), gram_colSub_left B 3 2 1 (by decide),
          gram_colSub_other B 3 2 2 1 (by decide) (by decide),
          gram_colSub_left B 3 2 0 (by decide), gram_colSub_other B 3 2 2 0 (by decide) (by decide),
          gram_colSub_other B 3 2 1 0 (by decide) (by decide)]; ring

theorem barNu_colSub_lt (B : Mat4) (m j l : Fin 4) (hlj : l.val < j.val) (hjm : j.val < m.val) (q : Int) :
    barNu (colSub B m j q) m l = barNu B m l - q * barNu B j l := by
  revert l j m
  refine fin4_cases ?_ ?_ ?_ ?_
  · intro j l _ hjm; omega
  · intro j l hlj hjm; omega
  · refine fin4_cases ?_ ?_ (fun _ _ h => by omega) (fun _ _ h => by omega)
    · intro l hlj _; omega
    · refine fin4_cases ?_ (fun h _ => by omega) (fun h _ => by omega) (fun h _ => by omega)
      intro _ _; change gram (colSub B 2 1 q) 2 0 = gram B 2 0 - q * gram B 1 0
      rw [gram_colSub_left B 2 1 0 (by decide)]
  · refine fin4_cases ?_ ?_ ?_ (fun _ _ h => by omega)
    · intro l hlj _; omega
    · refine fin4_cases ?_ (fun h _ => by omega) (fun h _ => by omega) (fun h _ => by omega)
      intro _ _; change gram (colSub B 3 1 q) 3 0 = gram B 3 0 - q * gram B 1 0
      rw [gram_colSub_left B 3 1 0 (by decide)]
    · refine fin4_cases ?_ ?_ (fun h _ => by omega) (fun h _ => by omega)
      · intro _ _; change gram (colSub B 3 2 q) 3 0 = gram B 3 0 - q * gram B 2 0
        rw [gram_colSub_left B 3 2 0 (by decide)]
      · intro _ _; change barU1 (colSub B 3 2 q) 3 1 = barU1 B 3 1 - q * barU1 B 2 1
        unfold barU1
        rw [gram_colSub_other B 3 2 0 0 (by decide) (by decide),
            gram_colSub_left B 3 2 1 (by decide), gram_colSub_left B 3 2 0 (by decide),
            gram_colSub_other B 3 2 1 0 (by decide) (by decide)]; ring

theorem barNu_colSub_gt (B : Mat4) (m j l : Fin 4) (hjl : j.val < l.val) (hlm : l.val < m.val) (q : Int) :
    barNu (colSub B m j q) m l = barNu B m l := by
  revert l j m
  refine fin4_cases ?_ ?_ ?_ ?_
  · intro j l _ hlm; omega
  · intro j l hjl hlm; omega
  · refine fin4_cases ?_ (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)
    refine fin4_cases (fun h _ => by omega) ?_ (fun _ h => by omega) (fun _ h => by omega)
    intro _ _; change barU1 (colSub B 2 0 q) 2 1 = barU1 B 2 1
    unfold barU1
    rw [gram_colSub_other B 2 0 0 0 (by decide) (by decide),
        gram_colSub_left B 2 0 1 (by decide), gram_colSub_left B 2 0 0 (by decide),
        gram_colSub_other B 2 0 1 0 (by decide) (by decide)]
    have h01 := gram_symm B 0 1; rw [h01]; ring
  · refine fin4_cases ?_ ?_ (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)
    · refine fin4_cases (fun h _ => by omega) ?_ ?_ (fun _ h => by omega)
      · intro _ _; change barU1 (colSub B 3 0 q) 3 1 = barU1 B 3 1
        unfold barU1
        rw [gram_colSub_other B 3 0 0 0 (by decide) (by decide),
            gram_colSub_left B 3 0 1 (by decide), gram_colSub_left B 3 0 0 (by decide),
            gram_colSub_other B 3 0 1 0 (by decide) (by decide)]
        have h01 := gram_symm B 0 1; rw [h01]; ring
      · intro _ _; change barU2 (colSub B 3 0 q) 3 2 = barU2 B 3 2
        unfold barU2
        rw [gram_colSub_other B 3 0 0 0 (by decide) (by decide),
            gram_colSub_other B 3 0 1 1 (by decide) (by decide),
            gram_colSub_left B 3 0 2 (by decide), gram_colSub_left B 3 0 1 (by decide),
            gram_colSub_other B 3 0 2 1 (by decide) (by decide),
            gram_colSub_left B 3 0 0 (by decide), gram_colSub_other B 3 0 2 0 (by decide) (by decide),
            gram_colSub_other B 3 0 1 0 (by decide) (by decide)]
        have h01 := gram_symm B 0 1; have h02 := gram_symm B 0 2; rw [h01, h02]; ring
    · refine fin4_cases (fun h _ => by omega) (fun h _ => by omega) ?_ (fun _ h => by omega)
      intro _ _; change barU2 (colSub B 3 1 q) 3 2 = barU2 B 3 2
      unfold barU2
      rw [gram_colSub_other B 3 1 0 0 (by decide) (by decide),
          gram_colSub_other B 3 1 1 1 (by decide) (by decide),
          gram_colSub_left B 3 1 2 (by decide), gram_colSub_left B 3 1 1 (by decide),
          gram_colSub_other B 3 1 2 1 (by decide) (by decide),
          gram_colSub_left B 3 1 0 (by decide), gram_colSub_other B 3 1 2 0 (by decide) (by decide),
          gram_colSub_other B 3 1 1 0 (by decide) (by decide)]
      have h12 := gram_symm B 1 2; rw [h12]; ring

theorem barNu_colSub_prefix (B : Mat4) (m j t l : Fin 4) (ht : t.val < m.val) (hl : l.val < t.val) (q : Int) :
    barNu (colSub B m j q) t l = barNu B t l := by
  revert l t m
  refine fin4_cases ?_ ?_ ?_ ?_
  · intro t l ht _; omega
  · intro t l ht hl; omega
  · refine fin4_cases (fun _ _ hl => by omega) ?_ (fun _ ht _ => by omega) (fun _ ht _ => by omega)
    refine fin4_cases ?_ (fun _ hl => by omega) (fun _ hl => by omega) (fun _ hl => by omega)
    intro _ _; change gram (colSub B 2 j q) 1 0 = gram B 1 0
    exact gram_colSub_other B 2 j 1 0 (by decide) (by decide) q
  · refine fin4_cases (fun _ _ hl => by omega) ?_ ?_ (fun _ ht _ => by omega)
    · refine fin4_cases ?_ (fun _ hl => by omega) (fun _ hl => by omega) (fun _ hl => by omega)
      intro _ _; change gram (colSub B 3 j q) 1 0 = gram B 1 0
      exact gram_colSub_other B 3 j 1 0 (by decide) (by decide) q
    · refine fin4_cases ?_ ?_ (fun _ hl => by omega) (fun _ hl => by omega)
      · intro _ _; change gram (colSub B 3 j q) 2 0 = gram B 2 0
        exact gram_colSub_other B 3 j 2 0 (by decide) (by decide) q
      · intro _ _; change barU1 (colSub B 3 j q) 2 1 = barU1 B 2 1
        unfold barU1
        rw [gram_colSub_other B 3 j 0 0 (by decide) (by decide),
            gram_colSub_other B 3 j 2 1 (by decide) (by decide),
            gram_colSub_other B 3 j 2 0 (by decide) (by decide),
            gram_colSub_other B 3 j 1 0 (by decide) (by decide)]

theorem barD_colSwap_ne (B : Mat4) (m : Fin 4) (hm : 1 ≤ m.val) (p : Fin 5) (hpm : p.val ≠ m.val) :
    barD (colSwap B ⟨m.val - 1, by omega⟩ m) p = barD B p := by
  revert p m
  refine fin4_cases ?_ ?_ ?_ ?_
  · intro hm; omega
  · intro _ p hpm; revert p hpm
    refine fin5_cases (fun _ => rfl) (fun h => by omega) ?_ ?_ ?_
    · intro _; unfold barD barD2 barU1 gram dot4 colSwap; simp; ring
    · intro _; unfold barD barD3 barU2 gram dot4 colSwap; simp; ring
    · intro _
      have h4a := barD_eq_det_sq (k := 4) (by decide) (by decide) (colSwap B 0 1) (fun _ _ _ hr => by omega)
      have h4b := barD_eq_det_sq (k := 4) (by decide) (by decide) B (fun _ _ _ hr => by omega)
      have hdet := det_colSwap (k := 4) (by decide) B 0 1 (by decide) (by decide) (by decide)
      change barD (colSwap B 0 1) ⟨4, by decide⟩ = barD B ⟨4, by decide⟩
      rw [h4a, h4b, hdet]; ring
  · intro _ p hpm; revert p hpm
    refine fin5_cases (fun _ => rfl) ?_ (fun h => by omega) ?_ ?_
    · intro _; unfold barD barD1 gram dot4 colSwap; simp
    · intro _; unfold barD barD3 barU2 gram dot4 colSwap; simp; ring
    · intro _
      have h4a := barD_eq_det_sq (k := 4) (by decide) (by decide) (colSwap B 1 2) (fun _ _ _ hr => by omega)
      have h4b := barD_eq_det_sq (k := 4) (by decide) (by decide) B (fun _ _ _ hr => by omega)
      have hdet := det_colSwap (k := 4) (by decide) B 1 2 (by decide) (by decide) (by decide)
      change barD (colSwap B 1 2) ⟨4, by decide⟩ = barD B ⟨4, by decide⟩
      rw [h4a, h4b, hdet]; ring
  · intro _ p hpm; revert p hpm
    refine fin5_cases (fun _ => rfl) ?_ ?_ (fun h => by omega) ?_
    · intro _; unfold barD barD1 gram dot4 colSwap; simp
    · intro _; unfold barD barD2 barU1 gram dot4 colSwap; simp
    · intro _
      have h4a := barD_eq_det_sq (k := 4) (by decide) (by decide) (colSwap B 2 3) (fun _ _ _ hr => by omega)
      have h4b := barD_eq_det_sq (k := 4) (by decide) (by decide) B (fun _ _ _ hr => by omega)
      have hdet := det_colSwap (k := 4) (by decide) B 2 3 (by decide) (by decide) (by decide)
      change barD (colSwap B 2 3) ⟨4, by decide⟩ = barD B ⟨4, by decide⟩
      rw [h4a, h4b, hdet]; ring

theorem barD_colSwap_at (B : Mat4) (m : Fin 4) (hm : 1 ≤ m.val) :
    barD B ⟨m.val, by omega⟩ * barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩ =
      barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ + barNu B m ⟨m.val - 1, by omega⟩ ^ 2 := by
  revert m
  refine fin4_cases (fun h => by omega) ?_ ?_ ?_
  · intro _; change barD1 B * barD1 (colSwap B 0 1) = 1 * barD2 B + gram B 1 0 ^ 2
    unfold barD1 barD2 barU1 gram dot4 colSwap; simp; ring
  · intro _; change barD2 B * barD2 (colSwap B 1 2) = barD1 B * barD3 B + barU1 B 2 1 ^ 2
    have h := bareiss_p1_id B 2 2
    have hswap : barD2 (colSwap B 1 2) = barU1 B 2 2 := by unfold barD2 barU1 gram dot4 colSwap; simp
    rw [hswap]; unfold barD3 at *; linarith [h]
  · intro _; change barD3 B * barD3 (colSwap B 2 3) = barD2 B * gramDet4 B + barU2 B 3 2 ^ 2
    have h := bareiss_p2_id B
    have hswap : barD3 (colSwap B 2 3) = barU2 B 3 3 := by unfold barD3 barU2 gram dot4 colSwap; simp
    rw [hswap]; linarith [h]

theorem barNu_colSwap_prefix (B : Mat4) (m : Fin 4) (hm : 1 ≤ m.val)
    (t l : Fin 4) (ht : t.val < m.val - 1) (hl : l.val < t.val) :
    barNu (colSwap B ⟨m.val - 1, by omega⟩ m) t l = barNu B t l := by
  revert l t m
  refine fin4_cases (fun h => by omega) (fun _ _ _ ht hl => by omega) (fun _ _ _ ht hl => by omega) ?_
  intro _
  refine fin4_cases (fun _ _ hl => by omega) ?_ (fun _ ht _ => by omega) (fun _ ht _ => by omega)
  refine fin4_cases ?_ (fun _ hl => by omega) (fun _ hl => by omega) (fun _ hl => by omega)
  intro _ _; change gram (colSwap B 2 3) 1 0 = gram B 1 0
  unfold gram dot4 colSwap; simp

/-! ## Norm Invariance: `max_j ‖b*_j‖²` Never Increases -/

def GsoBounded (k : Nat) (M0 : Int) (B : Mat4) : Prop :=
  ∀ j : Fin 4, j.val < k → barD B ⟨j.val + 1, by omega⟩ ≤ M0 * barD B ⟨j.val, by omega⟩

theorem gsoBounded_init {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4) (hpad : RowPadded k B)
    (hdet : (extractBasis hk4 B).det ≠ 0) (M0 : Int) (hM : ∀ j : Fin 4, j.val < k → normSq4 (B j) ≤ M0) :
    GsoBounded k M0 B := by
  have hdpos := barD_pos hk1 hk4 B hpad hdet
  intro j
  revert j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hj
  · change normSq4 (B 0) ≤ M0 * 1; linarith [hM 0 hj]
  · change barD2 B ≤ M0 * barD1 B
    have h1 := barU1_diag_bounds B 1
    have hM1 := hM 1 hj
    have hd1 : 0 < barD1 B := hdpos 1 (by omega)
    have hd1_eq : barD1 B = normSq4 (B 0) := rfl
    have hd2_eq : barD2 B = barU1 B 1 1 := rfl
    rw [hd2_eq, hd1_eq]
    nlinarith [h1.2, hM1, normSq4_nonneg (B 0)]
  · change barD3 B ≤ M0 * barD2 B
    have hd1 := hdpos 1 (by omega); have hd2 := hdpos 2 (by omega)
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
    have h2n := bstar2_normSq B hd1R hd2R
    have hpyth : normSq4R (bstar2 B) ≤ normSq4R (toVec4R (B 2)) := by
      have h10 := dot_bstar1_bstar0 B hd1R
      have h20 := dot_bstar2_bstar0 B hd1R hd2R
      have h21 := dot_bstar2_bstar1 B hd1R hd2R
      have hb2 : ∀ r, toVec4R (B 2) r = bstar2 B r
          + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
          + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar2; ring
      have heq : normSq4R (toVec4R (B 2)) =
          normSq4R (bstar2 B)
          + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
          + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
          + 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
          + 2 * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
          + 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
        unfold normSq4R dot4R; simp only [hb2]; ring
      rw [heq, h21, h20, h10]
      nlinarith [sq_nonneg ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)),
        sq_nonneg ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)),
        normSq4R_nonneg (bstar1 B), normSq4R_nonneg (bstar0 B)]
    rw [h2n, ← normSq4_cast] at hpyth
    have hd2R_pos : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
    have hleR : (barD3 B : ℝ) ≤ (normSq4 (B 2) : ℝ) * (barD2 B : ℝ) := (div_le_iff₀ hd2R_pos).mp hpyth
    have hleI : barD3 B ≤ normSq4 (B 2) * barD2 B := by exact_mod_cast hleR
    have hd2_pos : 0 < barD2 B := hd2
    nlinarith [hleI, hM 2 hj, hd2_pos]
  · change gramDet4 B ≤ M0 * barD3 B
    have hd1 := hdpos 1 (by omega); have hd2 := hdpos 2 (by omega); have hd3 := hdpos 3 (by omega)
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
    have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3.ne'
    have h3n := bstar3_normSq B hd1R hd2R hd3R
    have hpyth : normSq4R (bstar3 B) ≤ normSq4R (toVec4R (B 3)) := by
      have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
      have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
      have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
      have h10 := dot_bstar1_bstar0 B hd1R
      have h20 := dot_bstar2_bstar0 B hd1R hd2R
      have h21 := dot_bstar2_bstar1 B hd1R hd2R
      have hb3 : ∀ r, toVec4R (B 3) r = bstar3 B r
          + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * bstar2 B r
          + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
          + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar3; ring
      have heq : normSq4R (toVec4R (B 3)) =
          normSq4R (bstar3 B)
          + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
          + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
          + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar3 B) (bstar2 B)
          + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar3 B) (bstar1 B)
          + 2 * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar3 B) (bstar0 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
          + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
        unfold normSq4R dot4R; simp only [hb3]; ring
      rw [heq, h32, h31, h30, h21, h20, h10]
      nlinarith [sq_nonneg ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)),
        sq_nonneg ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)),
        sq_nonneg ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)),
        normSq4R_nonneg (bstar2 B), normSq4R_nonneg (bstar1 B), normSq4R_nonneg (bstar0 B)]
    rw [h3n, ← normSq4_cast] at hpyth
    have hd3R_pos : (0 : ℝ) < barD3 B := by exact_mod_cast hd3
    have hleR : (gramDet4 B : ℝ) ≤ (normSq4 (B 3) : ℝ) * (barD3 B : ℝ) := (div_le_iff₀ hd3R_pos).mp hpyth
    have hleI : gramDet4 B ≤ normSq4 (B 3) * barD3 B := by exact_mod_cast hleR
    have hd3_pos : 0 < barD3 B := hd3
    nlinarith [hleI, hM 3 hj, hd3_pos]

theorem gsoBounded_colSwap {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M0 : Int) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k M0 B) (m : Fin 4) (hm1 : 1 ≤ m.val) (hmk : m.val < k)
    (hdec : barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩ < barD B ⟨m.val, by omega⟩) :
    GsoBounded k M0 (colSwap B ⟨m.val - 1, by omega⟩ m) := by
  let B' := colSwap B ⟨m.val - 1, by omega⟩ m
  have hdpos := barD_pos hk1 hk4 B hpad hdet
  have hpad' := rowPadded_colSwap B hpad ⟨m.val - 1, by omega⟩ m (by dsimp; omega) hmk
  have hdet' : (extractBasis hk4 B').det ≠ 0 := by
    rw [det_colSwap hk4 B ⟨m.val - 1, by omega⟩ m (by dsimp; omega) hmk
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  have hdpos' := barD_pos hk1 hk4 B' hpad' hdet'
  intro j hj
  by_cases hj1 : j.val + 1 = m.val
  · have hne : barD B' ⟨j.val, by omega⟩ = barD B ⟨j.val, by omega⟩ :=
      barD_colSwap_ne B m hm1 ⟨j.val, by omega⟩ (by dsimp; omega)
    have hsame : (⟨j.val + 1, by omega⟩ : Fin 5) = ⟨m.val, by omega⟩ := Fin.ext hj1
    rw [hne, hsame]
    have hprev := hgso j hj
    rw [hsame] at hprev
    linarith
  · by_cases hj2 : j.val = m.val
    · have hne : barD B' ⟨j.val + 1, by omega⟩ = barD B ⟨j.val + 1, by omega⟩ :=
        barD_colSwap_ne B m hm1 ⟨j.val + 1, by omega⟩ (by dsimp; omega)
      have hsame1 : (⟨j.val, by omega⟩ : Fin 5) = ⟨m.val, by omega⟩ := Fin.ext hj2
      have hsame2 : (⟨j.val + 1, by omega⟩ : Fin 5) = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hne, hsame1, hsame2]
      have hsw := barD_colSwap_at B m hm1
      have hprev := hgso ⟨m.val - 1, by omega⟩ (by dsimp; omega)
      have hdm : 0 < barD B ⟨m.val, by omega⟩ := hdpos ⟨m.val, by omega⟩ (by dsimp; omega)
      have hdm1 : 0 < barD B ⟨m.val - 1, by omega⟩ := hdpos ⟨m.val - 1, by omega⟩ (by dsimp; omega)
      have hsq : 0 ≤ barNu B m ⟨m.val - 1, by omega⟩ ^ 2 := sq_nonneg _
      have hprev' : barD B ⟨m.val, by omega⟩ ≤ M0 * barD B ⟨m.val - 1, by omega⟩ := by
        simpa [show m.val - 1 + 1 = m.val by omega] using hprev
      have hdm'_pos : 0 < barD B' ⟨m.val, by omega⟩ := hdpos' ⟨m.val, by omega⟩ (by dsimp; omega)
      have h1 : barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ ≤
          barD B ⟨m.val, by omega⟩ * barD B' ⟨m.val, by omega⟩ := by
        change barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ ≤
          barD B ⟨m.val, by omega⟩ * barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩
        linarith [hsw, hsq]
      have h2 : barD B ⟨m.val, by omega⟩ * barD B' ⟨m.val, by omega⟩ ≤
          M0 * barD B ⟨m.val - 1, by omega⟩ * barD B' ⟨m.val, by omega⟩ :=
        mul_le_mul_of_nonneg_right hprev' (le_of_lt hdm'_pos)
      nlinarith [h1, h2, hdm1]
    · rw [barD_colSwap_ne B m hm1 ⟨j.val + 1, by omega⟩ (by dsimp; omega),
          barD_colSwap_ne B m hm1 ⟨j.val, by omega⟩ (by dsimp; omega)]
      exact hgso j hj

private theorem sq_div_le_quarter {x d : Int} (hd : 0 < d) (hx : |2 * x| ≤ d) :
    ((x : ℝ) / (d : ℝ)) ^ 2 ≤ 1 / 4 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hxR : |2 * (x : ℝ)| ≤ (d : ℝ) := by exact_mod_cast hx
  have hsq : (2 * (x : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [← sq_abs (2 * (x : ℝ)), ← sq_abs (d : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos hdR]) 2
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hdR)]
  linarith

theorem normSq4_le_of_sizeReduced {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M0 : Int) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k M0 B) (m : Fin 4) (hmk : m.val < k)
    (hsr : ∀ j : Fin 4, j.val < m.val → |2 * barNu B m j| ≤ barD B ⟨j.val + 1, by omega⟩) :
    4 * normSq4 (B m) ≤ (4 + m.val) * M0 := by
  have hdpos := barD_pos hk1 hk4 B hpad hdet
  revert m
  refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hmk hsr
  · have h0 := hgso 0 hmk
    change normSq4 (B 0) ≤ M0 * 1 at h0
    change 4 * normSq4 (B 0) ≤ (4 + 0) * M0; linarith
  · have hd1 := hdpos 1 (by omega)
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have h10 := dot_bstar1_bstar0 B hd1R
    have hn0 := bstar0_normSq B
    have hn1 := bstar1_normSq B hd1R
    have hpyth : normSq4R (toVec4R (B 1)) =
        normSq4R (bstar1 B) + ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) := by
      have hb1 : ∀ r, toVec4R (B 1) r = bstar1 B r + ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r :=
        fun r => by unfold bstar1; ring
      have heq : normSq4R (toVec4R (B 1)) =
          normSq4R (bstar1 B) + ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
          + 2 * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
        unfold normSq4R dot4R; simp only [hb1]; ring
      rw [heq, h10]; ring
    have hmu0 : ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd1 (hsr 0 (by decide))
    have hg0 : normSq4R (bstar0 B) ≤ (M0 : ℝ) := by
      rw [hn0]; have h0 := hgso 0 (by omega); change barD1 B ≤ M0 * 1 at h0; exact_mod_cast (by linarith : barD1 B ≤ M0)
    have hg1 : normSq4R (bstar1 B) ≤ (M0 : ℝ) := by
      rw [hn1, div_le_iff₀ (by exact_mod_cast hd1)]
      have h1 := hgso 1 hmk; change barD2 B ≤ M0 * barD1 B at h1
      exact_mod_cast h1
    have hR : 4 * (normSq4 (B 1) : ℝ) ≤ 5 * (M0 : ℝ) := by
      rw [normSq4_cast, hpyth]; nlinarith [hmu0, hg0, hg1, normSq4R_nonneg (bstar0 B)]
    exact_mod_cast hR
  · have hd1 := hdpos 1 (by omega); have hd2 := hdpos 2 (by omega)
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
    have h10 := dot_bstar1_bstar0 B hd1R
    have h20 := dot_bstar2_bstar0 B hd1R hd2R
    have h21 := dot_bstar2_bstar1 B hd1R hd2R
    have hn0 := bstar0_normSq B
    have hn1 := bstar1_normSq B hd1R
    have hn2 := bstar2_normSq B hd1R hd2R
    have hpyth : normSq4R (toVec4R (B 2)) =
        normSq4R (bstar2 B)
        + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
        + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) := by
      have hb2 : ∀ r, toVec4R (B 2) r = bstar2 B r
          + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
          + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar2; ring
      have heq : normSq4R (toVec4R (B 2)) =
          normSq4R (bstar2 B)
          + ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
          + ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
          + 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
          + 2 * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
          + 2 * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
        unfold normSq4R dot4R; simp only [hb2]; ring
      rw [heq, h21, h20, h10]; ring
    have hmu0 : ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd1 (hsr 0 (by decide))
    have hmu1 : ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd2 (hsr 1 (by decide))
    have hg0 : normSq4R (bstar0 B) ≤ (M0 : ℝ) := by
      rw [hn0]; have h0 := hgso 0 (by omega); change barD1 B ≤ M0 * 1 at h0; exact_mod_cast (by linarith : barD1 B ≤ M0)
    have hg1 : normSq4R (bstar1 B) ≤ (M0 : ℝ) := by
      rw [hn1, div_le_iff₀ (by exact_mod_cast hd1)]
      have h1 := hgso 1 (by omega); change barD2 B ≤ M0 * barD1 B at h1; exact_mod_cast h1
    have hg2 : normSq4R (bstar2 B) ≤ (M0 : ℝ) := by
      rw [hn2, div_le_iff₀ (by exact_mod_cast hd2)]
      have h2 := hgso 2 hmk; change barD3 B ≤ M0 * barD2 B at h2; exact_mod_cast h2
    have hR : 4 * (normSq4 (B 2) : ℝ) ≤ 6 * (M0 : ℝ) := by
      rw [normSq4_cast, hpyth]
      nlinarith [hmu0, hmu1, hg0, hg1, hg2, normSq4R_nonneg (bstar0 B), normSq4R_nonneg (bstar1 B)]
    exact_mod_cast hR
  · have hd1 := hdpos 1 (by omega); have hd2 := hdpos 2 (by omega); have hd3 := hdpos 3 (by omega)
    have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
    have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
    have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3.ne'
    have h10 := dot_bstar1_bstar0 B hd1R
    have h20 := dot_bstar2_bstar0 B hd1R hd2R
    have h21 := dot_bstar2_bstar1 B hd1R hd2R
    have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
    have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
    have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
    have hn0 := bstar0_normSq B
    have hn1 := bstar1_normSq B hd1R
    have hn2 := bstar2_normSq B hd1R hd2R
    have hn3 := bstar3_normSq B hd1R hd2R hd3R
    have hpyth : normSq4R (toVec4R (B 3)) =
        normSq4R (bstar3 B)
        + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
        + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
        + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) := by
      have hb3 : ∀ r, toVec4R (B 3) r = bstar3 B r
          + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * bstar2 B r
          + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
          + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar3; ring
      have heq : normSq4R (toVec4R (B 3)) =
          normSq4R (bstar3 B)
          + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
          + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
          + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar3 B) (bstar2 B)
          + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar3 B) (bstar1 B)
          + 2 * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar3 B) (bstar0 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
          + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
          + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
        unfold normSq4R dot4R; simp only [hb3]; ring
      rw [heq, h32, h31, h30, h21, h20, h10]; ring
    have hmu0 : ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd1 (hsr 0 (by decide))
    have hmu1 : ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd2 (hsr 1 (by decide))
    have hmu2 : ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 ≤ 1 / 4 := sq_div_le_quarter hd3 (hsr 2 (by decide))
    have hg0 : normSq4R (bstar0 B) ≤ (M0 : ℝ) := by
      rw [hn0]; have h0 := hgso 0 (by omega); change barD1 B ≤ M0 * 1 at h0; exact_mod_cast (by linarith : barD1 B ≤ M0)
    have hg1 : normSq4R (bstar1 B) ≤ (M0 : ℝ) := by
      rw [hn1, div_le_iff₀ (by exact_mod_cast hd1)]
      have h1 := hgso 1 (by omega); change barD2 B ≤ M0 * barD1 B at h1; exact_mod_cast h1
    have hg2 : normSq4R (bstar2 B) ≤ (M0 : ℝ) := by
      rw [hn2, div_le_iff₀ (by exact_mod_cast hd2)]
      have h2 := hgso 2 (by omega); change barD3 B ≤ M0 * barD2 B at h2; exact_mod_cast h2
    have hg3 : normSq4R (bstar3 B) ≤ (M0 : ℝ) := by
      rw [hn3, div_le_iff₀ (by exact_mod_cast hd3)]
      have h3 := hgso 3 hmk; change gramDet4 B ≤ M0 * barD3 B at h3; exact_mod_cast h3
    have hR : 4 * (normSq4 (B 3) : ℝ) ≤ 7 * (M0 : ℝ) := by
      rw [normSq4_cast, hpyth]
      nlinarith [hmu0, hmu1, hmu2, hg0, hg1, hg2, hg3,
        normSq4R_nonneg (bstar0 B), normSq4R_nonneg (bstar1 B), normSq4R_nonneg (bstar2 B)]
    exact_mod_cast hR

/-! ## LLL Reducedness and Potential Termination Bound -/

def IsLLLPrefix (m : Nat) (B : Mat4) : Prop :=
  (∀ i j : Fin 4, j.val < i.val → i.val < m → |2 * barNu B i j| ≤ barD B ⟨j.val + 1, by omega⟩) ∧
  (∀ i : Fin 4, 1 ≤ i.val → i.val < m →
    3 * barD B ⟨i.val, by omega⟩ ^ 2 ≤
      4 * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩ + barNu B i ⟨i.val - 1, by omega⟩ ^ 2))

def lllPotential (k : Nat) (B : Mat4) : Int :=
  match k with
  | 2 => barD B 1
  | 3 => barD B 1 * barD B 2
  | 4 => barD B 1 * barD B 2 * barD B 3
  | _ => 1

theorem lllPotential_pos {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0) :
    0 < lllPotential k B := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · simp [lllPotential]
  · exact hd 1 (by decide)
  · exact mul_pos (hd 1 (by decide)) (hd 2 (by decide))
  · exact mul_pos (mul_pos (hd 1 (by decide)) (hd 2 (by decide))) (hd 3 (by decide))

theorem lllPotential_init_bound {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hnorm : ∀ j : Fin 4, j.val < k → normSq4 (B j) ≤ 2 ^ 36) :
    lllPotential k B ≤ 2 ^ 216 := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · change (1 : Int) ≤ 2 ^ 216; omega
  · have h0 := hnorm 0 (by decide); change normSq4 (B 0) ≤ 2 ^ 216; omega
  · have h0 := hnorm 0 (by decide); have h1 := hnorm 1 (by decide)
    have hd1 : barD B 1 ≤ 2 ^ 36 := h0
    have hd2 : barD B 2 ≤ 2 ^ 72 := by
      have hb := (barU1_diag_bounds B 1).2
      have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1)
      change barU1 B 1 1 ≤ 2 ^ 72; nlinarith
    have hd1p := hd 1 (by decide); have hd2p := hd 2 (by decide)
    change barD B 1 * barD B 2 ≤ 2 ^ 216; nlinarith
  · have h0 := hnorm 0 (by decide); have h1 := hnorm 1 (by decide); have h2 := hnorm 2 (by decide)
    have hd1p := hd 1 (by decide); have hd2p := hd 2 (by decide); have hd3p := hd 3 (by decide)
    have hd1 : barD B 1 ≤ 2 ^ 36 := h0
    have hd2 : barD B 2 ≤ 2 ^ 72 := by
      have hb := (barU1_diag_bounds B 1).2
      have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1)
      change barU1 B 1 1 ≤ 2 ^ 72; nlinarith
    have hd3 : barD B 3 ≤ 2 ^ 108 := by
      have hb := (barU2_diag_bounds B hd1p hd2p 2).2
      have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1); have := normSq4_nonneg (B 2)
      have h01 : normSq4 (B 0) * normSq4 (B 1) ≤ 2 ^ 72 := by nlinarith
      change barU2 B 2 2 ≤ 2 ^ 108; nlinarith
    change barD B 1 * barD B 2 * barD B 3 ≤ 2 ^ 216
    have h12 : barD B 1 * barD B 2 ≤ 2 ^ 108 := by nlinarith
    nlinarith

theorem lllPotential_colSwap {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (m : Fin 4) (hm1 : 1 ≤ m.val) (hmk : m.val < k)
    (hfail : 4 * (barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ + barNu B m ⟨m.val - 1, by omega⟩ ^ 2) <
      3 * barD B ⟨m.val, by omega⟩ ^ 2) :
    4 * lllPotential k (colSwap B ⟨m.val - 1, by omega⟩ m) < 3 * lllPotential k B := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  have hsw := barD_colSwap_at B m hm1
  have hdm_pos := hd ⟨m.val, by omega⟩ (by dsimp; omega)
  have hdm_strict : 4 * barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩ < 3 * barD B ⟨m.val, by omega⟩ := by
    nlinarith [hsw, hfail, hdm_pos]
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hm_eq : m = 1 := Fin.ext (by omega)
    subst hm_eq; exact hdm_strict
  · revert m
    refine fin4_cases (fun hm1 _ _ _ _ _ => by omega) ?_ ?_ (fun _ hmk _ _ _ _ => by omega)
    · intro _ _ _ _ _ hdm_strict
      change 4 * barD (colSwap B 0 1) 1 < 3 * barD B 1 at hdm_strict
      have h2 : barD (colSwap B 0 1) 2 = barD B 2 := barD_colSwap_ne B 1 (by decide) 2 (by decide)
      have hd2 := hd 2 (by decide)
      change 4 * (barD (colSwap B 0 1) 1 * barD (colSwap B 0 1) 2) < 3 * (barD B 1 * barD B 2)
      rw [h2]; nlinarith [hdm_strict, hd2]
    · intro _ _ _ _ _ hdm_strict
      change 4 * barD (colSwap B 1 2) 2 < 3 * barD B 2 at hdm_strict
      have h1 : barD (colSwap B 1 2) 1 = barD B 1 := barD_colSwap_ne B 2 (by decide) 1 (by decide)
      have hd1 := hd 1 (by decide)
      change 4 * (barD (colSwap B 1 2) 1 * barD (colSwap B 1 2) 2) < 3 * (barD B 1 * barD B 2)
      rw [h1]; nlinarith [hdm_strict, hd1]
  · revert m
    refine fin4_cases (fun hm1 _ _ _ _ _ => by omega) ?_ ?_ ?_
    · intro _ _ _ _ _ hdm_strict
      change 4 * barD (colSwap B 0 1) 1 < 3 * barD B 1 at hdm_strict
      have h2 : barD (colSwap B 0 1) 2 = barD B 2 := barD_colSwap_ne B 1 (by decide) 2 (by decide)
      have h3 : barD (colSwap B 0 1) 3 = barD B 3 := barD_colSwap_ne B 1 (by decide) 3 (by decide)
      have hd2 := hd 2 (by decide); have hd3 := hd 3 (by decide)
      change 4 * (barD (colSwap B 0 1) 1 * barD (colSwap B 0 1) 2 * barD (colSwap B 0 1) 3) <
        3 * (barD B 1 * barD B 2 * barD B 3)
      rw [h2, h3]; have h23 : 0 < barD B 2 * barD B 3 := mul_pos hd2 hd3; nlinarith [hdm_strict, h23]
    · intro _ _ _ _ _ hdm_strict
      change 4 * barD (colSwap B 1 2) 2 < 3 * barD B 2 at hdm_strict
      have h1 : barD (colSwap B 1 2) 1 = barD B 1 := barD_colSwap_ne B 2 (by decide) 1 (by decide)
      have h3 : barD (colSwap B 1 2) 3 = barD B 3 := barD_colSwap_ne B 2 (by decide) 3 (by decide)
      have hd1 := hd 1 (by decide); have hd3 := hd 3 (by decide)
      change 4 * (barD (colSwap B 1 2) 1 * barD (colSwap B 1 2) 2 * barD (colSwap B 1 2) 3) <
        3 * (barD B 1 * barD B 2 * barD B 3)
      rw [h1, h3]; have h13 : 0 < barD B 1 * barD B 3 := mul_pos hd1 hd3; nlinarith [hdm_strict, h13]
    · intro _ _ _ _ _ hdm_strict
      change 4 * barD (colSwap B 2 3) 3 < 3 * barD B 3 at hdm_strict
      have h1 : barD (colSwap B 2 3) 1 = barD B 1 := barD_colSwap_ne B 3 (by decide) 1 (by decide)
      have h2 : barD (colSwap B 2 3) 2 = barD B 2 := barD_colSwap_ne B 3 (by decide) 2 (by decide)
      have hd1 := hd 1 (by decide); have hd2 := hd 2 (by decide)
      change 4 * (barD (colSwap B 2 3) 1 * barD (colSwap B 2 3) 2 * barD (colSwap B 2 3) 3) <
        3 * (barD B 1 * barD B 2 * barD B 3)
      rw [h1, h2]; have h12 : 0 < barD B 1 * barD B 2 := mul_pos hd1 hd2; nlinarith [hdm_strict, h12]

/-- `4^522 > 2^216 * 3^522`, bounding the total number of Lovász swaps by `≤ 521`! -/
theorem max_swaps_521 {P0 Ps : Int} {s : Nat} (hP0 : P0 ≤ 2 ^ 216) (hPs : 0 < Ps)
    (hdecay : 4 ^ s * Ps ≤ 3 ^ s * P0) : s ≤ 521 := by
  by_contra h
  have hs : 522 ≤ s := by omega
  have h1 : (4 : Int) ^ s ≤ (3 : Int) ^ s * 2 ^ 216 := by
    have h4 : (4 : Int) ^ s * 1 ≤ (4 : Int) ^ s * Ps := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h3 : (3 : Int) ^ s * P0 ≤ (3 : Int) ^ s * 2 ^ 216 := mul_le_mul_of_nonneg_left hP0 (by positivity)
    linarith
  have hbase : (3 : Int) ^ 174 * 2 ^ 72 < (4 : Int) ^ 174 := by decide
  have h522 : (3 : Int) ^ 522 * 2 ^ 216 < (4 : Int) ^ 522 := by
    have hc : ((3 : Int) ^ 174 * 2 ^ 72) ^ 3 < ((4 : Int) ^ 174) ^ 3 :=
      pow_lt_pow_left₀ hbase (by positivity) (by decide)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hc
    exact hc
  have hmono : ∀ t : Nat, (3 : Int) ^ (522 + t) * 2 ^ 216 < (4 : Int) ^ (522 + t) := by
    intro t
    induction t with
    | zero => exact h522
    | succ t ih =>
      have h3 : (3 : Int) ^ (522 + (t + 1)) = 3 * 3 ^ (522 + t) := by rw [← Nat.add_assoc, pow_succ']
      have h4 : (4 : Int) ^ (522 + (t + 1)) = 4 * 4 ^ (522 + t) := by rw [← Nat.add_assoc, pow_succ']
      rw [h3, h4]
      have hnn : 0 < (3 : Int) ^ (522 + t) * 2 ^ 216 := by positivity
      nlinarith
  have hlt := hmono (s - 522)
  rw [show 522 + (s - 522) = s by omega] at hlt
  linarith

theorem lll_lovasz_half {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hlll : IsLLLPrefix k B) (i : Fin 4) (hi1 : 1 ≤ i.val) (hik : i.val < k) :
    barD B ⟨i.val, by omega⟩ ^ 2 ≤ 2 * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩) := by
  have hsr := hlll.1 i ⟨i.val - 1, by omega⟩ (by dsimp; omega) hik
  have hlov := hlll.2 i hi1 hik
  have hdi : 0 < barD B ⟨i.val, by omega⟩ := (barD_pos hk1 hk4 B hpad hdet) ⟨i.val, by omega⟩ (by dsimp; omega)
  have hsr' : |2 * barNu B i ⟨i.val - 1, by omega⟩| ≤ barD B ⟨i.val, by omega⟩ := by
    simpa [show i.val - 1 + 1 = i.val by omega] using hsr
  have hsq : (2 * barNu B i ⟨i.val - 1, by omega⟩) ^ 2 ≤ barD B ⟨i.val, by omega⟩ ^ 2 := by
    rw [← sq_abs (2 * barNu B i ⟨i.val - 1, by omega⟩), ← sq_abs (barD B ⟨i.val, by omega⟩)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos hdi]) 2
  linarith

/-! ## Bounds for Fixed-Width 256-bit and 64-bit Arithmetic -/

theorem barD_le_pow {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M0 : Int) (hM0 : 0 ≤ M0) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k M0 B) (p : Fin 5) (hp : p.val ≤ k) :
    barD B p ≤ M0 ^ p.val := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  revert p
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hp
  · change (1 : Int) ≤ M0 ^ 0; simp
  · have h0 := hgso 0 (by omega); change barD B 1 ≤ M0 * 1 at h0; simpa using h0
  · have h0 := hgso 0 (by omega); have h1 := hgso 1 (by omega)
    change barD B 1 ≤ M0 * 1 at h0; change barD B 2 ≤ M0 * barD B 1 at h1
    have h1' : M0 * barD B 1 ≤ M0 * M0 := mul_le_mul_of_nonneg_left (by linarith) hM0
    calc barD B 2 ≤ M0 * barD B 1 := h1
      _ ≤ M0 * M0 := h1'
      _ = M0 ^ 2 := by ring
  · have h0 := hgso 0 (by omega); have h1 := hgso 1 (by omega); have h2 := hgso 2 (by omega)
    change barD B 1 ≤ M0 * 1 at h0; change barD B 2 ≤ M0 * barD B 1 at h1
    change barD B 3 ≤ M0 * barD B 2 at h2
    have h1' : barD B 2 ≤ M0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : barD B 1 ≤ M0) hM0; linarith
    have h2' : M0 * barD B 2 ≤ M0 * M0 ^ 2 := mul_le_mul_of_nonneg_left h1' hM0
    calc barD B 3 ≤ M0 * barD B 2 := h2
      _ ≤ M0 * M0 ^ 2 := h2'
      _ = M0 ^ 3 := by ring
  · have h0 := hgso 0 (by omega); have h1 := hgso 1 (by omega)
    have h2 := hgso 2 (by omega); have h3 := hgso 3 (by omega)
    change barD B 1 ≤ M0 * 1 at h0; change barD B 2 ≤ M0 * barD B 1 at h1
    change barD B 3 ≤ M0 * barD B 2 at h2; change barD B 4 ≤ M0 * barD B 3 at h3
    have h1' : barD B 2 ≤ M0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : barD B 1 ≤ M0) hM0; linarith
    have h2' : barD B 3 ≤ M0 ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1' hM0; nlinarith
    have h3' : M0 * barD B 3 ≤ M0 * M0 ^ 3 := mul_le_mul_of_nonneg_left h2' hM0
    calc barD B 4 ≤ M0 * barD B 3 := h3
      _ ≤ M0 * M0 ^ 3 := h3'
      _ = M0 ^ 4 := by ring

theorem abs_le_of_sq_le {x B : Int} (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) : |x| ≤ B := by
  rw [abs_le]; constructor <;> nlinarith

theorem dot4_sq_le (u v : Vec4) : dot4 u v ^ 2 ≤ normSq4 u * normSq4 v := by
  unfold normSq4 dot4
  have : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 0 * v 3 - u 3 * v 0) ^ 2 +
      (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by positivity
  linarith

theorem dot4_abs_le {u v : Vec4} {M : Int} (hM : 0 ≤ M)
    (hu : normSq4 u ≤ M) (hv : normSq4 v ≤ M) : |dot4 u v| ≤ M := by
  have hcs := dot4_sq_le u v
  apply abs_le_of_sq_le hM
  nlinarith [normSq4_nonneg u, normSq4_nonneg v]

theorem barU1_abs_le {B : Mat4} {i j : Fin 4} {M : Int} (hM : 0 ≤ M)
    (h0 : normSq4 (B 0) ≤ M) (hi : normSq4 (B i) ≤ M) (hj : normSq4 (B j) ≤ M) :
    |barU1 B i j| ≤ M ^ 2 := by
  have h1 := barU1_off_sq_le B i j
  have hdi := (barU1_diag_bounds B i).2
  have hdj := (barU1_diag_bounds B j).2
  have hdi0 := (barU1_diag_bounds B i).1
  have hdj0 := (barU1_diag_bounds B j).1
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hbi : barU1 B i i ≤ M ^ 2 := by nlinarith [normSq4_nonneg (B 0), normSq4_nonneg (B i)]
  have hbj : barU1 B j j ≤ M ^ 2 := by nlinarith [normSq4_nonneg (B 0), normSq4_nonneg (B j)]
  apply abs_le_of_sq_le hM2
  nlinarith

theorem barU2_abs_le {B : Mat4} {i j : Fin 4} {M : Int} (hM : 0 ≤ M)
    (hd1 : 0 < barD1 B) (hd2 : 0 < barD2 B)
    (h0 : normSq4 (B 0) ≤ M) (h1 : normSq4 (B 1) ≤ M)
    (hi : normSq4 (B i) ≤ M) (hj : normSq4 (B j) ≤ M) :
    |barU2 B i j| ≤ M ^ 3 := by
  have hoff := barU2_off_sq_le B hd1 hd2 i j
  have hdi := (barU2_diag_bounds B hd1 hd2 i).2
  have hdj := (barU2_diag_bounds B hd1 hd2 j).2
  have hdi0 := (barU2_diag_bounds B hd1 hd2 i).1
  have hdj0 := (barU2_diag_bounds B hd1 hd2 j).1
  have h01 : normSq4 (B 0) * normSq4 (B 1) ≤ M ^ 2 := by
    have := normSq4_nonneg (B 0); have := normSq4_nonneg (B 1); nlinarith
  have hbi : barU2 B i i ≤ M ^ 3 := by
    have := normSq4_nonneg (B i); nlinarith
  have hbj : barU2 B j j ≤ M ^ 3 := by
    have := normSq4_nonneg (B j); nlinarith
  have hM3 : 0 ≤ M ^ 3 := by positivity
  apply abs_le_of_sq_le hM3
  nlinarith

/-- Core Gram-Schmidt inequality: `barNu B m j ^ 2 ≤ normSq4 (B m) * barD B j * barD B (j+1)`. -/
theorem barNu_sq_le {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (m j : Fin 4) (hjm : j.val < m.val) (hmk : m.val < k) :
    barNu B m j ^ 2 ≤ normSq4 (B m) * barD B ⟨j.val, by omega⟩ * barD B ⟨j.val + 1, by omega⟩ := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  revert m
  refine fin4_cases (fun hjm _ => by omega) ?_ ?_ ?_ <;> intro hjm hmk
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    change dot4 (B 1) (B 0) ^ 2 ≤ normSq4 (B 1) * 1 * normSq4 (B 0)
    have := dot4_sq_le (B 1) (B 0); linarith
  · revert j
    refine fin4_cases ?_ ?_ (fun hjm => by omega) (fun hjm => by omega) <;> intro hjm
    · change dot4 (B 2) (B 0) ^ 2 ≤ normSq4 (B 2) * 1 * normSq4 (B 0)
      have := dot4_sq_le (B 2) (B 0); linarith
    · change barU1 B 2 1 ^ 2 ≤ normSq4 (B 2) * barD1 B * barD2 B
      have h1 := barU1_off_sq_le B 2 1
      have h2 := (barU1_diag_bounds B 2).2
      have hd2 := hd 2 (by omega)
      change 0 < barD2 B at hd2
      change barU1 B 2 2 ≤ barD1 B * normSq4 (B 2) at h2
      change barU1 B 2 1 ^ 2 ≤ barU1 B 2 2 * barD2 B at h1
      nlinarith [normSq4_nonneg (B 2)]
  · revert j
    refine fin4_cases ?_ ?_ ?_ (fun hjm => by omega) <;> intro hjm
    · change dot4 (B 3) (B 0) ^ 2 ≤ normSq4 (B 3) * 1 * normSq4 (B 0)
      have := dot4_sq_le (B 3) (B 0); linarith
    · change barU1 B 3 1 ^ 2 ≤ normSq4 (B 3) * barD1 B * barD2 B
      have h1 := barU1_off_sq_le B 3 1
      have h2 := (barU1_diag_bounds B 3).2
      have hd2 := hd 2 (by omega)
      change 0 < barD2 B at hd2
      change barU1 B 3 3 ≤ barD1 B * normSq4 (B 3) at h2
      change barU1 B 3 1 ^ 2 ≤ barU1 B 3 3 * barD2 B at h1
      nlinarith [normSq4_nonneg (B 3)]
    · change barU2 B 3 2 ^ 2 ≤ normSq4 (B 3) * barD2 B * barD3 B
      have hd1 := hd 1 (by omega); have hd2 := hd 2 (by omega); have hd3 := hd 3 (by omega)
      change 0 < barD1 B at hd1; change 0 < barD2 B at hd2; change 0 < barD3 B at hd3
      have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
      have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
      have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3.ne'
      have h10 := dot_bstar1_bstar0 B hd1R
      have h20 := dot_bstar2_bstar0 B hd1R hd2R
      have h21 := dot_bstar2_bstar1 B hd1R hd2R
      have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
      have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
      have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
      have hn2 := bstar2_normSq B hd1R hd2R
      have hpyth : normSq4R (toVec4R (B 3)) =
          normSq4R (bstar3 B)
          + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
          + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
          + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) := by
        have hb3 : ∀ r, toVec4R (B 3) r = bstar3 B r
            + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * bstar2 B r
            + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * bstar1 B r
            + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * bstar0 B r := fun r => by unfold bstar3; ring
        have heq : normSq4R (toVec4R (B 3)) =
            normSq4R (bstar3 B)
            + ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B)
            + ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B)
            + ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * dot4R (bstar3 B) (bstar2 B)
            + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar3 B) (bstar1 B)
            + 2 * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar3 B) (bstar0 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * dot4R (bstar2 B) (bstar1 B)
            + 2 * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar2 B) (bstar0 B)
            + 2 * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) * dot4R (bstar1 B) (bstar0 B) := by
          unfold normSq4R dot4R; simp only [hb3]; ring
        rw [heq, h32, h31, h30, h21, h20, h10]; ring
      have hge : ((barU2 B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) ≤
          (normSq4 (B 3) : ℝ) := by
        rw [normSq4_cast, hpyth, ← hn2]
        have : 0 ≤ normSq4R (bstar3 B) := normSq4R_nonneg _
        have : 0 ≤ ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) ^ 2 * normSq4R (bstar1 B) :=
          mul_nonneg (sq_nonneg _) (normSq4R_nonneg _)
        have : 0 ≤ ((barNu B 3 0 : ℝ) / (barD1 B : ℝ)) ^ 2 * normSq4R (bstar0 B) :=
          mul_nonneg (sq_nonneg _) (normSq4R_nonneg _)
        change ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * normSq4R (bstar2 B) ≤ _
        linarith
      have hmul : (barU2 B 3 2 : ℝ) ^ 2 ≤ (normSq4 (B 3) : ℝ) * (barD2 B : ℝ) * (barD3 B : ℝ) := by
        have hd2p : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
        have hd3p : (0 : ℝ) < barD3 B := by exact_mod_cast hd3
        have hsimp : ((barU2 B 3 2 : ℝ) / (barD3 B : ℝ)) ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) =
            (barU2 B 3 2 : ℝ) ^ 2 / ((barD2 B : ℝ) * (barD3 B : ℝ)) := by field_simp
        rw [hsimp, div_le_iff₀ (mul_pos hd2p hd3p)] at hge
        linarith
      exact_mod_cast hmul

/-- Clean bound: if `normSq4 (B m) ≤ 2^37` and `GsoBounded k (2^36) B`, then
`|barNu B m j| < 2^55 * barD B (j+1)` for every `j < m < k`. -/
theorem barNu_init_ratio_bound {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (m j : Fin 4) (hjm : j.val < m.val) (hmk : m.val < k)
    (hnm : normSq4 (B m) ≤ 2 ^ 37) :
    |barNu B m j| ≤ 2 ^ 55 * barD B ⟨j.val + 1, by omega⟩ := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  have hsq := barNu_sq_le hk1 hk4 B hpad hdet m j hjm hmk
  have hdj : barD B ⟨j.val, by omega⟩ ≤ (2 ^ 36) ^ j.val :=
    barD_le_pow hk1 hk4 (2 ^ 36) (by decide) B hpad hdet hgso ⟨j.val, by omega⟩ (by dsimp; omega)
  have hdj72 : barD B ⟨j.val, by omega⟩ ≤ 2 ^ 72 := by
    have hj2 : j.val ≤ 2 := by omega
    have hpow : ((2 ^ 36 : Int)) ^ j.val ≤ (2 ^ 36) ^ 2 :=
      pow_le_pow_right₀ (by decide) hj2
    have h72 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
    linarith
  have hd1 := hd ⟨j.val + 1, by omega⟩ (by dsimp; omega)
  have hdj_pos := hd ⟨j.val, by omega⟩ (by dsimp; omega)
  have hprod : normSq4 (B m) * barD B ⟨j.val, by omega⟩ ≤ 2 ^ 110 := by
    have : normSq4 (B m) * barD B ⟨j.val, by omega⟩ ≤ 2 ^ 37 * 2 ^ 72 :=
      mul_le_mul hnm hdj72 (le_of_lt hdj_pos) (by decide)
    have h109 : (2 ^ 37 : Int) * 2 ^ 72 ≤ 2 ^ 110 := by decide
    linarith
  have hd1_sq : barD B ⟨j.val + 1, by omega⟩ ≤ barD B ⟨j.val + 1, by omega⟩ ^ 2 := by nlinarith
  have hbound : barNu B m j ^ 2 ≤ (2 ^ 55 * barD B ⟨j.val + 1, by omega⟩) ^ 2 := by
    have h1 : barNu B m j ^ 2 ≤ 2 ^ 110 * barD B ⟨j.val + 1, by omega⟩ := by nlinarith
    have h2 : (2 ^ 55 * barD B ⟨j.val + 1, by omega⟩) ^ 2 = 2 ^ 110 * barD B ⟨j.val + 1, by omega⟩ ^ 2 := by ring
    rw [h2]; nlinarith
  exact abs_le_of_sq_le (by positivity) hbound

/-- 64-bit modular arithmetic exactness for sequential column subtractions:
if `x_bv = BitVec.ofInt 64 x`, then after any sequence of 64-bit `x_bv - q_j * y_bv` updates,
if the true integer result `x'` satisfies `|x'| < 2^63`, then `x_bv.toInt = x'`. -/
theorem bitvec64_ofInt_toInt_eq {x : Int} (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bitvec64_ofInt_sub_mul (a q b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 q * BitVec.ofInt 64 b = BitVec.ofInt 64 (a - q * b) := by
  rw [← BitVec.ofInt_mul]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h : (a.bmod (2 ^ 64) - (q * b).bmod (2 ^ 64)) % ((2 ^ 64 : Nat) : Int) =
      (a - q * b) % ((2 ^ 64 : Nat) : Int) := by
    rw [Int.sub_emod, Int.bmod_emod, Int.bmod_emod, ← Int.sub_emod]
  rw [Int.bmod_def (a.bmod (2 ^ 64) - (q * b).bmod (2 ^ 64)), Int.bmod_def (a - q * b), h]

/-! ## `(1/2, 1/2)`-LLL Reducedness and Sharp Potential Decay (`≤ 216` Swaps) -/

def IsLLLPrefixHalf (m : Nat) (B : Mat4) : Prop :=
  (∀ i j : Fin 4, j.val < i.val → i.val < m → |2 * barNu B i j| ≤ barD B ⟨j.val + 1, by omega⟩) ∧
  (∀ i : Fin 4, 1 ≤ i.val → i.val < m →
    barD B ⟨i.val, by omega⟩ ^ 2 ≤
      2 * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩ + barNu B i ⟨i.val - 1, by omega⟩ ^ 2))

theorem lllPotential_colSwap_half {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (m : Fin 4) (hm1 : 1 ≤ m.val) (hmk : m.val < k)
    (hfail : 2 * (barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ + barNu B m ⟨m.val - 1, by omega⟩ ^ 2) <
      barD B ⟨m.val, by omega⟩ ^ 2) :
    2 * lllPotential k (colSwap B ⟨m.val - 1, by omega⟩ m) < lllPotential k B := by
  have hd := barD_pos hk1 hk4 B hpad hdet
  have hsw := barD_colSwap_at B m hm1
  have hdm_pos := hd ⟨m.val, by omega⟩ (by dsimp; omega)
  have hdm_strict : 2 * barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩ < barD B ⟨m.val, by omega⟩ := by
    nlinarith [hsw, hfail, hdm_pos]
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hm_eq : m = 1 := Fin.ext (by omega)
    subst hm_eq; exact hdm_strict
  · revert m
    refine fin4_cases (fun hm1 _ _ _ _ _ => by omega) ?_ ?_ (fun _ hmk _ _ _ _ => by omega)
    · intro _ _ _ _ _ hdm_strict
      change 2 * barD (colSwap B 0 1) 1 < barD B 1 at hdm_strict
      have h2 : barD (colSwap B 0 1) 2 = barD B 2 := barD_colSwap_ne B 1 (by decide) 2 (by decide)
      have hd2 := hd 2 (by decide)
      change 2 * (barD (colSwap B 0 1) 1 * barD (colSwap B 0 1) 2) < barD B 1 * barD B 2
      rw [h2]; nlinarith [hdm_strict, hd2]
    · intro _ _ _ _ _ hdm_strict
      change 2 * barD (colSwap B 1 2) 2 < barD B 2 at hdm_strict
      have h1 : barD (colSwap B 1 2) 1 = barD B 1 := barD_colSwap_ne B 2 (by decide) 1 (by decide)
      have hd1 := hd 1 (by decide)
      change 2 * (barD (colSwap B 1 2) 1 * barD (colSwap B 1 2) 2) < barD B 1 * barD B 2
      rw [h1]; nlinarith [hdm_strict, hd1]
  · revert m
    refine fin4_cases (fun hm1 _ _ _ _ _ => by omega) ?_ ?_ ?_
    · intro _ _ _ _ _ hdm_strict
      change 2 * barD (colSwap B 0 1) 1 < barD B 1 at hdm_strict
      have h2 : barD (colSwap B 0 1) 2 = barD B 2 := barD_colSwap_ne B 1 (by decide) 2 (by decide)
      have h3 : barD (colSwap B 0 1) 3 = barD B 3 := barD_colSwap_ne B 1 (by decide) 3 (by decide)
      have hd2 := hd 2 (by decide); have hd3 := hd 3 (by decide)
      change 2 * (barD (colSwap B 0 1) 1 * barD (colSwap B 0 1) 2 * barD (colSwap B 0 1) 3) <
        barD B 1 * barD B 2 * barD B 3
      rw [h2, h3]; have h23 : 0 < barD B 2 * barD B 3 := mul_pos hd2 hd3; nlinarith [hdm_strict, h23]
    · intro _ _ _ _ _ hdm_strict
      change 2 * barD (colSwap B 1 2) 2 < barD B 2 at hdm_strict
      have h1 : barD (colSwap B 1 2) 1 = barD B 1 := barD_colSwap_ne B 2 (by decide) 1 (by decide)
      have h3 : barD (colSwap B 1 2) 3 = barD B 3 := barD_colSwap_ne B 2 (by decide) 3 (by decide)
      have hd1 := hd 1 (by decide); have hd3 := hd 3 (by decide)
      change 2 * (barD (colSwap B 1 2) 1 * barD (colSwap B 1 2) 2 * barD (colSwap B 1 2) 3) <
        barD B 1 * barD B 2 * barD B 3
      rw [h1, h3]; have h13 : 0 < barD B 1 * barD B 3 := mul_pos hd1 hd3; nlinarith [hdm_strict, h13]
    · intro _ _ _ _ _ hdm_strict
      change 2 * barD (colSwap B 2 3) 3 < barD B 3 at hdm_strict
      have h1 : barD (colSwap B 2 3) 1 = barD B 1 := barD_colSwap_ne B 3 (by decide) 1 (by decide)
      have h2 : barD (colSwap B 2 3) 2 = barD B 2 := barD_colSwap_ne B 3 (by decide) 2 (by decide)
      have hd1 := hd 1 (by decide); have hd2 := hd 2 (by decide)
      change 2 * (barD (colSwap B 2 3) 1 * barD (colSwap B 2 3) 2 * barD (colSwap B 2 3) 3) <
        barD B 1 * barD B 2 * barD B 3
      rw [h1, h2]; have h12 : 0 < barD B 1 * barD B 2 := mul_pos hd1 hd2; nlinarith [hdm_strict, h12]

/-- With `δ = 1/2`, every swap strictly halves `lllPotential`, so `2^s * Ps ≤ P0 ≤ 2^216` gives `s ≤ 216`! -/
theorem max_swaps_216 {P0 Ps : Int} {s : Nat} (hP0 : P0 ≤ 2 ^ 216) (hPs : 0 < Ps)
    (hdecay : 2 ^ s * Ps ≤ P0) : s ≤ 216 := by
  by_contra h
  have hs : 217 ≤ s := by omega
  have hpow : (2 : Int) ^ 217 ≤ (2 : Int) ^ s := pow_le_pow_right₀ (by decide) hs
  have h1 : (2 : Int) ^ s ≤ (2 : Int) ^ s * Ps := by nlinarith [pow_pos (by decide : (0 : Int) < 2) s]
  have h217 : (2 : Int) ^ 216 < (2 : Int) ^ 217 := by decide
  linarith

theorem lll_lovasz_quarter {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hlll : IsLLLPrefixHalf k B) (i : Fin 4) (hi1 : 1 ≤ i.val) (hik : i.val < k) :
    barD B ⟨i.val, by omega⟩ ^ 2 ≤ 4 * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩) := by
  have hsr := hlll.1 i ⟨i.val - 1, by omega⟩ (by dsimp; omega) hik
  have hlov := hlll.2 i hi1 hik
  have hdi : 0 < barD B ⟨i.val, by omega⟩ := (barD_pos hk1 hk4 B hpad hdet) ⟨i.val, by omega⟩ (by dsimp; omega)
  have hsr' : |2 * barNu B i ⟨i.val - 1, by omega⟩| ≤ barD B ⟨i.val, by omega⟩ := by
    simpa [show i.val - 1 + 1 = i.val by omega] using hsr
  have hsq : (2 * barNu B i ⟨i.val - 1, by omega⟩) ^ 2 ≤ barD B ⟨i.val, by omega⟩ ^ 2 := by
    rw [← sq_abs (2 * barNu B i ⟨i.val - 1, by omega⟩), ← sq_abs (barD B ⟨i.val, by omega⟩)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos hdi]) 2
  linarith

/-! ## General `(a/b, 1/2)`-LLL Reducedness (`1/4 < a/b < 1`) -/

def IsLLLPrefixAB (a b : Int) (m : Nat) (B : Mat4) : Prop :=
  (∀ i j : Fin 4, j.val < i.val → i.val < m → |2 * barNu B i j| ≤ barD B ⟨j.val + 1, by omega⟩) ∧
  (∀ i : Fin 4, 1 ≤ i.val → i.val < m →
    a * barD B ⟨i.val, by omega⟩ ^ 2 ≤
      b * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩ + barNu B i ⟨i.val - 1, by omega⟩ ^ 2))

theorem lll_lovasz_ab {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (a b : Int) (hb : 0 < b) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hlll : IsLLLPrefixAB a b k B) (i : Fin 4) (hi1 : 1 ≤ i.val) (hik : i.val < k) :
    (4 * a - b) * barD B ⟨i.val, by omega⟩ ^ 2 ≤
      (4 * b) * (barD B ⟨i.val - 1, by omega⟩ * barD B ⟨i.val + 1, by omega⟩) := by
  have hsr := hlll.1 i ⟨i.val - 1, by omega⟩ (by dsimp; omega) hik
  have hlov := hlll.2 i hi1 hik
  have hdi : 0 < barD B ⟨i.val, by omega⟩ := (barD_pos hk1 hk4 B hpad hdet) ⟨i.val, by omega⟩ (by dsimp; omega)
  have hsr' : |2 * barNu B i ⟨i.val - 1, by omega⟩| ≤ barD B ⟨i.val, by omega⟩ := by
    simpa [show i.val - 1 + 1 = i.val by omega] using hsr
  have hsq : 4 * barNu B i ⟨i.val - 1, by omega⟩ ^ 2 ≤ barD B ⟨i.val, by omega⟩ ^ 2 := by
    have h1 : (2 * barNu B i ⟨i.val - 1, by omega⟩) ^ 2 ≤ barD B ⟨i.val, by omega⟩ ^ 2 := by
      rw [← sq_abs (2 * barNu B i ⟨i.val - 1, by omega⟩), ← sq_abs (barD B ⟨i.val, by omega⟩)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos hdi]) 2
    linarith
  nlinarith

theorem barD_colSwap_ab {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (a b : Int) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (m : Fin 4) (hm1 : 1 ≤ m.val) (hmk : m.val < k)
    (hfail : b * (barD B ⟨m.val - 1, by omega⟩ * barD B ⟨m.val + 1, by omega⟩ + barNu B m ⟨m.val - 1, by omega⟩ ^ 2) <
      a * barD B ⟨m.val, by omega⟩ ^ 2) :
    b * barD (colSwap B ⟨m.val - 1, by omega⟩ m) ⟨m.val, by omega⟩ < a * barD B ⟨m.val, by omega⟩ := by
  have hdm_pos : 0 < barD B ⟨m.val, by omega⟩ := (barD_pos hk1 hk4 B hpad hdet) ⟨m.val, by omega⟩ (by dsimp; omega)
  have hsw := barD_colSwap_at B m hm1
  rw [← hsw] at hfail
  nlinarith

end HermiteSVP.Dim4
