import Challenge
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact-Integer Gram-Schmidt, Bareiss Determinants, and LLL Invariants (dim ≤ 8)

This module proves all pure mathematical properties required by our native `dim-8`
exact-integer LLL engine:
1. Gram-Schmidt orthogonalization `gs`, `mu`, and orthogonal residuals `res`.
2. Exact integer Gram minors `gramDet` and Bareiss minors `bareissInt`, linked via
   `(bareissInt B p i j : ℝ) = (gramDet B p : ℝ) * dot (res B p i) (res B p j)`.
3. Exact Bareiss recurrence (divisibility + value), diagonal/lower-triangle values,
   and Cauchy-Schwarz magnitude bounds.
4. Size-reduction invariance and Lovász swap potential decrease (`delta = 1023/1024`).
5. Uniform bit-width bounds (`< 2^639`, fitting in 10 signed 64-bit limbs; outer-loop
   basis entries `< 2^21 < 2^63`, fitting in 1 signed 64-bit word).
6. LLL Hermite length bound (`(1024/767)^(7/4) ≤ 181678061 / 109564396`).
-/

namespace HermiteSVP.LLL.Math

open scoped BigOperators

section VecOps

variable {k : Nat}

/-- Column `j` of an integer basis, cast to `ℝ`. -/
def col (B : Basis k) (j : Fin k) : Fin k → ℝ := fun r => (B r j : ℝ)

/-- Standard Euclidean inner product on `Fin k → ℝ`. -/
def dot (u v : Fin k → ℝ) : ℝ := ∑ r : Fin k, u r * v r

/-- Squared Euclidean norm on `Fin k → ℝ`. -/
def normSq (u : Fin k → ℝ) : ℝ := dot u u

lemma dot_comm (u v : Fin k → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma dot_add_left (u v w : Fin k → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (u v w : Fin k → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left (u v w : Fin k → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right (u v w : Fin k → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left (c : ℝ) (u v : Fin k → ℝ) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right (c : ℝ) (u v : Fin k → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℝ) (v : Fin k → ℝ) :
    dot (∑ i ∈ s, f i) v = ∑ i ∈ s, dot (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {ι : Type*} (s : Finset ι) (u : Fin k → ℝ) (f : ι → Fin k → ℝ) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun i _ => dot_comm _ _

lemma normSq_nonneg (u : Fin k → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun r _ => mul_self_nonneg (u r)

lemma normSq_eq_zero_iff (u : Fin k → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext r
    have hle : u r * u r ≤ normSq u :=
      Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ r)
    have h0 : u r * u r = 0 := le_antisymm (hle.trans h.le) (mul_self_nonneg (u r))
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [normSq, dot]

lemma normSq_pos_of_ne_zero {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (mt (normSq_eq_zero_iff u).mp hu))

lemma normSq_add_orthog {u v : Fin k → ℝ} (h : dot u v = 0) :
    normSq (u + v) = normSq u + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u, h]
  ring

lemma normSq_sub_orthog {u v : Fin k → ℝ} (h : dot u v = 0) :
    normSq (u - v) = normSq u + normSq v := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u, h]
  ring

lemma normSq_smul (c : ℝ) (u : Fin k → ℝ) : normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

lemma cauchy_schwarz_sq (u v : Fin k → ℝ) : (dot u v) ^ 2 ≤ normSq u * normSq v := by
  by_cases hv : normSq v = 0
  · have hv0 : v = 0 := (normSq_eq_zero_iff v).mp hv
    subst hv0; simp [dot, normSq]
  · have hvpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    let t := dot u v / normSq v
    have h0 : 0 ≤ normSq (u - t • v) := normSq_nonneg _
    have hexp : normSq (u - t • v) = normSq u - (dot u v) ^ 2 / normSq v := by
      have hne : normSq v ≠ 0 := hv
      calc normSq (u - t • v)
          = dot u u - t * dot u v - (t * dot v u - t * (t * dot v v)) := by
              unfold normSq
              rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right, dot_smul_right, dot_smul_left]
        _ = normSq u - (dot u v) ^ 2 / normSq v := by
              rw [dot_comm v u]
              change normSq u - t * dot u v - (t * dot u v - t * (t * normSq v)) = _
              unfold t
              field_simp [hne]
              ring
    rw [hexp] at h0
    have hle : (dot u v) ^ 2 / normSq v ≤ normSq u := by linarith
    exact (div_le_iff₀ hvpos).mp hle

lemma abs_dot_le_sqrt (u v : Fin k → ℝ) : |dot u v| ≤ Real.sqrt (normSq u * normSq v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cauchy_schwarz_sq u v)

lemma normSq_col_eq (B : Basis k) (j : Fin k) :
    normSq (col B j) = (squaredNorm (fun r => B r j) : ℝ) := by
  simp only [normSq, dot, col, squaredNorm, sq, Int.cast_sum, Int.cast_mul]

end VecOps

/-! ## Gram-Schmidt Orthogonalization -/

section GramSchmidt

variable {k : Nat}

/-- Gram-Schmidt orthogonal vectors defined by well-founded recursion on `j : Nat`. -/
noncomputable def gsAux (B : Basis k) : Nat → (Fin k → ℝ)
  | j =>
    if hj : j < k then
      col B ⟨j, hj⟩ -
        ∑ l : Fin j, (dot (col B ⟨j, hj⟩) (gsAux B l.val) / normSq (gsAux B l.val)) • gsAux B l.val
    else 0

/-- `j`-th Gram-Schmidt orthogonal vector `b*_j`. -/
noncomputable def gs (B : Basis k) (j : Fin k) : Fin k → ℝ := gsAux B j.val

/-- Gram-Schmidt coefficient `μ_{i, j} = ⟨b_i, b*_j⟩ / ‖b*_j‖²`. -/
noncomputable def mu (B : Basis k) (i j : Fin k) : ℝ :=
  dot (col B i) (gs B j) / normSq (gs B j)

/-- Orthogonal residual of `b_i` after projecting out `span(b_0, ..., b_{p-1})`. -/
noncomputable def res (B : Basis k) (p : Nat) (i : Fin k) : Fin k → ℝ :=
  col B i - ∑ l : Fin p, if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0

lemma gs_eq (B : Basis k) (j : Fin k) :
    gs B j = col B j - ∑ l : Fin j.val, mu B j ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ •
      gs B ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ := by
  unfold gs
  rw [gsAux]
  simp only [j.isLt, dite_true, mu, gs]

lemma gs_eq_res (B : Basis k) (j : Fin k) : gs B j = res B j.val j := by
  rw [gs_eq, res]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hl : l.val < k := Nat.lt_trans l.isLt j.isLt
  simp [hl]

/-- `gs B j` is orthogonal to all earlier `gs B l` (`l < j`), by strong induction on `j`. -/
theorem gs_orthog (B : Basis k) (hdet : B.det ≠ 0) :
    ∀ (j : Fin k), gs B j ≠ 0 ∧ ∀ (l : Fin k), l.val < j.val → dot (gs B j) (gs B l) = 0 := by
  -- First prove simultaneously by strong induction on j.val that:
  -- (1) gs B j is a linear combination col B j + ∑_{l < j} c_l • col B l
  -- (2) therefore gs B j ≠ 0 (since det B ≠ 0 implies columns are linearly independent)
  -- (3) dot (gs B j) (gs B l) = 0 for l < j
  have hmain : ∀ m (hm : m < k),
      (∃ c : Fin k → ℝ, c ⟨m, hm⟩ = 1 ∧ (∀ t : Fin k, m < t.val → c t = 0) ∧
        gs B ⟨m, hm⟩ = ∑ t : Fin k, c t • col B t) ∧
      gs B ⟨m, hm⟩ ≠ 0 ∧
      ∀ (l : Fin k), l.val < m → dot (gs B ⟨m, hm⟩) (gs B l) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let jm : Fin k := ⟨m, hm⟩
      have hprev_ne : ∀ (l : Fin m), gs B ⟨l.val, Nat.lt_trans l.isLt hm⟩ ≠ 0 :=
        fun l => (ih l.val l.isLt (Nat.lt_trans l.isLt hm)).2.1
      have hprev_orth : ∀ (l₁ l₂ : Fin m), l₁ ≠ l₂ →
          dot (gs B ⟨l₁.val, Nat.lt_trans l₁.isLt hm⟩) (gs B ⟨l₂.val, Nat.lt_trans l₂.isLt hm⟩) = 0 := by
        intro l₁ l₂ hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [dot_comm]; exact (ih l₂.val l₂.isLt (Nat.lt_trans l₂.isLt hm)).2.2 ⟨l₁.val, Nat.lt_trans l₁.isLt hm⟩ hlt
        · exact (ih l₁.val l₁.isLt (Nat.lt_trans l₁.isLt hm)).2.2 ⟨l₂.val, Nat.lt_trans l₂.isLt hm⟩ hgt
      have hspan : ∃ c : Fin k → ℝ, c jm = 1 ∧ (∀ t : Fin k, m < t.val → c t = 0) ∧
          gs B jm = ∑ t : Fin k, c t • col B t := by
        choose cl hcl1 hcl0 hcl_eq using fun l : Fin m => (ih l.val l.isLt (Nat.lt_trans l.isLt hm)).1
        refine ⟨fun t => (if t = jm then 1 else 0) - ∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * cl l t, ?_, ?_, ?_⟩
        · simp only [ite_true]
          have hzero : ∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * cl l jm = 0 :=
            Finset.sum_eq_zero fun l _ => by rw [hcl0 l jm l.isLt, mul_zero]
          linarith
        · intro t ht
          have hne : t ≠ jm := by intro h; subst h; dsimp [jm] at ht; omega
          dsimp only
          rw [if_neg hne]
          have hzero : ∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * cl l t = 0 :=
            Finset.sum_eq_zero fun l _ => by rw [hcl0 l t (Nat.lt_trans l.isLt ht), mul_zero]
          linarith
        · rw [gs_eq]
          funext r
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, ite_mul,
            one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          calc ∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * gs B ⟨l.val, Nat.lt_trans l.isLt hm⟩ r
              = ∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * ∑ t : Fin k, cl l t * col B t r := by
                apply Finset.sum_congr rfl; intro l _
                rw [hcl_eq l]; simp [Finset.sum_apply]
            _ = ∑ l : Fin m, ∑ t : Fin k, (mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * cl l t) * col B t r := by
                apply Finset.sum_congr rfl; intro l _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
            _ = ∑ t : Fin k, (∑ l : Fin m, mu B jm ⟨l.val, Nat.lt_trans l.isLt hm⟩ * cl l t) * col B t r := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_mul]
      have hne0 : gs B jm ≠ 0 := by
        obtain ⟨c, hcm, _, hceq⟩ := hspan
        intro hz
        have hBreal : (B.map (Int.cast : Int → ℝ)).det ≠ 0 := by
          have hmap := RingHom.map_det (Int.castRingHom ℝ) B
          change ((B.det : Int) : ℝ) = (B.map (Int.cast : Int → ℝ)).det at hmap
          rw [← hmap]
          exact Int.cast_ne_zero.mpr hdet
        have hmul : (B.map (Int.cast : Int → ℝ)).mulVec c = 0 := by
          funext r
          have hr := congrFun (hceq.symm.trans hz) r
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hr ⊢
          simpa [Finset.sum_apply, col, mul_comm] using hr
        have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hBreal hmul
        have := congrFun hc0 jm
        simp [hcm] at this
      have horth : ∀ (l : Fin k), l.val < m → dot (gs B jm) (gs B l) = 0 := by
        intro l hl
        rw [gs_eq, dot_sub_left, dot_sum_left]
        let l' : Fin m := ⟨l.val, hl⟩
        have hsum : ∑ i : Fin m, dot (mu B jm ⟨i.val, Nat.lt_trans i.isLt hm⟩ • gs B ⟨i.val, Nat.lt_trans i.isLt hm⟩) (gs B l) =
            mu B jm l * normSq (gs B l) := by
          rw [Finset.sum_eq_single l']
          · rw [dot_smul_left]; rfl
          · intro i _ hne
            rw [dot_smul_left, hprev_orth i l' hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ l') h
        rw [hsum, mu, div_mul_cancel₀ _ (ne_of_gt (normSq_pos_of_ne_zero (hprev_ne l'))), sub_self]
      exact ⟨hspan, hne0, horth⟩
  intro j
  exact (hmain j.val j.isLt).2

lemma gs_orthog_ne (B : Basis k) (hdet : B.det ≠ 0) {i j : Fin k} (hne : i ≠ j) :
    dot (gs B i) (gs B j) = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [dot_comm]; exact (gs_orthog B hdet j).2 i hlt
  · exact (gs_orthog B hdet i).2 j hgt

lemma gs_normSq_pos (B : Basis k) (hdet : B.det ≠ 0) (j : Fin k) : 0 < normSq (gs B j) :=
  normSq_pos_of_ne_zero (gs_orthog B hdet j).1

lemma col_eq_gs_add (B : Basis k) (j : Fin k) :
    col B j = gs B j + ∑ l : Fin j.val, mu B j ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ •
      gs B ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ := by
  rw [gs_eq, sub_add_cancel]

lemma dot_col_gs_eq_zero_of_lt (B : Basis k) (hdet : B.det ≠ 0) {i j : Fin k} (hij : i.val < j.val) :
    dot (col B i) (gs B j) = 0 := by
  rw [col_eq_gs_add, dot_add_left, dot_sum_left]
  have h1 : dot (gs B i) (gs B j) = 0 := gs_orthog_ne B hdet (fun h => by subst h; omega)
  have h2 : ∑ l : Fin i.val, dot (mu B i ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ •
      gs B ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩) (gs B j) = 0 :=
    Finset.sum_eq_zero fun l _ => by
      rw [dot_smul_left, gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
  rw [h1, h2, add_zero]

lemma normSq_col_eq_gs_sum (B : Basis k) (hdet : B.det ≠ 0) (j : Fin k) :
    normSq (col B j) = normSq (gs B j) +
      ∑ l : Fin j.val, (mu B j ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩) ^ 2 *
        normSq (gs B ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩) := by
  rw [col_eq_gs_add]
  have horth : dot (gs B j) (∑ l : Fin j.val, mu B j ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩ •
      gs B ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩) = 0 := by
    rw [dot_sum_right]
    exact Finset.sum_eq_zero fun l _ => by
      rw [dot_smul_right, gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
  rw [normSq_add_orthog horth]
  congr 1
  unfold normSq
  rw [dot_sum_left]
  apply Finset.sum_congr rfl
  intro l _
  rw [dot_sum_right, Finset.sum_eq_single l]
  · rw [dot_smul_left, dot_smul_right]; ring
  · intro l' _ hne
    rw [dot_smul_left, dot_smul_right,
        gs_orthog_ne B hdet (by intro h; exact hne (Fin.ext (congrArg Fin.val h).symm)), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h

lemma normSq_gs_le_col (B : Basis k) (hdet : B.det ≠ 0) (j : Fin k) :
    normSq (gs B j) ≤ normSq (col B j) := by
  rw [normSq_col_eq_gs_sum B hdet j]
  have hnonneg : 0 ≤ ∑ l : Fin j.val, (mu B j ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩) ^ 2 *
      normSq (gs B ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)
  linarith

/-! ## Residual properties -/

lemma res_zero (B : Basis k) (i : Fin k) : res B 0 i = col B i := by
  simp [res]

lemma res_succ (B : Basis k) {p : Nat} (hp : p < k) (i : Fin k) :
    res B (p + 1) i = res B p i - mu B i ⟨p, hp⟩ • gs B ⟨p, hp⟩ := by
  unfold res
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hp, dite_true]
  abel

lemma dot_res_gs_eq_zero (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) (i : Fin k)
    (l : Fin p) : dot (res B p i) (gs B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) = 0 := by
  unfold res
  rw [dot_sub_left, dot_sum_left]
  have hsum : ∑ t : Fin p, dot (if ht : t.val < k then mu B i ⟨t.val, ht⟩ • gs B ⟨t.val, ht⟩ else 0)
      (gs B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) =
      mu B i ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩ * normSq (gs B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) := by
    rw [Finset.sum_eq_single l]
    · have hl : l.val < k := Nat.lt_of_lt_of_le l.isLt hp
      simp only [hl, dite_true, dot_smul_left]; rfl
    · intro t _ hne
      have ht : t.val < k := Nat.lt_of_lt_of_le t.isLt hp
      simp only [ht, dite_true, dot_smul_left]
      rw [gs_orthog_ne B hdet (by intro h; exact hne (Fin.ext (by simpa using congrArg Fin.val h))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsum, mu, div_mul_cancel₀ _ (ne_of_gt (gs_normSq_pos B hdet _)), sub_self]

lemma dot_res_col_eq_zero (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) (i : Fin k)
    (l : Fin p) : dot (res B p i) (col B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) = 0 := by
  rw [col_eq_gs_add, dot_add_right, dot_sum_right]
  rw [dot_res_gs_eq_zero B hdet hp i l, zero_add]
  exact Finset.sum_eq_zero fun t _ => by
    rw [dot_smul_right]
    have hlt : t.val < p := Nat.lt_trans t.isLt l.isLt
    rw [dot_res_gs_eq_zero B hdet hp i ⟨t.val, hlt⟩, mul_zero]

lemma dot_res_res_eq_dot_res_col (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) (i j : Fin k) :
    dot (res B p i) (res B p j) = dot (res B p i) (col B j) := by
  conv_lhs => arg 2; unfold res
  rw [dot_sub_right, dot_sum_right]
  have h0 : ∑ l : Fin p, dot (res B p i) (if hl : l.val < k then mu B j ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => by
      have hl : l.val < k := Nat.lt_of_lt_of_le l.isLt hp
      simp only [hl, dite_true, dot_smul_right, dot_res_gs_eq_zero B hdet hp i l, mul_zero]
  rw [h0, sub_zero]

lemma normSq_res_le_col (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) (i : Fin k) :
    normSq (res B p i) ≤ normSq (col B i) := by
  have hproj : col B i = res B p i + ∑ l : Fin p, if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0 := by
    unfold res; abel
  have horth : dot (res B p i) (∑ l : Fin p, if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0) = 0 := by
    rw [dot_sum_right]
    exact Finset.sum_eq_zero fun l _ => by
      have hl : l.val < k := Nat.lt_of_lt_of_le l.isLt hp
      simp only [hl, dite_true, dot_smul_right, dot_res_gs_eq_zero B hdet hp i l, mul_zero]
  rw [hproj, normSq_add_orthog horth]
  linarith [normSq_nonneg (∑ l : Fin p, if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0)]

lemma dot_res_succ (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p < k) (i j : Fin k) :
    dot (res B (p + 1) i) (res B (p + 1) j) =
      dot (res B p i) (res B p j) -
        dot (res B p i) (gs B ⟨p, hp⟩) * dot (res B p j) (gs B ⟨p, hp⟩) / normSq (gs B ⟨p, hp⟩) := by
  rw [res_succ B hp i, res_succ B hp j]
  have hpi : dot (res B p i) (gs B ⟨p, hp⟩) = dot (col B i) (gs B ⟨p, hp⟩) := by
    unfold res
    rw [dot_sub_left, dot_sum_left]
    have h0 : ∑ l : Fin p, dot (if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0) (gs B ⟨p, hp⟩) = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hl : l.val < k := Nat.lt_trans l.isLt hp
        simp only [hl, dite_true, dot_smul_left]
        rw [gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
    rw [h0, sub_zero]
  have hpj : dot (res B p j) (gs B ⟨p, hp⟩) = dot (col B j) (gs B ⟨p, hp⟩) := by
    unfold res
    rw [dot_sub_left, dot_sum_left]
    have h0 : ∑ l : Fin p, dot (if hl : l.val < k then mu B j ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0) (gs B ⟨p, hp⟩) = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hl : l.val < k := Nat.lt_trans l.isLt hp
        simp only [hl, dite_true, dot_smul_left]
        rw [gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
    rw [h0, sub_zero]
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_smul_right, dot_smul_left, dot_comm (gs B ⟨p, hp⟩) (res B p j)]
  have hne : normSq (gs B ⟨p, hp⟩) ≠ 0 := ne_of_gt (gs_normSq_pos B hdet _)
  rw [hpi, hpj]
  unfold mu normSq
  field_simp [hne]
  ring

/-! ## Exact Integer Gram Minors and Bareiss Minors -/

/-- The `p × p` leading principal Gram matrix `G_p` over `ℤ`. -/
def gramMatrix (B : Basis k) (p : Nat) (hp : p ≤ k) : Matrix (Fin p) (Fin p) Int :=
  fun i j => ∑ r : Fin k, B r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩ *
                          B r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hp⟩

/-- Leading `p × p` integer Gram determinant `d_p = det(G_p)`. -/
def gramDet (B : Basis k) (p : Nat) : Int :=
  if hp : p ≤ k then (gramMatrix B p hp).det else 0

/-- The `(p + 1) × (p + 1)` bordered Gram submatrix `G[{0..p-1, i}, {0..p-1, j}]` over `ℤ`. -/
def borderedGram (B : Basis k) (p : Nat) (hp : p ≤ k) (i j : Fin k) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) Int :=
  fun r c =>
    let ri : Fin k := if hr : r.val < p then ⟨r.val, Nat.lt_of_lt_of_le hr hp⟩ else i
    let cj : Fin k := if hc : c.val < p then ⟨c.val, Nat.lt_of_lt_of_le hc hp⟩ else j
    ∑ t : Fin k, B t ri * B t cj

/-- Exact integer Bareiss minor `M^{(p)}[i, j] = det(G[{0..p-1, i}, {0..p-1, j}])`. -/
def bareissInt (B : Basis k) (p : Nat) (i j : Fin k) : Int :=
  if hp : p ≤ k then (borderedGram B p hp i j).det else 0

/-- Helper: determinant of a `(p+1)×(p+1)` real matrix whose last row equals
    `∑_{l<p} c_l • row_l + (0, ..., 0, α)` equals `α * det(top-left p×p)`. -/
private lemma det_bordered_real {p : Nat} (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (c : Fin p → ℝ) (α : ℝ)
    (hrow : ∀ colIdx : Fin (p + 1),
      A (Fin.last p) colIdx - ∑ l : Fin p, c l * A l.castSucc colIdx =
        if colIdx = Fin.last p then α else 0) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det * α := by
  -- Use induction / row update: replace row `Fin.last p` with `A (Fin.last p) - ∑ c_l * A l.castSucc`
  -- Wait: subtracting linear combination of other rows preserves determinant!
  -- Build a chain of updates or factor as L * A where L is unit lower-triangular!
  let L : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun r s => if r = s then 1 else if r = Fin.last p then
      if hs : s.val < p then -c ⟨s.val, hs⟩ else 0
    else 0
  have hLtri : L.BlockTriangular OrderDual.toDual := by
    intro r s hrs
    have hlt : r < s := hrs
    have hne : r ≠ s := ne_of_lt hlt
    have hrnot : r ≠ Fin.last p := by
      intro h; subst h; exact absurd hlt (not_lt.mpr (Fin.le_last s))
    simp [L, hne, hrnot]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hLtri]
    exact Finset.prod_eq_one fun r _ => by simp [L]
  let B' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := L * A
  have hBdet : B'.det = A.det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  have hBtop : ∀ (r : Fin p) (s : Fin (p + 1)), B' r.castSucc s = A r.castSucc s := by
    intro r s
    simp only [B', Matrix.mul_apply]
    rw [Finset.sum_eq_single r.castSucc]
    · simp [L]
    · intro t _ hne
      have hrnot : r.castSucc ≠ Fin.last p := Fin.castSucc_ne_last r
      simp [L, hne.symm, hrnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBlast : ∀ s : Fin (p + 1), B' (Fin.last p) s = if s = Fin.last p then α else 0 := by
    intro s
    rw [← hrow s]
    simp only [B', Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h1 : L (Fin.last p) (Fin.last p) = 1 := by simp [L]
    rw [h1, one_mul]
    have hsum : ∑ l : Fin p, L (Fin.last p) l.castSucc * A l.castSucc s =
        - ∑ l : Fin p, c l * A l.castSucc s := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      have hne : Fin.last p ≠ l.castSucc := (Fin.castSucc_ne_last l).symm
      simp [L, hne, l.isLt]
    rw [hsum]
    ring
  rw [← hBdet, Matrix.det_succ_row B' (Fin.last p)]
  rw [Finset.sum_eq_single (Fin.last p)]
  · rw [hBlast (Fin.last p), if_pos rfl]
    have hsign : (-1 : ℝ) ^ ((Fin.last p : Nat) + (Fin.last p : Nat)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul, mul_comm]
    congr 1
    apply congrArg Matrix.det
    ext r s
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    exact hBtop r s.castSucc
  · intro s _ hne
    rw [hBlast s, if_neg hne, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every residual `res B p i` is `col B i` minus a linear combination of `col B 0, ..., col B (p-1)`. -/
lemma res_eq_col_sub_lincomb (B : Basis k) :
    ∀ (p : Nat) (_ : p ≤ k) (i : Fin k),
      ∃ c : Fin p → ℝ,
        res B p i = col B i - ∑ l : Fin p, c l • col B ⟨l.val, Nat.lt_of_lt_of_le l.isLt ‹p ≤ k›⟩ := by
  intro p
  induction p with
  | zero =>
    intro _ i
    exact ⟨fun l => Fin.elim0 l, by simp [res]⟩
  | succ q ih =>
    intro hq i
    have hqlt : q < k := hq
    obtain ⟨ci, hci⟩ := ih (by omega) i
    obtain ⟨cq, hcq⟩ := ih (by omega) ⟨q, hqlt⟩
    rw [← gs_eq_res B ⟨q, hqlt⟩] at hcq
    let α := mu B i ⟨q, hqlt⟩
    refine ⟨Fin.snoc (fun l : Fin q => ci l - α * cq l) α, ?_⟩
    rw [res_succ B hqlt i, hci, hcq]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc, α]
    ring

/-- The master Bareiss-Gram-Schmidt identity:
    `(bareissInt B p i j : ℝ) = (gramDet B p : ℝ) * dot (res B p i) (res B p j)`. -/
theorem bareissInt_eq_gramDet_mul_dot (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k)
    (i j : Fin k) :
    (bareissInt B p i j : ℝ) = (gramDet B p : ℝ) * dot (res B p i) (res B p j) := by
  simp only [bareissInt, gramDet, hp, dite_true]
  let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := (borderedGram B p hp i j).map (Int.cast : Int → ℝ)
  have hAdet : ((borderedGram B p hp i j).det : ℝ) = A.det := by
    simpa [A] using (RingHom.map_det (Int.castRingHom ℝ) (borderedGram B p hp i j))
  have hGdet : ((gramMatrix B p hp).det : ℝ) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ) (gramMatrix B p hp)
    change ((gramMatrix B p hp).det : ℝ) = ((gramMatrix B p hp).map (Int.cast : Int → ℝ)).det at hmap
    rw [hmap]
    congr 1; ext r s
    simp [A, borderedGram, gramMatrix, r.isLt, s.isLt]
  obtain ⟨c, hc⟩ := res_eq_col_sub_lincomb B p hp i
  rw [hAdet, hGdet]
  apply det_bordered_real A c (dot (res B p i) (res B p j))
  intro colIdx
  have hA_eq : ∀ (rIdx : Fin (p + 1)),
      A rIdx colIdx = dot (col B (if hr : rIdx.val < p then ⟨rIdx.val, Nat.lt_of_lt_of_le hr hp⟩ else i))
                          (col B (if hcol : colIdx.val < p then ⟨colIdx.val, Nat.lt_of_lt_of_le hcol hp⟩ else j)) := by
    intro rIdx
    simp [A, borderedGram, dot, col, Int.cast_sum, Int.cast_mul]
  let vCol : Fin k → ℝ := col B (if hcol : colIdx.val < p then ⟨colIdx.val, Nat.lt_of_lt_of_le hcol hp⟩ else j)
  have hlast : A (Fin.last p) colIdx = dot (col B i) vCol := by
    rw [hA_eq (Fin.last p)]; simp [vCol]
  have hrow_l : ∀ l : Fin p, A l.castSucc colIdx = dot (col B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) vCol := by
    intro l; rw [hA_eq l.castSucc]; simp [l.isLt, vCol]
  have hdiff : A (Fin.last p) colIdx - ∑ l : Fin p, c l * A l.castSucc colIdx = dot (res B p i) vCol := by
    rw [hc, dot_sub_left, dot_sum_left, hlast]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [dot_smul_left, hrow_l l]
  rw [hdiff]
  by_cases hcol : colIdx = Fin.last p
  · subst hcol
    rw [if_pos rfl]
    have hv : vCol = col B j := by simp [vCol]
    rw [hv, dot_res_res_eq_dot_res_col B hdet hp i j]
  · rw [if_neg hcol]
    have hlt : colIdx.val < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp colIdx.isLt) (fun h => hcol (Fin.ext h))
    have hv : vCol = col B ⟨colIdx.val, Nat.lt_of_lt_of_le hlt hp⟩ := by simp [vCol, hlt]
    rw [hv]
    exact dot_res_col_eq_zero B hdet hp i ⟨colIdx.val, hlt⟩

lemma gramDet_zero (B : Basis k) : gramDet B 0 = 1 := by
  simp [gramDet, Matrix.det_isEmpty]

lemma bareissInt_zero (B : Basis k) (i j : Fin k) :
    bareissInt B 0 i j = ∑ r : Fin k, B r i * B r j := by
  simp [bareissInt, borderedGram, Matrix.det_fin_one]

lemma bareissInt_diag (B : Basis k) {p : Nat} (hp : p < k) :
    bareissInt B p ⟨p, hp⟩ ⟨p, hp⟩ = gramDet B (p + 1) := by
  simp only [bareissInt, gramDet, show p ≤ k by omega, show p + 1 ≤ k by omega, dite_true]
  congr 1
  ext r c
  simp only [borderedGram, gramMatrix]
  have hr : (if hr : r.val < p then (⟨r.val, Nat.lt_of_lt_of_le hr (by omega)⟩ : Fin k) else ⟨p, hp⟩) =
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by omega)⟩ := by
    split_ifs with h
    · rfl
    · ext; dsimp; omega
  have hc : (if hc : c.val < p then (⟨c.val, Nat.lt_of_lt_of_le hc (by omega)⟩ : Fin k) else ⟨p, hp⟩) =
      ⟨c.val, Nat.lt_of_lt_of_le c.isLt (by omega)⟩ := by
    split_ifs with h
    · rfl
    · ext; dsimp; omega
  simp only [hr, hc]

lemma gramDet_succ_real (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p < k) :
    (gramDet B (p + 1) : ℝ) = (gramDet B p : ℝ) * normSq (gs B ⟨p, hp⟩) := by
  rw [← bareissInt_diag B hp, bareissInt_eq_gramDet_mul_dot B hdet (by omega),
      show res B p ⟨p, hp⟩ = gs B ⟨p, hp⟩ from (gs_eq_res B ⟨p, hp⟩).symm]
  rfl

lemma gramDet_eq_prod_gs (B : Basis k) (hdet : B.det ≠ 0) :
    ∀ (p : Nat) (hp : p ≤ k),
      (gramDet B p : ℝ) = ∏ l : Fin p, normSq (gs B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) := by
  intro p
  induction p with
  | zero => intro _; simp [gramDet_zero]
  | succ q ih =>
    intro hq
    rw [gramDet_succ_real B hdet hq, ih (by omega), Fin.prod_univ_castSucc]
    rfl

lemma gramDet_pos (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) :
    0 < gramDet B p := by
  have hreal : (0 : ℝ) < (gramDet B p : ℝ) := by
    rw [gramDet_eq_prod_gs B hdet p hp]
    exact Finset.prod_pos fun l _ => gs_normSq_pos B hdet _
  exact_mod_cast hreal

lemma gramDet_full (B : Basis k) : gramDet B k = B.det ^ 2 := by
  simp only [gramDet, le_refl, dite_true]
  have hG : gramMatrix B k le_rfl = B.transpose * B := by
    ext i j; simp [gramMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, sq]

lemma bareissInt_mu (B : Basis k) (hdet : B.det ≠ 0) (i j : Fin k) :
    (bareissInt B j.val i j : ℝ) = (gramDet B (j.val + 1) : ℝ) * mu B i j := by
  rw [bareissInt_eq_gramDet_mul_dot B hdet (by omega), ← gs_eq_res,
      gramDet_succ_real B hdet j.isLt, mu]
  have hdot : dot (res B j.val i) (gs B j) = dot (col B i) (gs B j) := by
    unfold res
    rw [dot_sub_left, dot_sum_left]
    have h0 : ∑ l : Fin j.val, dot (if hl : l.val < k then mu B i ⟨l.val, hl⟩ • gs B ⟨l.val, hl⟩ else 0) (gs B j) = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hl : l.val < k := Nat.lt_trans l.isLt j.isLt
        simp only [hl, dite_true, dot_smul_left]
        rw [gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
    rw [h0, sub_zero]
  rw [hdot]
  have hne : normSq (gs B j) ≠ 0 := ne_of_gt (gs_normSq_pos B hdet j)
  field_simp [hne]

/-- Exact integer Bareiss elimination recurrence! -/
theorem bareissInt_step (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p < k) (i j : Fin k) :
    gramDet B p * bareissInt B (p + 1) i j =
      bareissInt B p ⟨p, hp⟩ ⟨p, hp⟩ * bareissInt B p i j -
      bareissInt B p i ⟨p, hp⟩ * bareissInt B p ⟨p, hp⟩ j := by
  have hreal : ((gramDet B p * bareissInt B (p + 1) i j : Int) : ℝ) =
      ((bareissInt B p ⟨p, hp⟩ ⟨p, hp⟩ * bareissInt B p i j -
        bareissInt B p i ⟨p, hp⟩ * bareissInt B p ⟨p, hp⟩ j : Int) : ℝ) := by
    push_cast
    rw [bareissInt_eq_gramDet_mul_dot B hdet (by omega) i j,
        bareissInt_diag B hp,
        bareissInt_eq_gramDet_mul_dot B hdet (by omega) i j,
        bareissInt_eq_gramDet_mul_dot B hdet (by omega) i ⟨p, hp⟩,
        bareissInt_eq_gramDet_mul_dot B hdet (by omega) ⟨p, hp⟩ j,
        gramDet_succ_real B hdet hp,
        dot_res_succ B hdet hp i j,
        ← gs_eq_res B ⟨p, hp⟩,
        dot_comm (gs B ⟨p, hp⟩) (res B p j)]
    have hne : normSq (gs B ⟨p, hp⟩) ≠ 0 := ne_of_gt (gs_normSq_pos B hdet _)
    field_simp [hne]
  exact_mod_cast hreal

/-- Exact Cauchy-Schwarz magnitude bound on every Bareiss minor `M^{(p)}[i, j]`. -/
theorem bareissInt_abs_le (B : Basis k) (hdet : B.det ≠ 0) {p : Nat} (hp : p ≤ k) (i j : Fin k) :
    |(bareissInt B p i j : ℝ)| ≤
      (gramDet B p : ℝ) * Real.sqrt (normSq (col B i) * normSq (col B j)) := by
  rw [bareissInt_eq_gramDet_mul_dot B hdet hp i j, abs_mul]
  have hdpos : (0 : ℝ) < (gramDet B p : ℝ) := by exact_mod_cast gramDet_pos B hdet hp
  rw [abs_of_pos hdpos]
  apply mul_le_mul_of_nonneg_left _ hdpos.le
  calc |dot (res B p i) (res B p j)|
      ≤ Real.sqrt (normSq (res B p i) * normSq (res B p j)) := abs_dot_le_sqrt _ _
    _ ≤ Real.sqrt (normSq (col B i) * normSq (col B j)) :=
        Real.sqrt_le_sqrt (mul_le_mul (normSq_res_le_col B hdet hp i) (normSq_res_le_col B hdet hp j)
          (normSq_nonneg _) (normSq_nonneg _))

/-- Final Bareiss matrix `M_final B i j`:
    at `(i, j)` with `j ≤ i`, stores `bareissInt B j.val i j` (so diagonal `M[j, j] = d_{j+1}`
    and lower triangle `M[i, j] = λ_{i, j} = d_{j+1} * μ_{i, j}`). -/
def bareissFinal (B : Basis k) (i j : Fin k) : Int :=
  bareissInt B (min i.val j.val) i j

lemma bareissFinal_diag (B : Basis k) (j : Fin k) :
    bareissFinal B j j = gramDet B (j.val + 1) := by
  simp [bareissFinal, bareissInt_diag B j.isLt]

lemma bareissFinal_lower (B : Basis k) {i j : Fin k} (hji : j.val ≤ i.val) :
    bareissFinal B i j = bareissInt B j.val i j := by
  simp [bareissFinal, Nat.min_eq_right hji]

/-! ## Unimodular Basis Operations (Size Reduction & Column Swap) -/

/-- Replace column `m` by `b_m - q * b_j`. -/
def sizeReduceCol (B : Basis k) (m j : Fin k) (q : Int) : Basis k :=
  fun r c => if c = m then B r m - q * B r j else B r c

/-- Swap columns `m - 1` and `m`. -/
def swapCols (B : Basis k) (m1 m2 : Fin k) : Basis k :=
  fun r c => if c = m1 then B r m2 else if c = m2 then B r m1 else B r c

lemma det_sizeReduceCol (B : Basis k) {m j : Fin k} (hjm : j ≠ m) (q : Int) :
    (sizeReduceCol B m j q).det = B.det := by
  have h : sizeReduceCol B m j q = B.updateCol m ((fun r => B r m) + (-q) • (fun r => B r j)) := by
    ext r c
    by_cases hc : c = m
    · subst hc; simp [sizeReduceCol, Matrix.updateCol_self]; ring
    · simp [sizeReduceCol, Matrix.updateCol_ne hc, hc]
  rw [h, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have hzero : (B.updateCol m (fun r => B r j)).det = 0 :=
    Matrix.det_zero_of_column_eq hjm.symm (by intro r; simp [Matrix.updateCol_self, Matrix.updateCol_ne hjm])
  rw [hzero, mul_zero, add_zero]
  congr 1; ext r c
  by_cases hc : c = m
  · subst hc; simp [Matrix.updateCol_self]
  · simp [Matrix.updateCol_ne hc]

lemma det_swapCols (B : Basis k) {m1 m2 : Fin k} (hne : m1 ≠ m2) :
    (swapCols B m1 m2).det = -B.det := by
  have h : swapCols B m1 m2 = B.submatrix id (Equiv.swap m1 m2) := by
    ext r c
    simp only [swapCols, Matrix.submatrix_apply, id_eq]
    by_cases h1 : c = m1
    · subst h1; simp [Equiv.swap_apply_left]
    · by_cases h2 : c = m2
      · subst h2; simp [h1, Equiv.swap_apply_right]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [h, Matrix.det_permute', Equiv.Perm.sign_swap hne]
  simp

lemma inLattice_sizeReduceCol {B : Basis k} {m j : Fin k} (hjm : j ≠ m) (q : Int) {v : Vector k}
    (hv : InLattice (sizeReduceCol B m j q) v) : InLattice B v := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨fun t => if t = j then c j - q * c m else c t, fun r => ?_⟩
  rw [hc r]
  have hsplit : ∑ t : Fin k, sizeReduceCol B m j q r t * c t =
      ∑ t : Fin k, (B r t * c t - if t = m then q * B r j * c m else 0) := by
    apply Finset.sum_congr rfl; intro t _
    by_cases htm : t = m
    · subst htm; simp [sizeReduceCol]; ring
    · simp [sizeReduceCol, htm]
  rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ t : Fin k, (if t = m then q * B r j * c m else 0) = q * B r j * c m := by simp
  rw [h1]
  have hrhs : ∑ t : Fin k, B r t * (if t = j then c j - q * c m else c t) =
      ∑ t : Fin k, (B r t * c t - if t = j then q * B r j * c m else 0) := by
    apply Finset.sum_congr rfl; intro t _
    by_cases htj : t = j
    · subst htj; simp; ring
    · simp [htj]
  rw [hrhs, Finset.sum_sub_distrib]
  have h2 : ∑ t : Fin k, (if t = j then q * B r j * c m else 0) = q * B r j * c m := by simp
  rw [h2]

lemma inLattice_swapCols {B : Basis k} {m1 m2 : Fin k} {v : Vector k}
    (hv : InLattice (swapCols B m1 m2) v) : InLattice B v := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨fun t => c (Equiv.swap m1 m2 t), fun r => ?_⟩
  rw [hc r]
  rw [← Equiv.sum_comp (Equiv.swap m1 m2)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : t = m1
  · subst h1; simp [swapCols, Equiv.swap_apply_left]
    by_cases h12 : m2 = t
    · subst h12; simp
    · simp [h12]
  · by_cases h2 : t = m2
    · subst h2; simp [swapCols, h1, Equiv.swap_apply_right]
    · simp [swapCols, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma col_sizeReduceCol_ne (B : Basis k) {m j c : Fin k} (hcm : c ≠ m) (q : Int) :
    col (sizeReduceCol B m j q) c = col B c := by
  funext r; simp [col, sizeReduceCol, hcm]

lemma col_sizeReduceCol_self (B : Basis k) (m j : Fin k) (q : Int) :
    col (sizeReduceCol B m j q) m = col B m - (q : ℝ) • col B j := by
  funext r; simp [col, sizeReduceCol]

/-- Size reduction `b_m := b_m - q * b_j` (`j < m`) leaves ALL Gram-Schmidt vectors `gs` unchanged! -/
theorem gs_sizeReduceCol (B : Basis k) (hdet : B.det ≠ 0) {m j : Fin k} (hjm : j.val < m.val) (q : Int) :
    ∀ l : Fin k, gs (sizeReduceCol B m j q) l = gs B l := by
  let B' := sizeReduceCol B m j q
  have hdet' : B'.det ≠ 0 := by rw [det_sizeReduceCol B (fun h => by subst h; omega) q]; exact hdet
  have haux : ∀ n (hn : n < k), gs B' ⟨n, hn⟩ = gs B ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let l : Fin k := ⟨n, hn⟩
      by_cases hlm : l = m
      · subst hlm
        rw [gs_eq B' l, gs_eq B l, col_sizeReduceCol_self B l j q]
        have hprev : ∀ t : Fin l.val, gs B' ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ =
            gs B ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ :=
          fun t => ih t.val t.isLt (Nat.lt_trans t.isLt l.isLt)
        have hmu : ∀ t : Fin l.val,
            mu B' l ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ =
              mu B l ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ -
                (q : ℝ) * mu B j ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ := by
          intro t
          simp only [mu, B', col_sizeReduceCol_self, hprev t, dot_sub_left, dot_smul_left, sub_div, mul_div_assoc]
        have hsum : ∑ t : Fin l.val, mu B' l ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ •
              gs B' ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ =
            (∑ t : Fin l.val, mu B l ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ •
              gs B ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩) -
            (q : ℝ) • col B j := by
          have hcolj : col B j = ∑ t : Fin l.val, mu B j ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ •
              gs B ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ := by
            rw [col_eq_gs_add B j]
            -- Split sum over Fin l.val into t = j, t < j, t > j!
            funext r
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            let j' : Fin l.val := ⟨j.val, hjm⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j')]
            have hjmu : mu B j j = 1 := by
              unfold mu
              rw [col_eq_gs_add, dot_add_left, dot_sum_left]
              have h0 : ∑ t : Fin j.val, dot (mu B j ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩ •
                  gs B ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩) (gs B j) = 0 :=
                Finset.sum_eq_zero fun t _ => by
                  rw [dot_smul_left, gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
              rw [h0, add_zero]
              exact div_self (ne_of_gt (gs_normSq_pos B hdet j))
            simp only [j', hjmu, one_mul]
            congr 1
            have hsub : ∑ t ∈ (Finset.univ : Finset (Fin l.val)).erase j',
                mu B j ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ * gs B ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ r =
              ∑ t ∈ (Finset.univ : Finset (Fin l.val)).filter (fun t => t.val < j.val),
                mu B j ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ * gs B ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ r := by
              symm
              apply Finset.sum_subset
              · intro t ht
                have hlt : t.val < j.val := (Finset.mem_filter.mp ht).2
                exact Finset.mem_erase.mpr ⟨by intro h; subst h; dsimp [j'] at hlt; omega, Finset.mem_univ t⟩
              · intro t ht hnot
                have hne : t ≠ j' := (Finset.mem_erase.mp ht).1
                have hge : j.val ≤ t.val := by
                  have := Finset.mem_filter.not.mp hnot
                  simp only [Finset.mem_univ, true_and, not_lt] at this
                  exact this
                have hgt : j.val < t.val := lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
                have hmu0 : mu B j ⟨t.val, Nat.lt_trans t.isLt l.isLt⟩ = 0 := by
                  unfold mu; rw [dot_col_gs_eq_zero_of_lt B hdet hgt, zero_div]
                rw [hmu0, zero_mul]
            rw [hsub]
            refine Finset.sum_bij (fun (t : Fin j.val) _ => (⟨t.val, Nat.lt_trans t.isLt hjm⟩ : Fin l.val)) ?_ ?_ ?_ ?_
            · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
            · intro t1 _ t2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro t ht
              have hlt : t.val < j.val := (Finset.mem_filter.mp ht).2
              exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, rfl⟩
            · intro t _; rfl
          rw [hcolj]
          funext r
          simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hprev, hmu, sub_mul,
            Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [hsum]; abel
      · rw [gs_eq B' l, gs_eq B l, col_sizeReduceCol_ne B hlm q]
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        have hpt := ih t.val t.isLt (Nat.lt_trans t.isLt hn)
        simp only [mu, B', col_sizeReduceCol_ne B hlm q, hpt]
  intro l
  exact haux l.val l.isLt

lemma gramDet_sizeReduceCol (B : Basis k) (hdet : B.det ≠ 0) {m j : Fin k} (hjm : j.val < m.val)
    (q : Int) (p : Nat) (hp : p ≤ k) :
    gramDet (sizeReduceCol B m j q) p = gramDet B p := by
  have hdet' : (sizeReduceCol B m j q).det ≠ 0 := by
    rw [det_sizeReduceCol B (fun h => by subst h; omega) q]; exact hdet
  have hreal : ((gramDet (sizeReduceCol B m j q) p : Int) : ℝ) = (gramDet B p : ℝ) := by
    rw [gramDet_eq_prod_gs _ hdet' p hp, gramDet_eq_prod_gs B hdet p hp]
    apply Finset.prod_congr rfl; intro l _
    rw [gs_sizeReduceCol B hdet hjm q]
  exact_mod_cast hreal

lemma mu_sizeReduceCol_ne (B : Basis k) (hdet : B.det ≠ 0) {m j i l : Fin k}
    (hjm : j.val < m.val) (him : i ≠ m) (q : Int) :
    mu (sizeReduceCol B m j q) i l = mu B i l := by
  simp only [mu, col_sizeReduceCol_ne B him q, gs_sizeReduceCol B hdet hjm q]

lemma mu_sizeReduceCol_self (B : Basis k) (hdet : B.det ≠ 0) {m j l : Fin k}
    (hjm : j.val < m.val) (q : Int) :
    mu (sizeReduceCol B m j q) m l = mu B m l - (q : ℝ) * mu B j l := by
  simp only [mu, col_sizeReduceCol_self, gs_sizeReduceCol B hdet hjm q,
    dot_sub_left, dot_smul_left, sub_div, mul_div_assoc]

lemma mu_self (B : Basis k) (hdet : B.det ≠ 0) (j : Fin k) : mu B j j = 1 := by
  unfold mu
  rw [col_eq_gs_add, dot_add_left, dot_sum_left]
  have h0 : ∑ t : Fin j.val, dot (mu B j ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩ •
      gs B ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩) (gs B j) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [dot_smul_left, gs_orthog_ne B hdet (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
  rw [h0, add_zero]
  exact div_self (ne_of_gt (gs_normSq_pos B hdet j))

lemma mu_eq_zero_of_lt (B : Basis k) (hdet : B.det ≠ 0) {i j : Fin k} (hij : i.val < j.val) :
    mu B i j = 0 := by
  unfold mu; rw [dot_col_gs_eq_zero_of_lt B hdet hij, zero_div]

/-- Exact update of `bareissFinal` under size reduction `b_m := b_m - q * b_j` (`j < m`)! -/
theorem bareissFinal_sizeReduceCol (B : Basis k) (hdet : B.det ≠ 0) {m j : Fin k}
    (hjm : j.val < m.val) (q : Int) :
    let B' := sizeReduceCol B m j q
    (∀ i : Fin k, bareissFinal B' i i = bareissFinal B i i) ∧
    (∀ i l : Fin k, l.val < i.val → i ≠ m → bareissFinal B' i l = bareissFinal B i l) ∧
    (∀ l : Fin k, j.val < l.val → l.val < m.val → bareissFinal B' m l = bareissFinal B m l) ∧
    bareissFinal B' m j = bareissFinal B m j - q * bareissFinal B j j ∧
    (∀ l : Fin k, l.val < j.val → bareissFinal B' m l = bareissFinal B m l - q * bareissFinal B j l) := by
  dsimp only
  have hdet' : (sizeReduceCol B m j q).det ≠ 0 := by
    rw [det_sizeReduceCol B (fun h => by subst h; omega) q]; exact hdet
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [bareissFinal_diag, bareissFinal_diag, gramDet_sizeReduceCol B hdet hjm q _ (by omega)]
  · intro i l hli him
    have hreal : ((bareissFinal (sizeReduceCol B m j q) i l : Int) : ℝ) = (bareissFinal B i l : ℝ) := by
      rw [bareissFinal_lower _ hli.le, bareissFinal_lower _ hli.le,
          bareissInt_mu _ hdet' i l, bareissInt_mu B hdet i l,
          gramDet_sizeReduceCol B hdet hjm q _ (by omega),
          mu_sizeReduceCol_ne B hdet hjm him q]
    exact_mod_cast hreal
  · intro l hjl hlm
    have hreal : ((bareissFinal (sizeReduceCol B m j q) m l : Int) : ℝ) = (bareissFinal B m l : ℝ) := by
      rw [bareissFinal_lower _ hlm.le, bareissFinal_lower _ hlm.le,
          bareissInt_mu _ hdet' m l, bareissInt_mu B hdet m l,
          gramDet_sizeReduceCol B hdet hjm q _ (by omega),
          mu_sizeReduceCol_self B hdet hjm q,
          mu_eq_zero_of_lt B hdet hjl]
      ring
    exact_mod_cast hreal
  · have hreal : ((bareissFinal (sizeReduceCol B m j q) m j : Int) : ℝ) =
        ((bareissFinal B m j - q * bareissFinal B j j : Int) : ℝ) := by
      push_cast
      rw [bareissFinal_lower _ hjm.le, bareissFinal_lower _ hjm.le, bareissFinal_diag,
          bareissInt_mu _ hdet' m j, bareissInt_mu B hdet m j,
          gramDet_sizeReduceCol B hdet hjm q _ (by omega),
          mu_sizeReduceCol_self B hdet hjm q, mu_self B hdet j]
      ring
    exact_mod_cast hreal
  · intro l hlj
    have hlm : l.val < m.val := Nat.lt_trans hlj hjm
    have hreal : ((bareissFinal (sizeReduceCol B m j q) m l : Int) : ℝ) =
        ((bareissFinal B m l - q * bareissFinal B j l : Int) : ℝ) := by
      push_cast
      rw [bareissFinal_lower _ hlm.le, bareissFinal_lower _ hlm.le, bareissFinal_lower _ hlj.le,
          bareissInt_mu _ hdet' m l, bareissInt_mu B hdet m l, bareissInt_mu B hdet j l,
          gramDet_sizeReduceCol B hdet hjm q _ (by omega),
          mu_sizeReduceCol_self B hdet hjm q]
      ring
    exact_mod_cast hreal

/-! ## Lovász Swap Analysis, Potential Decrease, and LLL Bounds -/

/-- The LLL potential `D(B) = ∏_{p=1}^{k-1} d_p` (positive integer). -/
def lllPotential (B : Basis k) : Int :=
  ∏ p : Fin (k - 1), gramDet B (p.val + 1)

lemma lllPotential_pos (B : Basis k) (hdet : B.det ≠ 0) : 0 < lllPotential B :=
  Finset.prod_pos fun p _ => gramDet_pos B hdet (by omega)

/-- Effect of swapping adjacent columns `m - 1` and `m` on `gramDet` and `normSq (gs ...)`. -/
theorem swapCols_adj_gramDet (B : Basis k) (hdet : B.det ≠ 0) {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    let B' := swapCols B m1 m2
    (∀ p : Nat, p ≤ k → p ≠ m → gramDet B' p = gramDet B p) ∧
    (gramDet B' m : ℝ) = (gramDet B (m - 1) : ℝ) *
      (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) ∧
    (∀ l : Fin k, l ≠ m1 → l ≠ m2 → normSq (gs B' l) = normSq (gs B l)) ∧
    normSq (gs B' m1) = normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1) ∧
    normSq (gs B' m1) * normSq (gs B' m2) = normSq (gs B m1) * normSq (gs B m2) := by
  intro m1 m2 B'
  have hne : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
  have hdet' : B'.det ≠ 0 := by rw [det_swapCols B hne]; exact neg_ne_zero.mpr hdet
  -- Step 1: For p < m, the first p columns of B' are identical to B, so gramMatrix B' p = gramMatrix B p.
  -- For p > m, the first p columns of B' are a swap permutation of the first p columns of B,
  -- so gramMatrix B' p = P^T (gramMatrix B p) P, hence det is identical!
  have hgram_ne : ∀ p : Nat, p ≤ k → p ≠ m → gramDet B' p = gramDet B p := by
    intro p hp hpm
    simp only [gramDet, hp, dite_true]
    by_cases hlt : p < m
    · congr 1; ext i j
      have hi1 : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩ : Fin k) ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m1] at this; omega
      have hi2 : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩ : Fin k) ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m2] at this; omega
      have hj1 : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hp⟩ : Fin k) ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m1] at this; omega
      have hj2 : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hp⟩ : Fin k) ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m2] at this; omega
      simp [gramMatrix, B', swapCols, hi1, hi2, hj1, hj2]
    · have hgt : m < p := by omega
      let a1 : Fin p := ⟨m - 1, by omega⟩
      let a2 : Fin p := ⟨m, hgt⟩
      let σ : Equiv.Perm (Fin p) := Equiv.swap a1 a2
      have hsub : gramMatrix B' p hp = (gramMatrix B p hp).submatrix σ σ := by
        ext i j
        simp only [gramMatrix, Matrix.submatrix_apply, B', swapCols]
        apply Finset.sum_congr rfl; intro r _
        have hcol : ∀ t : Fin p,
            (if (⟨t.val, Nat.lt_of_lt_of_le t.isLt hp⟩ : Fin k) = m1 then B r m2
             else if (⟨t.val, Nat.lt_of_lt_of_le t.isLt hp⟩ : Fin k) = m2 then B r m1
             else B r ⟨t.val, Nat.lt_of_lt_of_le t.isLt hp⟩) =
            B r ⟨(σ t).val, Nat.lt_of_lt_of_le (σ t).isLt hp⟩ := by
          intro t
          by_cases ht1 : t = a1
          · subst ht1
            have : (⟨(a1 : Nat), Nat.lt_of_lt_of_le a1.isLt hp⟩ : Fin k) = m1 := rfl
            simp only [this, ite_true, σ, Equiv.swap_apply_left]; rfl
          · by_cases ht2 : t = a2
            · subst ht2
              have h1 : (⟨(a2 : Nat), Nat.lt_of_lt_of_le a2.isLt hp⟩ : Fin k) ≠ m1 := by
                intro h; have := congrArg Fin.val h; dsimp [a2, m1] at this; omega
              have h2 : (⟨(a2 : Nat), Nat.lt_of_lt_of_le a2.isLt hp⟩ : Fin k) = m2 := rfl
              simp only [h1, ite_false, h2, ite_true, σ, Equiv.swap_apply_right, hne.symm]; rfl
            · have h1 : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hp⟩ : Fin k) ≠ m1 := by
                intro h; exact ht1 (Fin.ext (by simpa [a1, m1] using congrArg Fin.val h))
              have h2 : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hp⟩ : Fin k) ≠ m2 := by
                intro h; exact ht2 (Fin.ext (by simpa [a2, m2] using congrArg Fin.val h))
              simp only [h1, h2, ite_false, σ, Equiv.swap_apply_of_ne_of_ne ht1 ht2]
        rw [hcol i, hcol j]
      rw [hsub]
      have hdet_sub : ((gramMatrix B p hp).submatrix σ σ).det =
          (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) * (gramMatrix B p hp).det := by
        have h1 : ((gramMatrix B p hp).submatrix σ σ) = ((gramMatrix B p hp).submatrix id σ).submatrix σ id := rfl
        rw [h1, Matrix.det_permute, Matrix.det_permute', ← mul_assoc]
        rfl
      have hsign : (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hdet_sub, hsign, one_mul]
  -- Step 2: gramDet B' m = bareissInt B (m - 1) m2 m2!
  have hgram_m : gramDet B' m = bareissInt B (m - 1) m2 m2 := by
    simp only [gramDet, bareissInt, show m ≤ k by omega, show m - 1 ≤ k by omega, dite_true]
    let e : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
    have hreidx : (gramMatrix B' m (by omega)).det = ((gramMatrix B' m (by omega)).submatrix e.symm e.symm).det := by
      exact (Matrix.det_submatrix_equiv_self e.symm (gramMatrix B' m (by omega))).symm
    rw [hreidx]
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, gramMatrix, borderedGram, B', swapCols]
    apply Finset.sum_congr rfl; intro r _
    have hcol : ∀ t : Fin ((m - 1) + 1),
        (if (⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩ : Fin k) = m1 then B r m2
         else if (⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩ : Fin k) = m2 then B r m1
         else B r ⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩) =
        B r (if ht : t.val < m - 1 then ⟨t.val, Nat.lt_of_lt_of_le ht (by omega)⟩ else m2) := by
      intro t
      have heval : (e.symm t).val = t.val := by simp [e]
      by_cases ht : t.val < m - 1
      · have h1 : (⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩ : Fin k) ≠ m1 := by
          intro h; have := congrArg Fin.val h; dsimp [m1] at this; omega
        have h2 : (⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩ : Fin k) ≠ m2 := by
          intro h; have := congrArg Fin.val h; dsimp [m2] at this; omega
        simp only [ht, dite_true, h1, h2, ite_false]
        exact congrArg (B r) (Fin.ext heval)
      · have heq : (⟨(e.symm t).val, Nat.lt_of_lt_of_le (e.symm t).isLt (by omega)⟩ : Fin k) = m1 := by
          ext; dsimp [m1]; omega
        simp [ht, heq]
    exact congrArg₂ (· * ·) (hcol i) (hcol j)
  -- Step 3: res B (m - 1) m2 = gs B m2 + mu B m2 m1 • gs B m1!
  have hres_m2 : res B (m - 1) m2 = gs B m2 + mu B m2 m1 • gs B m1 := by
    have h1 := res_succ B (p := m - 1) (by omega) m2
    have h2 : res B ((m - 1) + 1) m2 = gs B m2 := by
      rw [gs_eq_res]; congr 1; dsimp [m2]; omega
    rw [h2] at h1
    have hm1eq : (⟨m - 1, by omega⟩ : Fin k) = m1 := rfl
    rw [hm1eq] at h1
    rw [h1]; abel
  have hnorm_res : normSq (res B (m - 1) m2) = normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1) := by
    rw [hres_m2, normSq_add_orthog, normSq_smul]
    rw [dot_smul_right, gs_orthog_ne B hdet hne.symm, mul_zero]
  have hgram_m_real : (gramDet B' m : ℝ) = (gramDet B (m - 1) : ℝ) *
      (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
    rw [hgram_m, bareissInt_eq_gramDet_mul_dot B hdet (by omega) m2 m2]
    exact congrArg ((gramDet B (m - 1) : ℝ) * ·) hnorm_res
  -- Step 4: Deduce normSq (gs B' l) from gramDet B' (l+1) / gramDet B' l!
  have hgs_other : ∀ l : Fin k, l ≠ m1 → l ≠ m2 → normSq (gs B' l) = normSq (gs B l) := by
    intro l hl1 hl2
    have hlval1 : l.val ≠ m := by intro h; exact hl2 (Fin.ext h)
    have hlval2 : l.val + 1 ≠ m := by intro h; exact hl1 (Fin.ext (by dsimp [m1]; omega))
    have h1 := gramDet_succ_real B' hdet' l.isLt
    have h2 := gramDet_succ_real B hdet l.isLt
    rw [hgram_ne (l.val + 1) (by omega) hlval2, hgram_ne l.val (by omega) hlval1] at h1
    have hpos : (gramDet B l.val : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast gramDet_pos B hdet (by omega))
    exact mul_left_cancel₀ hpos (h1.symm.trans h2)
  have hgs_m1 : normSq (gs B' m1) = normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1) := by
    have h1 := gramDet_succ_real B' hdet' m1.isLt
    have hm1succ : m1.val + 1 = m := by dsimp [m1]; omega
    rw [hm1succ, hgram_m_real, hgram_ne m1.val (by omega) (by dsimp [m1]; omega)] at h1
    have hpos : (gramDet B (m - 1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast gramDet_pos B hdet (by omega))
    exact mul_left_cancel₀ hpos h1.symm
  have hgs_prod : normSq (gs B' m1) * normSq (gs B' m2) = normSq (gs B m1) * normSq (gs B m2) := by
    have h1 : (gramDet B' (m + 1) : ℝ) = (gramDet B' m : ℝ) * normSq (gs B' m2) :=
      gramDet_succ_real B' hdet' hmk
    have h2 : (gramDet B' m : ℝ) = (gramDet B' (m - 1) : ℝ) * normSq (gs B' m1) := by
      have := gramDet_succ_real B' hdet' m1.isLt
      simpa [show m1.val + 1 = m by dsimp [m1]; omega] using this
    have h3 : (gramDet B (m + 1) : ℝ) = (gramDet B m : ℝ) * normSq (gs B m2) :=
      gramDet_succ_real B hdet hmk
    have h4 : (gramDet B m : ℝ) = (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
      have := gramDet_succ_real B hdet m1.isLt
      simpa [show m1.val + 1 = m by dsimp [m1]; omega] using this
    rw [hgram_ne (m + 1) (by omega) (by omega)] at h1
    rw [hgram_ne (m - 1) (by omega) (by omega)] at h2
    have hpos : (gramDet B (m - 1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast gramDet_pos B hdet (by omega))
    apply mul_left_cancel₀ hpos
    rw [← mul_assoc, ← h2, ← h1, h3, h4, mul_assoc]
  exact ⟨hgram_ne, hgram_m_real, hgs_other, hgs_m1, hgs_prod⟩

/-- Under a Lovász swap when `δ_den * (d_{m+1} * d_{m-1} + λ_{m, m-1}^2) < δ_num * d_m^2`
    (with `δ_num ≤ δ_den`):
    1. Every `‖b*_l‖²` stays strictly below `C` (`2^39`),
    2. The integer potential `lllPotential` strictly shrinks by `< δ_num / δ_den`! -/
theorem lovaszSwap_step (B : Basis k) (hdet : B.det ≠ 0) {m deltaNum deltaDen : Nat}
    (hm1 : 1 ≤ m) (hmk : m < k) (hdelta : deltaNum ≤ deltaDen) (hdenPos : 0 < deltaDen)
    {C : ℝ} (hC : ∀ l : Fin k, normSq (gs B l) < C)
    (hfail : (deltaDen : Int) * (gramDet B (m + 1) * gramDet B (m - 1) +
        (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) <
      (deltaNum : Int) * (gramDet B m) ^ 2) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    let B' := swapCols B m1 m2
    (∀ l : Fin k, normSq (gs B' l) < C) ∧
    (deltaDen : Int) * lllPotential B' < (deltaNum : Int) * lllPotential B := by
  intro m1 m2 B'
  obtain ⟨hgram_ne, hgram_m, hgs_other, hgs_m1, hgs_prod⟩ := swapCols_adj_gramDet B hdet hm1 hmk
  -- First show (deltaDen : ℝ) * gramDet B' m < (deltaNum : ℝ) * gramDet B m!
  have hfailR : (deltaDen : ℝ) * ((gramDet B (m + 1) : ℝ) * (gramDet B (m - 1) : ℝ) +
      (bareissFinal B m2 m1 : ℝ) ^ 2) < (deltaNum : ℝ) * (gramDet B m : ℝ) ^ 2 := by
    exact_mod_cast hfail
  have hdm_pos : (0 : ℝ) < (gramDet B m : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
  have hdm1_pos : (0 : ℝ) < (gramDet B (m - 1) : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
  have hlam : (bareissFinal B m2 m1 : ℝ) = (gramDet B m : ℝ) * mu B m2 m1 := by
    rw [bareissFinal_lower B (by dsimp [m1, m2]; omega), bareissInt_mu B hdet m2 m1]
    have hidx : m1.val + 1 = m := by dsimp [m1]; omega
    rw [hidx]
  have hdm_succ : (gramDet B m : ℝ) = (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
    have := gramDet_succ_real B hdet m1.isLt
    simpa [show m1.val + 1 = m by dsimp [m1]; omega] using this
  have hdm1_succ : (gramDet B (m + 1) : ℝ) = (gramDet B m : ℝ) * normSq (gs B m2) :=
    gramDet_succ_real B hdet m2.isLt
  have hfactor : (gramDet B (m + 1) : ℝ) * (gramDet B (m - 1) : ℝ) + (bareissFinal B m2 m1 : ℝ) ^ 2 =
      (gramDet B m : ℝ) * (gramDet B' m : ℝ) := by
    rw [hgram_m, hlam, hdm1_succ, hdm_succ]
    ring
  rw [hfactor] at hfailR
  have hdm_lt_real : (deltaDen : ℝ) * (gramDet B' m : ℝ) < (deltaNum : ℝ) * (gramDet B m : ℝ) := by
    have hmul : (gramDet B m : ℝ) * ((deltaDen : ℝ) * (gramDet B' m : ℝ)) <
        (gramDet B m : ℝ) * ((deltaNum : ℝ) * (gramDet B m : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_left hmul hdm_pos.le
  have hdm_lt : (deltaDen : Int) * gramDet B' m < (deltaNum : Int) * gramDet B m := by
    exact_mod_cast hdm_lt_real
  -- Part 1: normSq (gs B' l) < C for all l
  have hgs_m1_lt : normSq (gs B' m1) < normSq (gs B m1) := by
    have hdenR : (0 : ℝ) < (deltaDen : ℝ) := by exact_mod_cast hdenPos
    have hleR : (deltaNum : ℝ) ≤ (deltaDen : ℝ) := by exact_mod_cast hdelta
    have h1 : (gramDet B' m : ℝ) < (gramDet B m : ℝ) := by
      have : (deltaDen : ℝ) * (gramDet B' m : ℝ) < (deltaDen : ℝ) * (gramDet B m : ℝ) :=
        lt_of_lt_of_le hdm_lt_real (mul_le_mul_of_nonneg_right hleR hdm_pos.le)
      exact lt_of_mul_lt_mul_left this hdenR.le
    rw [hgram_m, hdm_succ] at h1
    rw [hgs_m1]
    exact lt_of_mul_lt_mul_left h1 hdm1_pos.le
  have hgs_m2_le : normSq (gs B' m2) ≤ normSq (gs B m1) := by
    have hge : normSq (gs B m2) ≤ normSq (gs B' m1) := by
      rw [hgs_m1]
      linarith [mul_nonneg (sq_nonneg (mu B m2 m1)) (normSq_nonneg (gs B m1))]
    have hm1p : 0 < normSq (gs B' m1) := by
      rw [hgs_m1]; linarith [gs_normSq_pos B hdet m2, mul_nonneg (sq_nonneg (mu B m2 m1)) (normSq_nonneg (gs B m1))]
    have hmul : normSq (gs B' m1) * normSq (gs B' m2) ≤ normSq (gs B' m1) * normSq (gs B m1) := by
      rw [hgs_prod, mul_comm (normSq (gs B m1))]
      exact mul_le_mul_of_nonneg_right hge (normSq_nonneg _)
    exact le_of_mul_le_mul_left hmul hm1p
  refine ⟨?_, ?_⟩
  · intro l
    by_cases h1 : l = m1
    · subst h1; exact hgs_m1_lt.trans (hC m1)
    · by_cases h2 : l = m2
      · subst h2; exact hgs_m2_le.trans_lt (hC m1)
      · rw [hgs_other l h1 h2]; exact hC l
  · -- Part 2: potential shrinks by gramDet B' m / gramDet B m
    unfold lllPotential
    let pm : Fin (k - 1) := ⟨m - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ pm),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ pm)]
    have hrest : ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase pm, gramDet B' (p.val + 1) =
        ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase pm, gramDet B (p.val + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hne' : p ≠ pm := (Finset.mem_erase.mp hp).1
      exact hgram_ne (p.val + 1) (by omega) (fun h => hne' (Fin.ext (by dsimp [pm]; omega)))
    rw [hrest]
    have hrestPos : 0 < ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase pm, gramDet B (p.val + 1) :=
      Finset.prod_pos fun p _ => gramDet_pos B hdet (by omega)
    have hpmval : pm.val + 1 = m := by dsimp [pm]; omega
    rw [hpmval, ← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hdm_lt hrestPos

/-! ## LLL-Reduced Basis => Hermite Short Vector Bound -/

/-- A basis `B` is `(deltaNum, deltaDen)`-LLL-reduced if all `|μ_{i, j}| ≤ 1/2` and
    Lovász holds at every `1 ≤ m < k`. -/
def IsLLLReduced (B : Basis k) (deltaNum deltaDen : Nat) : Prop :=
  (∀ i j : Fin k, j.val < i.val → 2 * |bareissFinal B i j| ≤ gramDet B (j.val + 1)) ∧
  (∀ m : Nat, (hm1 : 1 ≤ m) → (hmk : m < k) →
    (deltaNum : Int) * (gramDet B m) ^ 2 ≤
      (deltaDen : Int) * (gramDet B (m + 1) * gramDet B (m - 1) +
        (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2))

/-- On a `(3, 4)`-LLL-reduced basis for `1 ≤ k ≤ 8`, column 0 satisfies the exact
    binary64-optimal Hermite length bound `139216419 / 41389289 ≈ 2^(7/4)`. -/
theorem lllReduced_hermite_bound {k : Nat} (hk0 : 0 < k) (hk8 : k ≤ 8)
    (B : Basis k) (hdet : B.det ≠ 0) (hred : IsLLLReduced B 3 4) :
    HermiteLengthBound 139216419 41389289 B (fun r => B r ⟨0, hk0⟩) := by
  -- From Lovász at m and |μ_{m, m-1}| ≤ 1/2:
  -- 3 * ‖b*_{m-1}‖² ≤ 4 * (‖b*_m‖² + (1/4) ‖b*_{m-1}‖²)
  -- => 2 * ‖b*_{m-1}‖² ≤ 4 * ‖b*_m‖²
  -- => ‖b*_{m-1}‖² ≤ 2 * ‖b*_m‖²!
  have hstep : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k),
      normSq (gs B ⟨m - 1, by omega⟩) ≤ (2 : ℝ) * normSq (gs B ⟨m, hmk⟩) := by
    intro m hm1 hmk
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    have hlovR : (3 : ℝ) * (gramDet B m : ℝ) ^ 2 ≤
        (4 : ℝ) * ((gramDet B (m + 1) : ℝ) * (gramDet B (m - 1) : ℝ) +
          (bareissFinal B m2 m1 : ℝ) ^ 2) := by
      exact_mod_cast hred.2 m hm1 hmk
    have hlam : (bareissFinal B m2 m1 : ℝ) = (gramDet B m : ℝ) * mu B m2 m1 := by
      rw [bareissFinal_lower B (by dsimp [m1, m2]; omega), bareissInt_mu B hdet m2 m1]
      have hidx : m1.val + 1 = m := by dsimp [m1]; omega
      rw [hidx]
    have hmuHalf : |mu B m2 m1| ≤ 1 / 2 := by
      have hsr : (2 : ℝ) * |(bareissFinal B m2 m1 : ℝ)| ≤ (gramDet B m : ℝ) := by
        have := hred.1 m2 m1 (by dsimp [m1, m2]; omega)
        have hidx : m1.val + 1 = m := by dsimp [m1]; omega
        rw [hidx] at this
        exact_mod_cast this
      have hdmpos : (0 : ℝ) < (gramDet B m : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
      rw [hlam, abs_mul, abs_of_pos hdmpos] at hsr
      nlinarith
    have hmuSq : (mu B m2 m1) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (mu B m2 m1)]
    have hdm_succ : (gramDet B m : ℝ) = (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
      have := gramDet_succ_real B hdet m1.isLt
      simpa [show m1.val + 1 = m by dsimp [m1]; omega] using this
    have hdm1_succ : (gramDet B (m + 1) : ℝ) = (gramDet B m : ℝ) * normSq (gs B m2) :=
      gramDet_succ_real B hdet m2.isLt
    have hdmpos : (0 : ℝ) < (gramDet B m : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
    have hdm1pos : (0 : ℝ) < (gramDet B (m - 1) : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
    have hprodpos : (0 : ℝ) < (gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ) := mul_pos hdmpos hdm1pos
    rw [hlam, hdm1_succ] at hlovR
    have hsq : (gramDet B m : ℝ) ^ 2 = (gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
      rw [sq, hdm_succ]; ring
    have hkey : (3 : ℝ) * ((gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ)) * normSq (gs B m1) ≤
        (4 : ℝ) * ((gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ)) *
          (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
      have hfac1 : (gramDet B m : ℝ) * normSq (gs B m2) * (gramDet B (m - 1) : ℝ) +
          ((gramDet B m : ℝ) * mu B m2 m1) ^ 2 =
          ((gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ)) *
            (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
        rw [mul_pow, hsq]; ring
      rw [hfac1, hsq] at hlovR
      linarith
    have hcancel : (3 : ℝ) * normSq (gs B m1) ≤
        (4 : ℝ) * (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
      nlinarith
    have hns1 : 0 ≤ normSq (gs B m1) := normSq_nonneg _
    nlinarith
  -- Induction: normSq (gs B 0) ≤ 2^j * normSq (gs B j)
  have htel : ∀ j : Fin k, normSq (gs B ⟨0, hk0⟩) ≤ (2 : ℝ) ^ j.val * normSq (gs B j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ t ih =>
      calc normSq (gs B ⟨0, hk0⟩)
          ≤ (2 : ℝ) ^ t * normSq (gs B ⟨t, by omega⟩) := ih (by omega)
        _ ≤ (2 : ℝ) ^ t * ((2 : ℝ) * normSq (gs B ⟨t + 1, hj⟩)) :=
            mul_le_mul_of_nonneg_left (hstep (t + 1) (by omega) hj) (by positivity)
        _ = (2 : ℝ) ^ (t + 1) * normSq (gs B ⟨t + 1, hj⟩) := by rw [pow_succ]; ring
  -- Take product over all j : Fin k!
  have hprod : (normSq (gs B ⟨0, hk0⟩)) ^ k ≤
      (∏ j : Fin k, (2 : ℝ) ^ j.val) * (∏ j : Fin k, normSq (gs B j)) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (normSq (gs B ⟨0, hk0⟩)) ^ k = ∏ _j : Fin k, normSq (gs B ⟨0, hk0⟩) := by
      simp
    rw [hconst]
    have hprod_le : ∀ (s : Finset (Fin k)),
        ∏ _j ∈ s, normSq (gs B ⟨0, hk0⟩) ≤ ∏ j ∈ s, ((2 : ℝ) ^ j.val * normSq (gs B j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (htel a) ih (Finset.prod_nonneg fun _ _ => normSq_nonneg _)
          (mul_nonneg (by positivity) (normSq_nonneg _))
    exact hprod_le Finset.univ
  -- Evaluate ∏ normSq (gs B j) = (B.det : ℝ)^2 and ∏ 2^j = 2^(k*(k-1)/2) ≤ 2^(7*k/2)!
  have hdetProd : ∏ j : Fin k, normSq (gs B j) = (B.det : ℝ) ^ 2 := by
    have := gramDet_eq_prod_gs B hdet k le_rfl
    rw [gramDet_full] at this
    exact_mod_cast this.symm
  have hpowSum : ∏ j : Fin k, (2 : ℝ) ^ j.val = (2 : ℝ) ^ (∑ j : Fin k, j.val) := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hsumLe : 2 * (∑ j : Fin k, j.val) ≤ 7 * k := by
    have hsum : 2 * (∑ j : Fin k, j.val) = k * (k - 1) := by
      have : ∑ j : Fin k, j.val = ∑ i ∈ Finset.range k, i := by
        simpa using (Fin.sum_univ_eq_sum_range (fun x : Nat => x) k)
      rw [this, mul_comm, Finset.sum_range_id_mul_two]
    rw [hsum]
    have : k - 1 ≤ 7 := by omega
    rw [mul_comm 7 k]
    exact Nat.mul_le_mul_left k this
  -- Square both sides to avoid half-integer exponents:
  have hb0_eq : (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) = normSq (gs B ⟨0, hk0⟩) := by
    rw [← normSq_col_eq, gs_eq]
    simp
  have halphaGe1 : (1 : ℝ) ≤ 2 := by norm_num
  have hns0 : 0 ≤ normSq (gs B ⟨0, hk0⟩) := normSq_nonneg _
  have hpow4 : (normSq (gs B ⟨0, hk0⟩)) ^ (2 * k) ≤
      ((139216419 : ℝ) / (41389289 : ℝ)) ^ (4 * k) * |(B.det : ℝ)| ^ 4 := by
    calc (normSq (gs B ⟨0, hk0⟩)) ^ (2 * k)
        = ((normSq (gs B ⟨0, hk0⟩)) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ ((2 : ℝ) ^ (∑ j : Fin k, j.val) * (B.det : ℝ) ^ 2) ^ 2 := by
          rw [hpowSum, hdetProd] at hprod
          exact pow_le_pow_left₀ (pow_nonneg hns0 k) hprod 2
      _ = (2 : ℝ) ^ (2 * ∑ j : Fin k, j.val) * |(B.det : ℝ)| ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm _ 2, ← sq_abs (B.det : ℝ), ← pow_mul]
      _ ≤ (2 : ℝ) ^ (7 * k) * |(B.det : ℝ)| ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ halphaGe1 hsumLe
      _ = ((2 : ℝ) ^ 7) ^ k * |(B.det : ℝ)| ^ 4 := by rw [pow_mul]
      _ ≤ (((139216419 : ℝ) / (41389289 : ℝ)) ^ 4) ^ k * |(B.det : ℝ)| ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          norm_num
      _ = ((139216419 : ℝ) / (41389289 : ℝ)) ^ (4 * k) * |(B.det : ℝ)| ^ 4 := by rw [← pow_mul]
  -- Take (4k)-th root!
  unfold HermiteLengthBound
  rw [hb0_eq]
  have hgam : (0 : ℝ) ≤ (139216419 : ℝ) / (41389289 : ℝ) := by positivity
  have hdetA : (0 : ℝ) ≤ |(B.det : ℝ)| := abs_nonneg _
  have hrhs0 : 0 ≤ ((139216419 : ℝ) / (41389289 : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹) := by positivity
  have hpowEqL : (Real.sqrt (normSq (gs B ⟨0, hk0⟩))) ^ (4 * k) = (normSq (gs B ⟨0, hk0⟩)) ^ (2 * k) := by
    rw [show 4 * k = 2 * (2 * k) by omega, pow_mul, Real.sq_sqrt hns0]
  have hpowEqR : (((139216419 : ℝ) / (41389289 : ℝ)) * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
      ((139216419 : ℝ) / (41389289 : ℝ)) ^ (4 * k) * |(B.det : ℝ)| ^ 4 := by
    rw [mul_pow]
    congr 1
    rw [show 4 * k = k * 4 by omega, pow_mul, Real.rpow_inv_natCast_pow hdetA (by omega : k ≠ 0)]
  have h4kpos : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hrhs0 h4kpos).mp (by rw [hpowEqL, hpowEqR]; exact hpow4)

lemma bareissInt_symm (B : Basis k) (p : Nat) (i j : Fin k) :
    bareissInt B p i j = bareissInt B p j i := by
  unfold bareissInt
  split_ifs with hp
  · rw [← Matrix.det_transpose]
    congr 1; ext r c
    simp only [Matrix.transpose_apply, borderedGram]
    apply Finset.sum_congr rfl; intro t _; ring
  · rfl

/-- Exact `O(k)` Bareiss update identities under swapping adjacent columns `m - 1` and `m`. -/
theorem bareissFinal_swapCols_update (B : Basis k) (hdet : B.det ≠ 0) {m : Nat}
    (hm1 : 1 ≤ m) (hmk : m < k) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    let B' := swapCols B m1 m2
    let dprev := gramDet B (m - 1)
    let dm1 := gramDet B m
    let dm := gramDet B (m + 1)
    let lam := bareissFinal B m2 m1
    (∀ i j : Fin k, j.val ≤ i.val → j.val < m - 1 → i ≠ m1 → i ≠ m2 →
      bareissFinal B' i j = bareissFinal B i j) ∧
    (∀ j : Fin k, j.val < m - 1 →
      bareissFinal B' m1 j = bareissFinal B m2 j ∧
      bareissFinal B' m2 j = bareissFinal B m1 j) ∧
    (dm1 * bareissFinal B' m1 m1 = dm * dprev + lam * lam) ∧
    (bareissFinal B' m2 m1 = lam) ∧
    (bareissFinal B' m2 m2 = dm) ∧
    (∀ i : Fin k, m < i.val →
      dm1 * bareissFinal B' i m1 = dprev * bareissFinal B i m2 + lam * bareissFinal B i m1 ∧
      dm1 * bareissFinal B' i m2 = dm * bareissFinal B i m1 - lam * bareissFinal B i m2) ∧
    (∀ i j : Fin k, j.val ≤ i.val → m < j.val →
      bareissFinal B' i j = bareissFinal B i j) := by
  intro m1 m2 B' dprev dm1 dm lam
  have hne : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
  have hdet' : B'.det ≠ 0 := by rw [det_swapCols B hne]; exact neg_ne_zero.mpr hdet
  obtain ⟨hgram_ne, hgram_m, _, _, _⟩ := swapCols_adj_gramDet B hdet hm1 hmk
  -- Helper: swapping columns m1, m2 leaves borderedGram at level p <= m - 1 equal to B's with swapped row/col index!
  have hswap_fn : ∀ (x : Fin k), (fun r => B' r x) = (fun r => B r (if x = m1 then m2 else if x = m2 then m1 else x)) := by
    intro x; funext r; simp only [B', swapCols]; split_ifs <;> rfl
  have hbg_le : ∀ (p : Nat) (_ : p ≤ m - 1) (a b : Fin k),
      bareissInt B' p a b =
        bareissInt B p (if a = m1 then m2 else if a = m2 then m1 else a)
                       (if b = m1 then m2 else if b = m2 then m1 else b) := by
    intro p hpm a b
    simp only [bareissInt, show p ≤ k by omega, dite_true]
    congr 1; ext r c
    simp only [borderedGram]
    apply Finset.sum_congr rfl; intro t _
    have hr : B' t (if hr : r.val < p then ⟨r.val, by omega⟩ else a) =
        B t (if hr : r.val < p then ⟨r.val, by omega⟩ else (if a = m1 then m2 else if a = m2 then m1 else a)) := by
      by_cases hlt : r.val < p
      · simp only [hlt, dite_true]
        have h1 : (⟨r.val, by omega⟩ : Fin k) ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m1] at this; omega
        have h2 : (⟨r.val, by omega⟩ : Fin k) ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m2] at this; omega
        simp [B', swapCols, h1, h2]
      · simp only [hlt, dite_false]; exact congrFun (hswap_fn a) t
    have hc : B' t (if hc : c.val < p then ⟨c.val, by omega⟩ else b) =
        B t (if hc : c.val < p then ⟨c.val, by omega⟩ else (if b = m1 then m2 else if b = m2 then m1 else b)) := by
      by_cases hlt : c.val < p
      · simp only [hlt, dite_true]
        have h1 : (⟨c.val, by omega⟩ : Fin k) ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp [m1] at this; omega
        have h2 : (⟨c.val, by omega⟩ : Fin k) ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m2] at this; omega
        simp [B', swapCols, h1, h2]
      · simp only [hlt, dite_false]; exact congrFun (hswap_fn b) t
    rw [hr, hc]
  -- Case 3: dm1 * bareissFinal B' m1 m1 = dm * dprev + lam * lam
  have hdiag_m1 : dm1 * bareissFinal B' m1 m1 = dm * dprev + lam * lam := by
    have hR : ((dm1 * bareissFinal B' m1 m1 : Int) : ℝ) = ((dm * dprev + lam * lam : Int) : ℝ) := by
      have hbf : bareissFinal B' m1 m1 = gramDet B' m := by
        rw [bareissFinal_diag B' m1]; congr 1; dsimp [m1]; omega
      have hlamR : (lam : ℝ) = (dm1 : ℝ) * mu B m2 m1 := by
        dsimp only [lam, dm1]
        rw [bareissFinal_lower B (by dsimp [m1, m2]; omega), bareissInt_mu B hdet m2 m1]
        rw [show m1.val + 1 = m by dsimp [m1]; omega]
      have hdm_succ : (dm1 : ℝ) = (dprev : ℝ) * normSq (gs B m1) := by
        have := gramDet_succ_real B hdet m1.isLt
        simpa [dm1, dprev, show m1.val + 1 = m by dsimp [m1]; omega] using this
      have hdm1_succ : (dm : ℝ) = (dm1 : ℝ) * normSq (gs B m2) :=
        gramDet_succ_real B hdet m2.isLt
      rw [hbf]; push_cast
      rw [hgram_m, hlamR, hdm1_succ]
      have hsq : (dm1 : ℝ) * (dm1 : ℝ) = (dm1 : ℝ) * (dprev : ℝ) * normSq (gs B m1) := by
        rw [hdm_succ]; ring
      calc (dm1 : ℝ) * ((dprev : ℝ) * (normSq (gs B m2) + mu B m2 m1 ^ 2 * normSq (gs B m1)))
          = (dm1 : ℝ) * normSq (gs B m2) * (dprev : ℝ) +
              ((dm1 : ℝ) * (dprev : ℝ) * normSq (gs B m1)) * mu B m2 m1 ^ 2 := by ring
        _ = (dm1 : ℝ) * normSq (gs B m2) * (dprev : ℝ) +
              ((dm1 : ℝ) * (dm1 : ℝ)) * mu B m2 m1 ^ 2 := by rw [← hsq]
        _ = (dm1 : ℝ) * normSq (gs B m2) * (dprev : ℝ) +
              (dm1 : ℝ) * mu B m2 m1 * ((dm1 : ℝ) * mu B m2 m1) := by ring
    exact_mod_cast hR
  -- Case 4: bareissFinal B' m2 m1 = lam
  have hsub_m2_m1 : bareissFinal B' m2 m1 = lam := by
    rw [bareissFinal_lower B' (by dsimp [m1, m2]; omega)]
    have h1 := hbg_le (m - 1) le_rfl m2 m1
    simp only [hne.symm, ite_false, ite_true] at h1
    dsimp only [m1, lam] at h1 ⊢
    rw [h1, bareissInt_symm, bareissFinal_lower B (by dsimp [m1, m2]; omega)]
  -- Case 5: bareissFinal B' m2 m2 = dm
  have hdiag_m2 : bareissFinal B' m2 m2 = dm := by
    rw [bareissFinal_diag B' m2]
    exact hgram_ne (m + 1) (by omega) (by omega)
  -- Case 6: i > m
  have hgt_m : ∀ i : Fin k, m < i.val →
      dm1 * bareissFinal B' i m1 = dprev * bareissFinal B i m2 + lam * bareissFinal B i m1 ∧
      dm1 * bareissFinal B' i m2 = dm * bareissFinal B i m1 - lam * bareissFinal B i m2 := by
    intro i hi
    have hi1 : i ≠ m1 := by intro h; subst h; dsimp [m1] at hi; omega
    have hi2 : i ≠ m2 := by intro h; subst h; dsimp [m2] at hi; omega
    have hstep1 := bareissInt_step B hdet (p := m - 1) (by omega) i m2
    have hpm1 : (⟨m - 1, by omega⟩ : Fin k) = m1 := rfl
    have hpm1_succ : m - 1 + 1 = m := by omega
    rw [hpm1, hpm1_succ, bareissInt_diag B m1.isLt] at hstep1
    have him1_eq : bareissInt B (m - 1) i m2 = bareissFinal B' i m1 := by
      rw [bareissFinal_lower B' (by dsimp [m1]; omega)]
      have h1 := hbg_le (m - 1) le_rfl i m1
      simp only [hi1, hi2, ite_false, ite_true] at h1
      exact h1.symm
    have h1 : dm1 * bareissFinal B' i m1 = dprev * bareissFinal B i m2 + lam * bareissFinal B i m1 := by
      rw [← him1_eq]
      have ha : bareissInt B m i m2 = bareissFinal B i m2 :=
        (bareissFinal_lower B (i := i) (j := m2) (by dsimp [m2]; omega)).symm
      have hb : bareissInt B (m - 1) i m1 = bareissFinal B i m1 :=
        (bareissFinal_lower B (i := i) (j := m1) (by dsimp [m1]; omega)).symm
      have hc : bareissInt B (m - 1) m1 m2 = lam := by
        rw [bareissInt_symm, ← bareissFinal_lower B (i := m2) (j := m1) (by dsimp [m1, m2]; omega)]
      have hd1 : gramDet B (m1.val + 1) = dm1 := by dsimp [dm1, m1]; congr 1
      rw [ha, hb, hc, hd1] at hstep1
      dsimp only [dprev]
      linarith
    have hstep2 := bareissInt_step B' hdet' (p := m - 1) (by omega) i m2
    rw [hpm1, hpm1_succ, bareissInt_diag B' m1.isLt] at hstep2
    have hdprev' : gramDet B' (m - 1) = dprev := hgram_ne (m - 1) (by omega) (by omega)
    have hdm1' : gramDet B' (m1.val + 1) = bareissFinal B' m1 m1 :=
      (bareissFinal_diag B' m1).symm
    have him2' : bareissInt B' m i m2 = bareissFinal B' i m2 :=
      (bareissFinal_lower B' (i := i) (j := m2) (by dsimp [m2]; omega)).symm
    have him2_prev' : bareissInt B' (m - 1) i m2 = bareissFinal B i m1 := by
      have hbg := hbg_le (m - 1) le_rfl i m2
      simp only [hi1, hi2, hne.symm, ite_false, ite_true] at hbg
      rw [hbg]
      exact (bareissFinal_lower B (i := i) (j := m1) (by dsimp [m1]; omega)).symm
    have him1_prev' : bareissInt B' (m - 1) i m1 = bareissFinal B' i m1 :=
      (bareissFinal_lower B' (i := i) (j := m1) (by dsimp [m1]; omega)).symm
    have hm1m2_prev' : bareissInt B' (m - 1) m1 m2 = lam := by
      rw [bareissInt_symm, ← bareissFinal_lower B' (i := m2) (j := m1) (by dsimp [m1, m2]; omega), hsub_m2_m1]
    rw [hdprev', hdm1', him2', him2_prev', him1_prev', hm1m2_prev'] at hstep2
    have hdprev_ne : dprev ≠ 0 := ne_of_gt (gramDet_pos B hdet (by omega))
    have h2 : dm1 * bareissFinal B' i m2 = dm * bareissFinal B i m1 - lam * bareissFinal B i m2 := by
      apply mul_left_cancel₀ hdprev_ne
      calc dprev * (dm1 * bareissFinal B' i m2)
          = dm1 * (dprev * bareissFinal B' i m2) := by ring
        _ = dm1 * (bareissFinal B' m1 m1 * bareissFinal B i m1 - bareissFinal B' i m1 * lam) := by rw [hstep2]
        _ = (dm1 * bareissFinal B' m1 m1) * bareissFinal B i m1 - (dm1 * bareissFinal B' i m1) * lam := by ring
        _ = (dm * dprev + lam * lam) * bareissFinal B i m1 -
              (dprev * bareissFinal B i m2 + lam * bareissFinal B i m1) * lam := by rw [hdiag_m1, h1]
        _ = dprev * (dm * bareissFinal B i m1 - lam * bareissFinal B i m2) := by ring
    exact ⟨h1, h2⟩
  refine ⟨?_, ?_, hdiag_m1, hsub_m2_m1, hdiag_m2, hgt_m, ?_⟩
  · -- j < m - 1, i ≠ m1, i ≠ m2
    intro i j hji hjm hi1 hi2
    rw [bareissFinal_lower B' hji, bareissFinal_lower B hji]
    have hj1 : j ≠ m1 := by intro h; subst h; dsimp [m1] at hjm; omega
    have hj2 : j ≠ m2 := by intro h; subst h; dsimp [m2] at hjm; omega
    have hbg := hbg_le j.val (by omega) i j
    simp only [hi1, hi2, hj1, hj2, ite_false] at hbg
    exact hbg
  · -- j < m - 1, i = m1 or m2
    intro j hjm
    have hj1 : j ≠ m1 := by intro h; subst h; dsimp [m1] at hjm; omega
    have hj2 : j ≠ m2 := by intro h; subst h; dsimp [m2] at hjm; omega
    constructor
    · rw [bareissFinal_lower B' (by dsimp [m1]; omega), bareissFinal_lower B (by dsimp [m2]; omega)]
      have hbg := hbg_le j.val (by omega) m1 j
      simp only [hj1, hj2, ite_false, ite_true] at hbg
      exact hbg
    · rw [bareissFinal_lower B' (by dsimp [m2]; omega), bareissFinal_lower B (by dsimp [m1]; omega)]
      have hbg := hbg_le j.val (by omega) m2 j
      simp only [hne.symm, hj1, hj2, ite_false, ite_true] at hbg
      exact hbg
  · -- j > m, j <= i: swap permutation σ on Fin (j.val + 1) fixes last index j.val!
    intro i j hji hmj
    rw [bareissFinal_lower B' hji, bareissFinal_lower B hji]
    simp only [bareissInt, show j.val ≤ k by omega, dite_true]
    let a1 : Fin (j.val + 1) := ⟨m - 1, by omega⟩
    let a2 : Fin (j.val + 1) := ⟨m, by omega⟩
    let σ : Equiv.Perm (Fin (j.val + 1)) := Equiv.swap a1 a2
    have hsub : borderedGram B' j.val (by omega) i j = (borderedGram B j.val (by omega) i j).submatrix σ σ := by
      ext r c
      simp only [borderedGram, Matrix.submatrix_apply]
      apply Finset.sum_congr rfl; intro t _
      have hcol : ∀ (u : Fin (j.val + 1)) (x : Fin k) (_ : m < x.val),
          B' t (if hu : u.val < j.val then ⟨u.val, by omega⟩ else x) =
          B t (if hu : (σ u).val < j.val then ⟨(σ u).val, by omega⟩ else x) := by
        intro u x hmx
        have hx1 : x ≠ m1 := by intro h; subst h; dsimp [m1] at hmx; omega
        have hx2 : x ≠ m2 := by intro h; subst h; dsimp [m2] at hmx; omega
        by_cases hu1 : u = a1
        · subst hu1
          have hlt1 : a1.val < j.val := by dsimp [a1]; omega
          have hlt2 : a2.val < j.val := by dsimp [a2]; omega
          simp only [hlt1, hlt2, dite_true, σ, Equiv.swap_apply_left, B', swapCols]
          have heq1 : (⟨a1.val, by omega⟩ : Fin k) = m1 := rfl
          simp only [heq1, ite_true]; rfl
        · by_cases hu2 : u = a2
          · subst hu2
            have hlt1 : a2.val < j.val := by dsimp [a2]; omega
            have hlt2 : a1.val < j.val := by dsimp [a1]; omega
            simp only [hlt1, hlt2, dite_true, σ, Equiv.swap_apply_right, B', swapCols]
            have heq2 : (⟨a2.val, by omega⟩ : Fin k) = m2 := rfl
            simp only [heq2, hne.symm, ite_false, ite_true]; rfl
          · have hfix : σ u = u := Equiv.swap_apply_of_ne_of_ne hu1 hu2
            have hval : (σ u).val = u.val := congrArg Fin.val hfix
            split_ifs with hlt hlt2
            · have h1 : (⟨u.val, by omega⟩ : Fin k) ≠ m1 := by
                intro h; exact hu1 (Fin.ext (by simpa [a1, m1] using congrArg Fin.val h))
              have h2 : (⟨u.val, by omega⟩ : Fin k) ≠ m2 := by
                intro h; exact hu2 (Fin.ext (by simpa [a2, m2] using congrArg Fin.val h))
              simp only [B', swapCols, h1, h2, ite_false]
              exact congrArg (B t) (Fin.ext hval.symm)
            · omega
            · omega
            · simp [B', swapCols, hx1, hx2]
      rw [hcol r i (by omega), hcol c j hmj]
    rw [hsub]
    have hdet_sub : ((borderedGram B j.val (by omega) i j).submatrix σ σ).det =
        (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) * (borderedGram B j.val (by omega) i j).det := by
      have h1 : ((borderedGram B j.val (by omega) i j).submatrix σ σ) =
          ((borderedGram B j.val (by omega) i j).submatrix id σ).submatrix σ id := rfl
      rw [h1, Matrix.det_permute, Matrix.det_permute', ← mul_assoc]; rfl
    have hsign : (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign σ : Int) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hdet_sub, hsign, one_mul]

/-- Under a Lovász swap when `δ_den * (d_{m+1} * d_{m-1} + λ_{m, m-1}^2) < δ_num * d_m^2`,
    `gramDet B' m` strictly shrinks by `< δ_num / δ_den` while all other `gramDet` are unchanged! -/
theorem lovaszSwap_gramDet_shrink (B : Basis k) (hdet : B.det ≠ 0) {m deltaNum deltaDen : Nat}
    (hm1 : 1 ≤ m) (hmk : m < k) (hdenPos : 0 < deltaDen)
    (hfail : (deltaDen : Int) * (gramDet B (m + 1) * gramDet B (m - 1) +
        (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) <
      (deltaNum : Int) * (gramDet B m) ^ 2) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    let B' := swapCols B m1 m2
    (deltaDen : Int) * gramDet B' m < (deltaNum : Int) * gramDet B m := by
  intro m1 m2 B'
  have hup := (bareissFinal_swapCols_update B hdet hm1 hmk).2.2.1
  have hdiag : bareissFinal B' m1 m1 = gramDet B' m := by
    rw [bareissFinal_diag B' m1]; congr 1; dsimp [m1]; omega
  rw [hdiag] at hup
  have hdm_pos : (0 : Int) < gramDet B m := gramDet_pos B hdet (by omega)
  have hmul : gramDet B m * ((deltaDen : Int) * gramDet B' m) <
      gramDet B m * ((deltaNum : Int) * gramDet B m) := by
    have h1 : gramDet B m * ((deltaDen : Int) * gramDet B' m) =
        (deltaDen : Int) * (gramDet B m * gramDet B' m) := by ring
    rw [h1, hup]
    have hsq1 : bareissFinal B m2 m1 * bareissFinal B m2 m1 = (bareissFinal B m2 m1) ^ 2 := by ring
    have hsq2 : gramDet B m * ((deltaNum : Int) * gramDet B m) = (deltaNum : Int) * (gramDet B m) ^ 2 := by ring
    rw [hsq1, hsq2]
    exact hfail
  nlinarith

end GramSchmidt

end HermiteSVP.LLL.Math


