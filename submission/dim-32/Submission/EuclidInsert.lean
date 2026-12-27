import Submission.DualBlockNorm
import Submission.IntervalCompose

/-!
# Euclid insertion: unimodular window completion of a primitive coefficient vector

Pure integer part (Part A of `EuclidInsert`): elementary unimodular column operations
(`Matrix.transvection`) inside a window `[a, c)` and the Euclid sweep.

* `isWU_tv`: a transvection `transvection i j d` with `i ≠ j` both in `[a, c)` is
  `IsWindowUnimodular n a c` (hence `UnimodularOnWindow B (B * U) a c` for every `B`).
* `elemMove t p`: product of three transvections with `elemMove t p *ᵥ e_p = e_t`.
* `euclid_primal`: for every nonzero `x` supported on `[a, c)` and every `p ∈ [a, c)` there are a
  window-unimodular `U` and `g ≠ 0` with `x = g • (U *ᵥ e_p)`, i.e. column `p` of `U` is `x / g`.
  So `B' = B * U` has `b'_p = (∑_t x_t b_t) / g` (primal insertion at `a` when `p = a`).
* `euclid_dual`: for every nonzero `y` supported on `[a, c)` and every `q ∈ [a, c)` there are a
  window-unimodular `U` and `g ≠ 0` with `Uᵀ *ᵥ y = g • e_q`, i.e. the contragredient
  coordinates of `y` become `g e_q` (dual insertion at `c - 1` when `q = c - 1`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.EuclidInsert

open HermiteSVP.Compose Matrix

section Elementary

variable {n : ℕ}

theorem tv_mulVec (i j : Fin n) (c : ℤ) (v : Fin n → ℤ) (r : Fin n) :
    (transvection i j c *ᵥ v) r = v r + if r = i then c * v j else 0 := by
  simp only [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Matrix.single_mulVec, Function.update_apply, Pi.zero_apply]

theorem tv_transpose (i j : Fin n) (c : ℤ) :
    (transvection i j c)ᵀ = transvection j i c := by
  simp [transvection]

theorem isWU_tv {a c : ℕ} {i j : Fin n} (hij : i ≠ j) (hi : a ≤ i.val ∧ i.val < c)
    (hj : a ≤ j.val ∧ j.val < c) (d : ℤ) :
    IsWindowUnimodular n a c (transvection i j d) where
  id_outside jj hjj ii := by
    have hne : jj ≠ j := fun h => hjj (by rw [h]; exact hj)
    simp [transvection, Matrix.one_apply, Matrix.single_apply, hne.symm]
  zero_below jj hajj hjjc ii hcii := by
    have hii : ii ≠ i := fun h => by
      have := hi.2
      rw [h] at hcii
      omega
    have hij' : ii ≠ jj := fun h => by
      rw [h] at hcii
      omega
    simp [transvection, Matrix.one_apply, Matrix.single_apply, hii.symm, hij']
  det_abs_one := by
    rw [Matrix.det_transvection_of_ne i j hij]
    simp

/-- Three transvections moving `e_p` to `e_t`. -/
def elemMove (t p : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  transvection t p 1 * (transvection p t (-1) * transvection t p 1)

theorem elemMove_mulVec {t p : Fin n} (htp : t ≠ p) :
    elemMove t p *ᵥ Pi.single p (1 : ℤ) = Pi.single t (1 : ℤ) := by
  rw [elemMove, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext r
  simp only [tv_mulVec]
  by_cases h1 : r = t <;> by_cases h2 : r = p <;>
    simp [Pi.single_apply, h1, h2, htp, htp.symm]

theorem elemMove_transpose (t p : Fin n) : (elemMove t p)ᵀ = elemMove p t := by
  simp only [elemMove, Matrix.transpose_mul, tv_transpose]
  exact Matrix.mul_assoc _ _ _

theorem isWU_elemMove {a c : ℕ} {t p : Fin n} (htp : t ≠ p) (ht : a ≤ t.val ∧ t.val < c)
    (hp : a ≤ p.val ∧ p.val < c) : IsWindowUnimodular n a c (elemMove t p) :=
  (isWU_tv htp ht hp 1).mul
    ((isWU_tv htp.symm hp ht (-1)).mul (isWU_tv htp ht hp 1))

end Elementary

section Euclid

variable {n : ℕ}

/-- Generic Euclid induction principle on integer vectors supported on a window. -/
theorem euclid_induction {a c : ℕ} {P : (Fin n → ℤ) → Prop}
    (hbase : ∀ x : Fin n → ℤ, (∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → x r = 0) →
      ∀ t : Fin n, x t ≠ 0 → (∀ s : Fin n, s ≠ t → x s = 0) → P x)
    (hstep : ∀ (x : Fin n → ℤ) (s t : Fin n),
      (∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → x r = 0) → s ≠ t → x s ≠ 0 → x t ≠ 0 →
      (x s).natAbs ≤ (x t).natAbs →
      P (fun r => if r = t then x t % x s else x r) → P x) :
    ∀ x : Fin n → ℤ, (∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → x r = 0) → x ≠ 0 → P x := by
  have aux : ∀ m : ℕ, ∀ x : Fin n → ℤ, ∑ r, (x r).natAbs = m →
      (∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → x r = 0) → x ≠ 0 → P x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hsupp hx0
      have key : ∀ s t : Fin n, s ≠ t → x s ≠ 0 → x t ≠ 0 →
          (x s).natAbs ≤ (x t).natAbs → P x := by
        intro s t hst hxs hxt hle
        have htw : a ≤ t.val ∧ t.val < c := by
          by_contra h
          exact hxt (hsupp t h)
        have hnn := Int.emod_nonneg (x t) hxs
        have hlt0 := Int.emod_lt_abs (x t) hxs
        have e1 : (((x t % x s).natAbs : ℕ) : ℤ) = x t % x s := Int.natAbs_of_nonneg hnn
        have e2 : |x s| = (((x s).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
        have hnat : (x t % x s).natAbs < (x t).natAbs := by
          have h3 : (((x t % x s).natAbs : ℕ) : ℤ) < (((x t).natAbs : ℕ) : ℤ) := by
            rw [e1]
            rw [e2] at hlt0
            exact lt_of_lt_of_le hlt0 (by exact_mod_cast hle)
          exact_mod_cast h3
        refine hstep x s t hsupp hst hxs hxt hle ?_
        have hsupp' : ∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) →
            (fun r => if r = t then x t % x s else x r) r = 0 := by
          intro r hr
          have hrt : r ≠ t := fun h => hr (by rw [h]; exact htw)
          simp only [hrt, if_false]
          exact hsupp r hr
        have hx0' : (fun r => if r = t then x t % x s else x r) ≠ 0 := by
          intro h
          have := congrFun h s
          simp only [hst, if_false, Pi.zero_apply] at this
          exact hxs this
        have hlt : ∑ r, ((fun r => if r = t then x t % x s else x r) r).natAbs < m := by
          rw [← hm]
          refine Finset.sum_lt_sum (fun r _ => ?_) ⟨t, Finset.mem_univ t, ?_⟩
          · by_cases hr : r = t
            · rw [hr]
              simpa using hnat.le
            · simp [hr]
          · simpa using hnat
        exact ih _ hlt _ rfl hsupp' hx0'
      by_cases hmulti : ∃ s t : Fin n, s ≠ t ∧ x s ≠ 0 ∧ x t ≠ 0
      · obtain ⟨s, t, hst, hxs, hxt⟩ := hmulti
        rcases le_total (x s).natAbs (x t).natAbs with hle | hle
        · exact key s t hst hxs hxt hle
        · exact key t s hst.symm hxt hxs hle
      · obtain ⟨t, ht⟩ := Function.ne_iff.mp hx0
        have ht' : x t ≠ 0 := by simpa using ht
        refine hbase x hsupp t ht' ?_
        intro s hst
        by_contra h
        exact hmulti ⟨s, t, hst, h, ht'⟩
  intro x hsupp hx0
  exact aux _ x rfl hsupp hx0

/-- **Primal Euclid insertion.** `x = g • (U *ᵥ e_p)` for a window-unimodular `U`, `g ≠ 0`. -/
theorem euclid_primal {a c : ℕ} (p : Fin n) (hp : a ≤ p.val ∧ p.val < c)
    (x : Fin n → ℤ) (hsupp : ∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → x r = 0) (hx : x ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (g : ℤ), IsWindowUnimodular n a c U ∧ g ≠ 0 ∧
      x = g • (U *ᵥ Pi.single p (1 : ℤ)) := by
  refine euclid_induction (a := a) (c := c)
    (P := fun x => ∃ (U : Matrix (Fin n) (Fin n) ℤ) (g : ℤ),
      IsWindowUnimodular n a c U ∧ g ≠ 0 ∧ x = g • (U *ᵥ Pi.single p (1 : ℤ))) ?_ ?_ x hsupp hx
  · intro x hsupp t ht hrest
    have htw : a ≤ t.val ∧ t.val < c := by
      by_contra h
      exact ht (hsupp t h)
    have hxeq : x = x t • Pi.single t (1 : ℤ) := by
      funext r
      by_cases h : r = t
      · rw [h]
        simp
      · simp [hrest r h, Pi.single_apply, h]
    by_cases htp : t = p
    · refine ⟨1, x t, IsWindowUnimodular.one n a c, ht, ?_⟩
      rw [Matrix.one_mulVec, ← htp]
      exact hxeq
    · refine ⟨elemMove t p, x t, isWU_elemMove htp htw hp, ht, ?_⟩
      rw [elemMove_mulVec htp]
      exact hxeq
  · intro x s t hsupp hst hxs hxt _ hP
    obtain ⟨U', g', hU', hg', hx'⟩ := hP
    have hsw : a ≤ s.val ∧ s.val < c := by
      by_contra h
      exact hxs (hsupp s h)
    have htw : a ≤ t.val ∧ t.val < c := by
      by_contra h
      exact hxt (hsupp t h)
    have hxT : x = transvection t s (x t / x s) *ᵥ
        (fun r => if r = t then x t % x s else x r) := by
      funext r
      rw [tv_mulVec]
      by_cases hr : r = t
      · have e : x t = (if t = t then x t % x s else x t) +
            (if t = t then x t / x s * (if s = t then x t % x s else x s) else 0) := by
          rw [if_pos rfl, if_pos rfl, if_neg hst]
          linarith [Int.emod_add_mul_ediv (x t) (x s), mul_comm (x t / x s) (x s)]
        rw [hr]
        exact e
      · simp [hr]
    refine ⟨transvection t s (x t / x s) * U', g', (isWU_tv hst.symm htw hsw _).mul hU', hg', ?_⟩
    calc x = transvection t s (x t / x s) *ᵥ
          (fun r => if r = t then x t % x s else x r) := hxT
      _ = transvection t s (x t / x s) *ᵥ (g' • (U' *ᵥ Pi.single p (1 : ℤ))) := by rw [hx']
      _ = g' • (transvection t s (x t / x s) *ᵥ (U' *ᵥ Pi.single p (1 : ℤ))) :=
          Matrix.mulVec_smul _ _ _
      _ = g' • ((transvection t s (x t / x s) * U') *ᵥ Pi.single p (1 : ℤ)) := by
          rw [Matrix.mulVec_mulVec]

/-- **Contragredient (dual) Euclid insertion.** `Uᵀ *ᵥ y = g • e_q` for a window-unimodular `U`. -/
theorem euclid_dual {a c : ℕ} (q : Fin n) (hq : a ≤ q.val ∧ q.val < c)
    (y : Fin n → ℤ) (hsupp : ∀ r : Fin n, ¬(a ≤ r.val ∧ r.val < c) → y r = 0) (hy : y ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (g : ℤ), IsWindowUnimodular n a c U ∧ g ≠ 0 ∧
      Uᵀ *ᵥ y = g • Pi.single q (1 : ℤ) := by
  refine euclid_induction (a := a) (c := c)
    (P := fun y => ∃ (U : Matrix (Fin n) (Fin n) ℤ) (g : ℤ),
      IsWindowUnimodular n a c U ∧ g ≠ 0 ∧ Uᵀ *ᵥ y = g • Pi.single q (1 : ℤ)) ?_ ?_ y hsupp hy
  · intro y hsupp t ht hrest
    have htw : a ≤ t.val ∧ t.val < c := by
      by_contra h
      exact ht (hsupp t h)
    have hyeq : y = y t • Pi.single t (1 : ℤ) := by
      funext r
      by_cases h : r = t
      · rw [h]
        simp
      · simp [hrest r h, Pi.single_apply, h]
    by_cases htq : t = q
    · refine ⟨1, y t, IsWindowUnimodular.one n a c, ht, ?_⟩
      rw [Matrix.transpose_one, Matrix.one_mulVec, ← htq]
      exact hyeq
    · refine ⟨elemMove t q, y t, isWU_elemMove htq htw hq, ht, ?_⟩
      calc (elemMove t q)ᵀ *ᵥ y = elemMove q t *ᵥ (y t • Pi.single t (1 : ℤ)) := by
            rw [elemMove_transpose]
            exact congrArg (fun v => elemMove q t *ᵥ v) hyeq
        _ = y t • (elemMove q t *ᵥ Pi.single t (1 : ℤ)) := Matrix.mulVec_smul _ _ _
        _ = y t • Pi.single q (1 : ℤ) := by rw [elemMove_mulVec (Ne.symm htq)]
  · intro y s t hsupp hst hys hyt _ hP
    obtain ⟨U', g', hU', hg', hy'⟩ := hP
    have hsw : a ≤ s.val ∧ s.val < c := by
      by_contra h
      exact hys (hsupp s h)
    have htw : a ≤ t.val ∧ t.val < c := by
      by_contra h
      exact hyt (hsupp t h)
    have hTy : (transvection s t (-(y t / y s)))ᵀ *ᵥ y =
        (fun r => if r = t then y t % y s else y r) := by
      funext r
      rw [tv_transpose, tv_mulVec]
      by_cases hr : r = t
      · have e : y t + (if t = t then -(y t / y s) * y s else 0) =
            if t = t then y t % y s else y t := by
          rw [if_pos rfl, if_pos rfl]
          linarith [Int.emod_add_mul_ediv (y t) (y s), mul_comm (y t / y s) (y s)]
        rw [hr]
        exact e
      · simp [hr]
    refine ⟨transvection s t (-(y t / y s)) * U', g', (isWU_tv hst hsw htw _).mul hU', hg', ?_⟩
    calc (transvection s t (-(y t / y s)) * U')ᵀ *ᵥ y
        = (U'ᵀ * (transvection s t (-(y t / y s)))ᵀ) *ᵥ y := by rw [Matrix.transpose_mul]
      _ = U'ᵀ *ᵥ ((transvection s t (-(y t / y s)))ᵀ *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = U'ᵀ *ᵥ (fun r => if r = t then y t % y s else y r) := by rw [hTy]
      _ = g' • Pi.single q (1 : ℤ) := hy'

end Euclid

end HermiteSVP.EuclidInsert
