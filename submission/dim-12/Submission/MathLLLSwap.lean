import Submission.MathLLLSteps

namespace HermiteSVP.LLL12

open Matrix

-- ============================================================================
-- 1. Lovász Check Intermediate Bit-Width Bounds
-- ============================================================================

theorem lovasz_bounds {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred : 2 * |st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ st.d m) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    0 < st.d (m - 1) ∧ st.d (m - 1) ≤ (2 : Int) ^ 462 ∧
    0 < st.d m ∧ st.d m ≤ (2 : Int) ^ 462 ∧
    0 < st.d (m + 1) ∧ st.d (m + 1) ≤ (2 : Int) ^ 504 ∧
    |st.d m * st.d m| ≤ (2 : Int) ^ 924 ∧
    |DELTA_NUM * (st.d m * st.d m)| ≤ (2 : Int) ^ 934 ∧
    |st.d (m - 1) * st.d (m + 1)| ≤ (2 : Int) ^ 966 ∧
    |st.lam m1 m0| ≤ (2 : Int) ^ 462 ∧
    |st.lam m1 m0 * st.lam m1 m0| ≤ (2 : Int) ^ 924 ∧
    |st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0| ≤ (2 : Int) ^ 967 ∧
    |DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0)| ≤ (2 : Int) ^ 977 := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have hdm0_pos : 0 < st.d (m - 1) := gs.d_pos (m - 1) (by omega)
  have hdm_pos : 0 < st.d m := gs.d_pos m (by omega)
  have hdm1_pos : 0 < st.d (m + 1) := gs.d_pos (m + 1) (by omega)
  have hdm0_le : st.d (m - 1) ≤ (2 : Int) ^ 462 :=
    (gs.d_bound (m - 1) (by omega)).trans ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
  have hdm_le : st.d m ≤ (2 : Int) ^ 462 :=
    (gs.d_bound m (by omega)).trans ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
  have hdm1_le : st.d (m + 1) ≤ (2 : Int) ^ 504 :=
    (gs.d_bound (m + 1) (by omega)).trans (M0_pow_le_504 (by omega))
  have hdm_sq : |st.d m * st.d m| ≤ (2 : Int) ^ 924 := by
    rw [abs_of_pos (mul_pos hdm_pos hdm_pos)]
    calc st.d m * st.d m ≤ (2 : Int) ^ 462 * (2 : Int) ^ 462 :=
          mul_le_mul hdm_le hdm_le (le_of_lt hdm_pos) (by positivity)
      _ = (2 : Int) ^ 924 := by rw [← pow_add]
  have hdnum_sq : |DELTA_NUM * (st.d m * st.d m)| ≤ (2 : Int) ^ 934 := by
    rw [abs_mul, abs_of_pos (by unfold DELTA_NUM; decide)]
    have h1 : DELTA_NUM ≤ (2 : Int) ^ 10 := by unfold DELTA_NUM; decide
    calc DELTA_NUM * |st.d m * st.d m|
        ≤ (2 : Int) ^ 10 * (2 : Int) ^ 924 := mul_le_mul h1 hdm_sq (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 934 := by rw [← pow_add]
  have hprod_d : |st.d (m - 1) * st.d (m + 1)| ≤ (2 : Int) ^ 966 := by
    rw [abs_of_pos (mul_pos hdm0_pos hdm1_pos)]
    calc st.d (m - 1) * st.d (m + 1) ≤ (2 : Int) ^ 462 * (2 : Int) ^ 504 :=
          mul_le_mul hdm0_le hdm1_le (le_of_lt hdm1_pos) (by positivity)
      _ = (2 : Int) ^ 966 := by rw [← pow_add]
  have hlam_le : |st.lam m1 m0| ≤ (2 : Int) ^ 462 := by omega
  have hlam_sq : |st.lam m1 m0 * st.lam m1 m0| ≤ (2 : Int) ^ 924 := by
    rw [abs_mul]
    calc |st.lam m1 m0| * |st.lam m1 m0| ≤ (2 : Int) ^ 462 * (2 : Int) ^ 462 :=
          mul_le_mul hlam_le hlam_le (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 924 := by rw [← pow_add]
  have hsum : |st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0| ≤ (2 : Int) ^ 967 :=
    (abs_add_le _ _).trans ((add_le_add hprod_d hlam_sq).trans
      (two_pow_add_le_pow (a := 966) (b := 924) (c := 967) (by decide) (by decide)))
  have hdden : |DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0)| ≤ (2 : Int) ^ 977 := by
    rw [abs_mul, abs_of_pos (by unfold DELTA_DEN; decide)]
    have h1 : DELTA_DEN ≤ (2 : Int) ^ 10 := by unfold DELTA_DEN; decide
    calc DELTA_DEN * |st.d (m - 1) * st.d (m + 1) + st.lam m1 m0 * st.lam m1 m0|
        ≤ (2 : Int) ^ 10 * (2 : Int) ^ 967 := mul_le_mul h1 hsum (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 977 := by rw [← pow_add]
  exact ⟨hdm0_pos, hdm0_le, hdm_pos, hdm_le, hdm1_pos, hdm1_le,
         hdm_sq, hdnum_sq, hprod_d, hlam_le, hlam_sq, hsum, hdden⟩

-- ============================================================================
-- 2. Adjacent Column Swap Determinant & Exact Integer Swap Step (`swap_step`)
-- ============================================================================

theorem swapCol_det {k : Nat} (m0 m1 : Fin k) (hne : m0 ≠ m1) :
    let P : Matrix (Fin k) (Fin k) Int :=
      Matrix.of (fun r s => if r = Equiv.swap m0 m1 s then (1 : Int) else 0)
    P.det = 1 ∨ P.det = -1 := by
  dsimp only
  let σ : Equiv.Perm (Fin k) := Equiv.swap m0 m1
  let P : Matrix (Fin k) (Fin k) Int := Matrix.of (fun r s => if r = σ s then (1 : Int) else 0)
  have hP : P = (1 : Matrix (Fin k) (Fin k) Int).submatrix σ id := by
    ext r s; simp only [P, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    have : (r = σ s) ↔ (σ r = s) := by
      constructor <;> intro h
      · rw [h, Equiv.swap_apply_self]
      · rw [← h, Equiv.swap_apply_self]
    by_cases h : r = σ s
    · rw [if_pos h, if_pos (this.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
  have hdet : P.det = (Equiv.Perm.sign σ : Int) := by
    rw [hP, Matrix.det_permute, Matrix.det_one, mul_one]; rfl
  rw [hdet]
  have hsgn : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hne
  rw [hsgn]; right; rfl

/-- Complete verified de Weger swap transition at `(m-1, m)` when Lovász fails. -/
theorem swap_step {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred_lt : ∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1))
    (hlov_lt : ∀ i : Fin k, (hi : i.val + 1 < m) →
      DELTA_NUM * (st.d (i.val + 1)) ^ 2 ≤
        DELTA_DEN * (st.d i.val * st.d (i.val + 2) + (st.lam ⟨i.val + 1, by omega⟩ i) ^ 2))
    (hnorm_ne : ∀ i : Fin k, i.val ≠ m → normSqZ (st.B i) ≤ (2 : Int) ^ 506)
    (hred_m : 2 * |st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ st.d m)
    (hmu_m : ∀ j : Fin k, j.val < m → |mu ⟨m, hmk⟩ j| ≤ (2 : ℚ) ^ (506 + (k - 1 - m)))
    (hfail : DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) <
             DELTA_NUM * (st.d m) ^ 2) :
    let m0 : Fin k := ⟨m - 1, by omega⟩
    let m1 : Fin k := ⟨m, hmk⟩
    let T3 : Int := st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2
    let st' : LLLState k :=
      { B := fun i t => if i = m0 then st.B m1 t else if i = m1 then st.B m0 t else st.B i t
        lam := fun i j =>
          if i = m0 ∧ j < m0 then st.lam m1 j
          else if i = m1 ∧ j < m0 then st.lam m0 j
          else if m1 < i ∧ j = m0 then (st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1) / st.d m
          else if m1 < i ∧ j = m1 then (st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1) / st.d m
          else st.lam i j
        d := fun j => if j = m then T3 / st.d m else st.d j }
    -- Exact divisibilities and bit-width bounds for all `swap_lam_post` & `d[m]` operations
    (st.d m ∣ T3 ∧
     ∀ i : Fin k, m1 < i →
       let T2 := st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1
       let T4 := st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1
       st.d m ∣ T2 ∧ st.d m ∣ T4 ∧
       |st.lam m1 m0 * st.lam i m0| ≤ (2 : Int) ^ 1220 ∧
       |st.d (m - 1) * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
       |T2| ≤ (2 : Int) ^ 1221 ∧
       |st.d (m + 1) * st.lam i m0| ≤ (2 : Int) ^ 1262 ∧
       |st.lam m1 m0 * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
       |T4| ≤ (2 : Int) ^ 1263) ∧
    -- Potential strictly shrinks by 29/30
    30 * pot st' < 29 * pot st ∧
    -- Main LLL invariant preserved at `m' = if m = 1 then 1 else m - 1`
    LLLInv basis0 (if m = 1 then 1 else m - 1) st' := by
  dsimp only
  set m0 : Fin k := ⟨m - 1, by omega⟩
  set m1 : Fin k := ⟨m, hmk⟩
  have hm0_ne_m1 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; dsimp only [m0, m1] at this; omega
  have hm0_lt_m1 : m0 < m1 := by change m - 1 < m; omega
  have hm0_succ : m0.val + 1 = m := by dsimp only [m0]; omega
  have hdm_eq : (st.d m : ℚ) = (st.d (m - 1) : ℚ) * normSqQ (bstar m0) := by
    have h := gs.d_eq m0; rw [hm0_succ] at h; exact h
  have hdm1_eq : (st.d (m + 1) : ℚ) = (st.d m : ℚ) * normSqQ (bstar m1) := gs.d_eq m1
  set T3 : Int := st.d (m - 1) * st.d (m + 1) + (st.lam m1 m0) ^ 2
  -- 1. Construct swapped Gram-Schmidt basis `(bstar', mu')`
  let v : Fin k → ℚ := fun t => bstar m1 t + mu m1 m0 * bstar m0 t
  have hv_orth_other : ∀ r : Fin k, r ≠ m0 → r ≠ m1 → dotQ v (bstar r) = 0 := by
    intro r hr0 hr1
    unfold dotQ v
    have hterm : ∀ t : Fin k, (bstar m1 t + mu m1 m0 * bstar m0 t) * bstar r t =
        bstar m1 t * bstar r t + mu m1 m0 * (bstar m0 t * bstar r t) := fun t => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change dotQ (bstar m1) (bstar r) + mu m1 m0 * dotQ (bstar m0) (bstar r) = 0
    rw [gs.orth m1 r hr1.symm, gs.orth m0 r hr0.symm]; ring
  have hv_norm : normSqQ v = normSqQ (bstar m1) + (mu m1 m0) ^ 2 * normSqQ (bstar m0) := by
    unfold normSqQ dotQ v
    have h1 : ∀ t : Fin k, (bstar m1 t + mu m1 m0 * bstar m0 t) * (bstar m1 t + mu m1 m0 * bstar m0 t) =
        bstar m1 t * bstar m1 t + 2 * mu m1 m0 * (bstar m1 t * bstar m0 t) + (mu m1 m0) ^ 2 * (bstar m0 t * bstar m0 t) := by
      intro t; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have horth := gs.orth m1 m0 hm0_ne_m1.symm
    unfold dotQ at horth
    rw [horth]; ring
  have hv_pos : 0 < normSqQ v := by
    rw [hv_norm]
    have h1 := gs.norm_pos m1
    have h2 := mul_nonneg (sq_nonneg (mu m1 m0)) (normSqQ_nonneg (bstar m0))
    linarith
  have hv_ne0 : normSqQ v ≠ 0 := ne_of_gt hv_pos
  have hbm0_dot_v : dotQ (bstar m0) v = mu m1 m0 * normSqQ (bstar m0) := by
    unfold normSqQ; unfold dotQ v
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h2 : ∑ t : Fin k, bstar m0 t * (mu m1 m0 * bstar m0 t) = mu m1 m0 * ∑ t : Fin k, bstar m0 t * bstar m0 t := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [h2]
    have horth := gs.orth m0 m1 hm0_ne_m1
    unfold dotQ at horth
    rw [horth, zero_add]
  let nu : ℚ := mu m1 m0 * normSqQ (bstar m0) / normSqQ v
  let w : Fin k → ℚ := fun t => bstar m0 t - nu * v t
  have hw_orth_v : dotQ w v = 0 := by
    unfold dotQ w
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    change dotQ (bstar m0) v - nu * normSqQ v = 0
    rw [hbm0_dot_v]; dsimp only [nu]; field_simp [hv_ne0]; ring
  have hw_orth_other : ∀ r : Fin k, r ≠ m0 → r ≠ m1 → dotQ w (bstar r) = 0 := by
    intro r hr0 hr1
    unfold dotQ w
    have hterm : ∀ t : Fin k, (bstar m0 t - nu * v t) * bstar r t =
        bstar m0 t * bstar r t - nu * (v t * bstar r t) := fun t => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change dotQ (bstar m0) (bstar r) - nu * dotQ v (bstar r) = 0
    rw [gs.orth m0 r hr0.symm, hv_orth_other r hr0 hr1]; ring
  have hw_norm : normSqQ w = normSqQ (bstar m0) * normSqQ (bstar m1) / normSqQ v := by
    have h1 : normSqQ w = normSqQ (bstar m0) - 2 * nu * dotQ (bstar m0) v + nu ^ 2 * normSqQ v := by
      unfold normSqQ; unfold dotQ w
      have ht : ∀ t : Fin k, (bstar m0 t - nu * v t) * (bstar m0 t - nu * v t) =
          bstar m0 t * bstar m0 t - 2 * nu * (bstar m0 t * v t) + nu ^ 2 * (v t * v t) := fun t => by ring
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hbm0_dot_v]; dsimp only [nu]
    field_simp [hv_ne0]
    rw [hv_norm]; ring
  have hw_pos : 0 < normSqQ w := by
    rw [hw_norm]
    exact div_pos (mul_pos (gs.norm_pos m0) (gs.norm_pos m1)) hv_pos
  let bstar' : Fin k → Fin k → ℚ := fun r =>
    if r = m0 then v else if r = m1 then w else bstar r
  let mu' : Fin k → Fin k → ℚ := fun i j =>
    if i = m0 then (if j = m0 then 1 else if j < m0 then mu m1 j else 0)
    else if i = m1 then (if j = m1 then 1 else if j = m0 then nu else if j < m0 then mu m0 j else 0)
    else if m1 < i ∧ j = m0 then (mu m1 m0 * normSqQ (bstar m0) * mu i m0 + normSqQ (bstar m1) * mu i m1) / normSqQ v
    else if m1 < i ∧ j = m1 then mu i m0 - mu m1 m0 * mu i m1
    else mu i j
  let B' : Fin k → Fin k → Int := fun i t =>
    if i = m0 then st.B m1 t else if i = m1 then st.B m0 t else st.B i t
  -- Basic properties of `(bstar', mu', B')`
  have horth' : ∀ i j : Fin k, i ≠ j → dotQ (bstar' i) (bstar' j) = 0 := by
    intro i j hij
    dsimp only [bstar']
    by_cases hi0 : i = m0 <;> by_cases hj0 : j = m0
    · exact absurd (hi0.trans hj0.symm) hij
    · by_cases hj1 : j = m1
      · simp only [hi0, hj0, hj1, hm0_ne_m1.symm, ↓reduceIte]; rw [dotQ_comm]; exact hw_orth_v
      · simp only [hi0, hj0, hj1, ↓reduceIte]; exact hv_orth_other j hj0 hj1
    · by_cases hi1 : i = m1
      · simp only [hi0, hj0, hi1, hm0_ne_m1.symm, ↓reduceIte]; exact hw_orth_v
      · simp only [hi0, hj0, hi1, ↓reduceIte]; rw [dotQ_comm]; exact hv_orth_other i hi0 hi1
    · by_cases hi1 : i = m1 <;> by_cases hj1 : j = m1
      · exact absurd (hi1.trans hj1.symm) hij
      · simp only [hi0, hj0, hi1, hj1, hm0_ne_m1.symm, ↓reduceIte]; exact hw_orth_other j hj0 hj1
      · simp only [hi0, hj0, hi1, hj1, hm0_ne_m1.symm, ↓reduceIte]; rw [dotQ_comm]; exact hw_orth_other i hi0 hi1
      · simp only [hi0, hj0, hi1, hj1, ↓reduceIte]; exact gs.orth i j hij
  have hpos' : ∀ i : Fin k, 0 < normSqQ (bstar' i) := by
    intro i; dsimp only [bstar']
    by_cases hi0 : i = m0
    · simp only [hi0, ↓reduceIte]; exact hv_pos
    · by_cases hi1 : i = m1
      · simp only [hi0, hi1, hm0_ne_m1.symm, ↓reduceIte]; exact hw_pos
      · simp only [hi0, hi1, ↓reduceIte]; exact gs.norm_pos i
  have hdiag' : ∀ i : Fin k, mu' i i = 1 := by
    intro i; dsimp only [mu']
    by_cases hi0 : i = m0
    · simp [hi0]
    · by_cases hi1 : i = m1
      · simp [hi0, hi1, hm0_ne_m1.symm]
      · have hnot1 : ¬(m1 < i ∧ i = m0) := fun h => hi0 h.2
        have hnot2 : ¬(m1 < i ∧ i = m1) := fun h => hi1 h.2
        simp [hi0, hi1, hnot1, hnot2, gs.diag_one]
  have hupper' : ∀ i j : Fin k, i < j → mu' i j = 0 := by
    intro i j hij; dsimp only [mu']
    by_cases hi0 : i = m0
    · subst hi0
      have hne : j ≠ m0 := ne_of_gt hij
      have hnotlt : ¬(j < m0) := not_lt.mpr (le_of_lt hij)
      simp [hne, hnotlt]
    · by_cases hi1 : i = m1
      · subst hi1
        have hne1 : j ≠ m1 := ne_of_gt hij
        have hne0 : j ≠ m0 := ne_of_gt (lt_trans hm0_lt_m1 hij)
        have hnotlt : ¬(j < m0) := not_lt.mpr (le_of_lt (lt_trans hm0_lt_m1 hij))
        simp [hi0, hne1, hne0, hnotlt]
      · have hnot1 : ¬(m1 < i ∧ j = m0) := by
          intro ⟨h1, h2⟩; subst h2; exact not_lt.mpr (le_of_lt (lt_trans hm0_lt_m1 h1)) hij
        have hnot2 : ¬(m1 < i ∧ j = m1) := by
          intro ⟨h1, h2⟩; subst h2; exact not_lt.mpr (le_of_lt h1) hij
        simp [hi0, hi1, hnot1, hnot2, gs.upper_zero i j hij]
  -- Decomposition `B' i t = ∑ r, mu' i r * bstar' r t`
  have hdecomp' : ∀ i t : Fin k, (B' i t : ℚ) = ∑ r : Fin k, mu' i r * bstar' r t := by
    intro i t
    -- Split any sum over `Fin k` into `m0`, `m1`, and `r ∉ {m0, m1}`
    have hsplit : ∀ f : Fin k → ℚ,
        ∑ r : Fin k, f r = f m0 + f m1 + ∑ r ∈ (Finset.univ.erase m0).erase m1, f r := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm0_ne_m1.symm, Finset.mem_univ m1⟩)]
      ring
    rw [hsplit (fun r => mu' i r * bstar' r t)]
    have hbm0' : bstar' m0 t = v t := by simp [bstar']
    have hbm1' : bstar' m1 t = w t := by simp [bstar', hm0_ne_m1.symm]
    rw [hbm0', hbm1']
    dsimp only [B']
    by_cases hi0 : i = m0
    · rw [hi0, if_pos rfl, gs.decomp m1 t, hsplit (fun r => mu m1 r * bstar r t)]
      have hrest : ∑ r ∈ (Finset.univ.erase m0).erase m1, mu' m0 r * bstar' r t =
          ∑ r ∈ (Finset.univ.erase m0).erase m1, mu m1 r * bstar r t := by
        apply Finset.sum_congr rfl; intro r hr
        have hr1 : r ≠ m1 := (Finset.mem_erase.mp hr).1
        have hr0 : r ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp only [bstar', mu', hr0, hr1, ↓reduceIte]
        by_cases hlt : r < m0
        · simp [hlt]
        · rw [if_neg hlt]
          have hgt : m1 < r := by
            change m < r.val
            have : r.val ≠ m - 1 := fun h => hr0 (Fin.ext h)
            have : r.val ≠ m := fun h => hr1 (Fin.ext h)
            have : ¬(r.val < m - 1) := hlt
            omega
          rw [gs.upper_zero m1 r hgt]
      rw [hrest]
      have hmu0 : mu' m0 m0 = 1 := by simp [mu']
      have hmu1 : mu' m0 m1 = 0 := by simp [mu', hm0_ne_m1.symm, show ¬(m1 < m0) from not_lt.mpr (le_of_lt hm0_lt_m1)]
      rw [hmu0, hmu1, gs.diag_one m1]; dsimp only [v]; ring
    · by_cases hi1 : i = m1
      · rw [hi1, if_neg hm0_ne_m1.symm, if_pos rfl, gs.decomp m0 t, hsplit (fun r => mu m0 r * bstar r t)]
        have hrest : ∑ r ∈ (Finset.univ.erase m0).erase m1, mu' m1 r * bstar' r t =
            ∑ r ∈ (Finset.univ.erase m0).erase m1, mu m0 r * bstar r t := by
          apply Finset.sum_congr rfl; intro r hr
          have hr1 : r ≠ m1 := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp only [bstar', mu', hm0_ne_m1.symm, hr0, hr1, ↓reduceIte]
          by_cases hlt : r < m0
          · simp [hlt]
          · rw [if_neg hlt]
            have hgt : m0 < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hr0)
            rw [gs.upper_zero m0 r hgt]
        rw [hrest]
        have hmu0 : mu' m1 m0 = nu := by simp [mu', hm0_ne_m1, hm0_ne_m1.symm]
        have hmu1 : mu' m1 m1 = 1 := by simp [mu', hm0_ne_m1.symm]
        rw [hmu0, hmu1, gs.diag_one m0, gs.upper_zero m0 m1 hm0_lt_m1]; dsimp only [w]; ring
      · rw [if_neg hi0, if_neg hi1, gs.decomp i t, hsplit (fun r => mu i r * bstar r t)]
        have hrest : ∑ r ∈ (Finset.univ.erase m0).erase m1, mu' i r * bstar' r t =
            ∑ r ∈ (Finset.univ.erase m0).erase m1, mu i r * bstar r t := by
          apply Finset.sum_congr rfl; intro r hr
          have hr1 : r ≠ m1 := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ m0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp only [bstar', mu', hi0, hi1, hr0, hr1, and_false, ↓reduceIte]
        rw [hrest]
        by_cases hgt : m1 < i
        · have hmu0 : mu' i m0 = (mu m1 m0 * normSqQ (bstar m0) * mu i m0 + normSqQ (bstar m1) * mu i m1) / normSqQ v := by
            simp [mu', hi0, hi1, hgt]
          have hmu1 : mu' i m1 = mu i m0 - mu m1 m0 * mu i m1 := by
            dsimp only [mu']; rw [if_neg hi0, if_neg hi1, if_neg (by intro h; exact hm0_ne_m1 h.2.symm), if_pos ⟨hgt, rfl⟩]
          rw [hmu0, hmu1]
          have hkey : (mu m1 m0 * normSqQ (bstar m0) * mu i m0 + normSqQ (bstar m1) * mu i m1) / normSqQ v * v t +
              (mu i m0 - mu m1 m0 * mu i m1) * w t = mu i m0 * bstar m0 t + mu i m1 * bstar m1 t := by
            have hw_t : w t = bstar m0 t - nu * v t := rfl
            have hv_t : v t = bstar m1 t + mu m1 m0 * bstar m0 t := rfl
            rw [hw_t, hv_t]; dsimp only [nu]
            field_simp [hv_ne0]
            rw [hv_norm]; ring
          linarith
        · have hlt0 : i < m0 := by
            change i.val < m - 1
            have : i.val ≠ m - 1 := fun h => hi0 (Fin.ext h)
            have : i.val ≠ m := fun h => hi1 (Fin.ext h)
            have : ¬(m < i.val) := hgt
            omega
          have hmu0 : mu' i m0 = 0 := by
            simp only [mu', hi0, hi1, hgt, false_and, ↓reduceIte]; exact gs.upper_zero i m0 hlt0
          have hmu1 : mu' i m1 = 0 := by
            simp only [mu', hi0, hi1, hgt, false_and, ↓reduceIte]; exact gs.upper_zero i m1 (lt_trans hlt0 hm0_lt_m1)
          rw [hmu0, hmu1, gs.upper_zero i m0 hlt0, gs.upper_zero i m1 (lt_trans hlt0 hm0_lt_m1)]; ring
  have hdot' : ∀ i j : Fin k, (dotZ (B' i) (B' j) : ℚ) = ∑ r : Fin k, mu' i r * mu' j r * normSqQ (bstar' r) := by
    intro i j
    rw [← dotQ_cast]; unfold dotQ
    simp_rw [hdecomp' i, hdecomp' j]
    calc ∑ t : Fin k, (∑ r : Fin k, mu' i r * bstar' r t) * (∑ s : Fin k, mu' j s * bstar' s t)
        = ∑ r : Fin k, ∑ s : Fin k, (mu' i r * mu' j s) * dotQ (bstar' r) (bstar' s) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _; unfold dotQ; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _; ring
      _ = ∑ r : Fin k, mu' i r * mu' j r * normSqQ (bstar' r) := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single r]
          · unfold normSqQ; ring
          · intro s _ hne; rw [horth' r s hne.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
  -- Product of `normSqQ (bstar' r)` for `r < l`
  have hprod_lt_m : ∀ l ≤ m - 1,
      (∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < l), normSqQ (bstar' r)) = (st.d l : ℚ) := by
    intro l hl
    rw [gs.d_prod l (by omega)]
    apply Finset.prod_congr rfl; intro r hr
    have hrlt : r.val < l := (Finset.mem_filter.mp hr).2
    have hr0 : r ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [m0] at this; omega
    have hr1 : r ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m1] at this; omega
    simp [bstar', hr0, hr1]
  have hprod_at_m :
      (∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), normSqQ (bstar' r)) =
      (st.d (m - 1) : ℚ) * normSqQ v := by
    have hfilt : Finset.univ.filter (fun r : Fin k => r.val < m) =
        insert m0 (Finset.univ.filter (fun r : Fin k => r.val < m - 1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m0]; omega
    rw [hfilt, Finset.prod_insert (by simp [m0]), hprod_lt_m (m - 1) le_rfl]
    simp [bstar', mul_comm]
  have hprod_ge_m1 : ∀ l, m + 1 ≤ l → l ≤ k →
      (∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < l), normSqQ (bstar' r)) = (st.d l : ℚ) := by
    intro l hl1 hl2
    induction l with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = m
      · rw [hj]
        have hfilt : Finset.univ.filter (fun r : Fin k => r.val < m + 1) =
            insert m1 (Finset.univ.filter (fun r : Fin k => r.val < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m1]; omega
        rw [hfilt, Finset.prod_insert (by simp [m1]), hprod_at_m]
        have hbm1 : normSqQ (bstar' m1) = normSqQ w := by simp [bstar', hm0_ne_m1.symm]
        rw [hbm1, hw_norm, hdm1_eq, hdm_eq]
        field_simp [hv_ne0]
      · have hfilt : Finset.univ.filter (fun r : Fin k => r.val < j + 1) =
            insert ⟨j, by omega⟩ (Finset.univ.filter (fun r : Fin k => r.val < j)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, Finset.prod_insert (by simp), ih (by omega) (by omega), gs.d_eq ⟨j, by omega⟩]
        have hj0 : (⟨j, by omega⟩ : Fin k) ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [m0] at this; omega
        have hj1 : (⟨j, by omega⟩ : Fin k) ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m1] at this; omega
        simp [bstar', hj0, hj1, mul_comm]
  -- 2. Integrality of `d_new = d(m-1) * ‖v‖²` and `d m ∣ T3`
  have ⟨d_new, hd_new_eq⟩ : ∃ z : Int, (z : ℚ) = (st.d (m - 1) : ℚ) * normSqQ v := by
    obtain ⟨z, hz⟩ := gram_det_int_raw B' bstar' mu' hdiag' hupper' hdot' (m - 1) (by omega) m0 m0
    refine ⟨z, ?_⟩
    rw [hz, hprod_lt_m (m - 1) le_rfl]
    congr 1
    rw [Finset.sum_eq_single m0]
    · simp [m0, bstar', hdiag']
    · intro r _ hne
      by_cases hr : m - 1 ≤ r.val
      · rw [if_pos hr]
        have hgt : m0 < r := by change m - 1 < r.val; have : r.val ≠ m - 1 := fun h => hne (Fin.ext h); omega
        rw [hupper' m0 r hgt, zero_mul, zero_mul]
      · rw [if_neg hr]
    · intro h; exact absurd (Finset.mem_univ m0) h
  have hT3_eq : T3 = st.d m * d_new := by
    have hQ : (T3 : ℚ) = (st.d m : ℚ) * (d_new : ℚ) := by
      dsimp only [T3]; push_cast
      rw [hd_new_eq, hv_norm, hdm1_eq, gs.lam_eq m1 m0 hm0_lt_m1, hm0_succ, hdm_eq]
      ring
    exact_mod_cast hQ
  have hdm_pos : 0 < st.d m := gs.d_pos m (by omega)
  have hdm_dvd_T3 : st.d m ∣ T3 := ⟨d_new, hT3_eq⟩
  have hT3_div : T3 / st.d m = d_new := by rw [hT3_eq, Int.mul_ediv_cancel_left _ (by omega)]
  have hd_new_pos : 0 < d_new := by
    have hQ : (0 : ℚ) < (d_new : ℚ) := by
      rw [hd_new_eq]; exact mul_pos (by exact_mod_cast gs.d_pos (m - 1) (by omega)) hv_pos
    exact_mod_cast hQ
  have hd_new_shrink : 30 * d_new < 29 * st.d m := by
    have h1 : DELTA_DEN * (st.d m * d_new) < DELTA_NUM * (st.d m * st.d m) := by
      rw [← hT3_eq, ← sq]; exact hfail
    unfold DELTA_DEN DELTA_NUM at h1
    nlinarith
  have hd_new_lt : d_new < st.d m := by omega
  have hd_new_bound : d_new ≤ M0_INT ^ m := (le_of_lt hd_new_lt).trans (gs.d_bound m (by omega))
  -- 3. Integrality and bounds for `swap_lam_post` (`i > m1`)
  have hpost : ∀ i : Fin k, m1 < i →
      let T2 := st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1
      let T4 := st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1
      st.d m ∣ T2 ∧ st.d m ∣ T4 ∧
      ((T2 / st.d m : Int) : ℚ) = (d_new : ℚ) * mu' i m0 ∧
      ((T4 / st.d m : Int) : ℚ) = (st.d (m + 1) : ℚ) * mu' i m1 ∧
      |st.lam m1 m0 * st.lam i m0| ≤ (2 : Int) ^ 1220 ∧
      |st.d (m - 1) * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
      |T2| ≤ (2 : Int) ^ 1221 ∧
      |st.d (m + 1) * st.lam i m0| ≤ (2 : Int) ^ 1262 ∧
      |st.lam m1 m0 * st.lam i m1| ≤ (2 : Int) ^ 1220 ∧
      |T4| ≤ (2 : Int) ^ 1263 := by
    intro i hi
    dsimp only
    have hi0 : i ≠ m0 := ne_of_gt (lt_trans hm0_lt_m1 hi)
    have hi1 : i ≠ m1 := ne_of_gt hi
    have hnorm_i : normSqZ (st.B i) ≤ (2 : Int) ^ 506 := hnorm_ne i (by intro h; exact hi1 (Fin.ext h))
    have hli0 : |st.lam i m0| ≤ (2 : Int) ^ 757 := gs.lam_bound_of_normSq hk12 i m0 (lt_trans hm0_lt_m1 hi) hnorm_i
    have hli1 : |st.lam i m1| ≤ (2 : Int) ^ 757 := gs.lam_bound_of_normSq hk12 i m1 hi hnorm_i
    have hlovb := lovasz_bounds hk12 gs m hm1 hmk hred_m
    have hdm0_le : st.d (m - 1) ≤ (2 : Int) ^ 462 := hlovb.2.1
    have hdm1_le : st.d (m + 1) ≤ (2 : Int) ^ 504 := hlovb.2.2.2.2.2.1
    have hlm10_le : |st.lam m1 m0| ≤ (2 : Int) ^ 462 := hlovb.2.2.2.2.2.2.2.2.2.1
    have hp1 : |st.lam m1 m0 * st.lam i m0| ≤ (2 : Int) ^ 1220 := by
      rw [abs_mul]
      calc |st.lam m1 m0| * |st.lam i m0| ≤ (2 : Int) ^ 462 * (2 : Int) ^ 757 :=
            mul_le_mul hlm10_le hli0 (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 1219 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1220 := pow_le_pow_right₀ (by decide) (by decide)
    have hp2 : |st.d (m - 1) * st.lam i m1| ≤ (2 : Int) ^ 1220 := by
      rw [abs_mul, abs_of_pos hlovb.1]
      calc st.d (m - 1) * |st.lam i m1| ≤ (2 : Int) ^ 462 * (2 : Int) ^ 757 :=
            mul_le_mul hdm0_le hli1 (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 1219 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1220 := pow_le_pow_right₀ (by decide) (by decide)
    have hT2_le : |st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1| ≤ (2 : Int) ^ 1221 :=
      (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans
        (two_pow_add_le_pow (a := 1220) (b := 1220) (c := 1221) (by decide) (by decide)))
    have hp3 : |st.d (m + 1) * st.lam i m0| ≤ (2 : Int) ^ 1262 := by
      rw [abs_mul, abs_of_pos hlovb.2.2.2.2.1]
      calc st.d (m + 1) * |st.lam i m0| ≤ (2 : Int) ^ 504 * (2 : Int) ^ 757 :=
            mul_le_mul hdm1_le hli0 (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 1261 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1262 := pow_le_pow_right₀ (by decide) (by decide)
    have hp4 : |st.lam m1 m0 * st.lam i m1| ≤ (2 : Int) ^ 1220 := by
      rw [abs_mul]
      calc |st.lam m1 m0| * |st.lam i m1| ≤ (2 : Int) ^ 462 * (2 : Int) ^ 757 :=
            mul_le_mul hlm10_le hli1 (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 1219 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1220 := pow_le_pow_right₀ (by decide) (by decide)
    have hT4_le : |st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1| ≤ (2 : Int) ^ 1263 :=
      (abs_sub _ _).trans ((add_le_add hp3 hp4).trans
        (two_pow_add_le_pow (a := 1262) (b := 1220) (c := 1263) (by decide) (by decide)))
    -- Divisibility for T2
    have ⟨z2, hz2⟩ : ∃ z : Int, (z : ℚ) = (d_new : ℚ) * mu' i m0 := by
      obtain ⟨z, hz⟩ := gram_det_int_raw B' bstar' mu' hdiag' hupper' hdot' (m - 1) (by omega) i m0
      refine ⟨z, ?_⟩
      rw [hz, hprod_lt_m (m - 1) le_rfl, hd_new_eq]
      have hsum : (∑ r : Fin k, if m - 1 ≤ r.val then mu' i r * mu' m0 r * normSqQ (bstar' r) else 0) =
          mu' i m0 * normSqQ v := by
        rw [Finset.sum_eq_single m0]
        · simp [m0, bstar', hdiag']
        · intro r _ hne
          by_cases hr : m - 1 ≤ r.val
          · rw [if_pos hr]
            have hgt : m0 < r := by change m - 1 < r.val; have : r.val ≠ m - 1 := fun h => hne (Fin.ext h); omega
            rw [hupper' m0 r hgt, mul_zero, zero_mul]
          · rw [if_neg hr]
        · intro h; exact absurd (Finset.mem_univ m0) h
      rw [hsum]; ring
    have hT2_eq : st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1 = st.d m * z2 := by
      have hQ : ((st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1 : Int) : ℚ) = (st.d m : ℚ) * (z2 : ℚ) := by
        push_cast
        rw [hz2, hd_new_eq, gs.lam_eq m1 m0 hm0_lt_m1, gs.lam_eq i m0 (lt_trans hm0_lt_m1 hi),
            gs.lam_eq i m1 hi, hm0_succ, hdm1_eq, hdm_eq]
        have hmu_im0 : mu' i m0 = (mu m1 m0 * normSqQ (bstar m0) * mu i m0 + normSqQ (bstar m1) * mu i m1) / normSqQ v := by
          simp [mu', hi0, hi1, hi]
        rw [hmu_im0]
        field_simp [hv_ne0]
      exact_mod_cast hQ
    -- Divisibility for T4
    have ⟨z4, hz4⟩ : ∃ z : Int, (z : ℚ) = (st.d (m + 1) : ℚ) * mu' i m1 := by
      obtain ⟨z, hz⟩ := gram_det_int_raw B' bstar' mu' hdiag' hupper' hdot' m hmk i m1
      refine ⟨z, ?_⟩
      rw [hz, hprod_at_m]
      have hsum : (∑ r : Fin k, if m ≤ r.val then mu' i r * mu' m1 r * normSqQ (bstar' r) else 0) =
          mu' i m1 * normSqQ w := by
        rw [Finset.sum_eq_single m1]
        · simp [m1, bstar', hm0_ne_m1.symm, hdiag']
        · intro r _ hne
          by_cases hr : m ≤ r.val
          · rw [if_pos hr]
            have hgt : m1 < r := by change m < r.val; have : r.val ≠ m := fun h => hne (Fin.ext h); omega
            rw [hupper' m1 r hgt, mul_zero, zero_mul]
          · rw [if_neg hr]
        · intro h; exact absurd (Finset.mem_univ m1) h
      rw [hsum, hw_norm, hdm1_eq, hdm_eq]
      field_simp [hv_ne0]
    have hT4_eq : st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1 = st.d m * z4 := by
      have hQ : ((st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1 : Int) : ℚ) = (st.d m : ℚ) * (z4 : ℚ) := by
        push_cast
        rw [hz4, gs.lam_eq m1 m0 hm0_lt_m1, gs.lam_eq i m0 (lt_trans hm0_lt_m1 hi), gs.lam_eq i m1 hi, hm0_succ]
        have hmu_im1 : mu' i m1 = mu i m0 - mu m1 m0 * mu i m1 := by
          dsimp only [mu']; rw [if_neg hi0, if_neg hi1, if_neg (by intro h; exact hm0_ne_m1 h.2.symm), if_pos ⟨hi, rfl⟩]
        rw [hmu_im1]; ring
      exact_mod_cast hQ
    refine ⟨⟨z2, hT2_eq⟩, ⟨z4, hT4_eq⟩, ?_, ?_, hp1, hp2, hT2_le, hp3, hp4, hT4_le⟩
    · rw [hT2_eq, Int.mul_ediv_cancel_left _ (by omega)]; exact hz2
    · rw [hT4_eq, Int.mul_ediv_cancel_left _ (by omega)]; exact hz4
  -- 4. Build `st'` and `GSWitness basis0 st' bstar' mu'`
  set st' : LLLState k :=
    { B := B'
      lam := fun i j =>
        if i = m0 ∧ j < m0 then st.lam m1 j
        else if i = m1 ∧ j < m0 then st.lam m0 j
        else if m1 < i ∧ j = m0 then (st.lam m1 m0 * st.lam i m0 + st.d (m - 1) * st.lam i m1) / st.d m
        else if m1 < i ∧ j = m1 then (st.d (m + 1) * st.lam i m0 - st.lam m1 m0 * st.lam i m1) / st.d m
        else st.lam i j
      d := fun j => if j = m then T3 / st.d m else st.d j }
  have hgs' : GSWitness basis0 st' bstar' mu' := by
    obtain ⟨U, hUdet, hUB⟩ := gs.unimod
    let σ : Equiv.Perm (Fin k) := Equiv.swap m0 m1
    let P : Matrix (Fin k) (Fin k) Int := Matrix.of (fun r s => if r = σ s then (1 : Int) else 0)
    have hPdet := swapCol_det m0 m1 hm0_ne_m1
    refine
      { unimod := ⟨U * P, ?_, ?_⟩
        orth := horth'
        norm_pos := hpos'
        diag_one := hdiag'
        upper_zero := hupper'
        decomp := hdecomp'
        d_zero := by dsimp only [st']; rw [if_neg (by omega)]; exact gs.d_zero
        d_pos := fun j hj => by
          dsimp only [st']
          by_cases hjm : j = m
          · rw [if_pos hjm, hT3_div]; exact hd_new_pos
          · rw [if_neg hjm]; exact gs.d_pos j hj
        d_bound := fun j hj => by
          dsimp only [st']
          by_cases hjm : j = m
          · rw [if_pos hjm, hT3_div, hjm]; exact hd_new_bound
          · rw [if_neg hjm]; exact gs.d_bound j hj
        bstar_bound := fun j => by
          dsimp only [bstar']
          by_cases hj0 : j = m0
          · rw [if_pos hj0]
            have hdm0_posQ : (0 : ℚ) < (st.d (m - 1) : ℚ) := by exact_mod_cast gs.d_pos (m - 1) (by omega)
            have hltQ : (d_new : ℚ) < (st.d m : ℚ) := by exact_mod_cast hd_new_lt
            have hv_le : normSqQ v ≤ normSqQ (bstar m0) := by nlinarith [hd_new_eq, hdm_eq]
            exact hv_le.trans (gs.bstar_bound m0)
          · rw [if_neg hj0]
            by_cases hj1 : j = m1
            · rw [if_pos hj1]
              have hv_ge : normSqQ (bstar m1) ≤ normSqQ v := by
                have h2 := mul_nonneg (sq_nonneg (mu m1 m0)) (normSqQ_nonneg (bstar m0))
                linarith [hv_norm]
              have hw_mul : normSqQ w * normSqQ v = normSqQ (bstar m0) * normSqQ (bstar m1) := by
                rw [hw_norm]; field_simp [hv_ne0]
              have hw_le : normSqQ w ≤ normSqQ (bstar m0) := by
                have hb0_nn := normSqQ_nonneg (bstar m0)
                nlinarith [mul_le_mul_of_nonneg_left hv_ge hb0_nn]
              exact hw_le.trans (gs.bstar_bound m0)
            · rw [if_neg hj1]; exact gs.bstar_bound j
        d_eq := fun j => ?_
        lam_eq := fun i j hji => ?_ }
    · rw [Matrix.det_mul]
      rcases hUdet with h1 | h1 <;> rcases hPdet with h2 | h2 <;> rw [h1, h2] <;> decide
    · intro i t
      have hmul : ∑ r : Fin k, basis0 t r * (U * P) r i = ∑ r : Fin k, basis0 t r * U r (σ i) := by
        simp only [Matrix.mul_apply, P, Matrix.of_apply]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single (σ i)]
        · simp
        · intro s _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmul, ← hUB (σ i) t]
      dsimp only [st', B', σ]
      by_cases hi0 : i = m0
      · subst hi0; simp [Equiv.swap_apply_left]
      · by_cases hi1 : i = m1
        · subst hi1; simp [hi0, Equiv.swap_apply_right]
        · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    · dsimp only [st']
      by_cases hj0 : j = m0
      · subst hj0
        rw [if_pos hm0_succ, if_neg (by dsimp only [m0]; omega), hT3_div, hd_new_eq]
        simp [m0, bstar']
      · by_cases hj1 : j = m1
        · rw [hj1]
          rw [if_neg (show m1.val + 1 ≠ m by dsimp only [m1]; omega),
              if_pos (show m1.val = m from rfl), hT3_div, hd_new_eq]
          simp only [bstar', hm0_ne_m1.symm, ↓reduceIte, hw_norm]
          rw [show m1.val + 1 = m + 1 from rfl, hdm1_eq, hdm_eq]
          field_simp [hv_ne0]
        · have hj_ne : j.val ≠ m := fun h => hj1 (Fin.ext h)
          have hj1_ne : j.val + 1 ≠ m := fun h => hj0 (Fin.ext (by dsimp only [m0]; omega))
          rw [if_neg hj1_ne, if_neg hj_ne]
          simp only [bstar', hj0, hj1, ↓reduceIte]
          exact gs.d_eq j
    · dsimp only [st']
      by_cases h1 : i = m0 ∧ j < m0
      · rcases h1 with ⟨hi, hj⟩
        rw [hi, if_pos ⟨rfl, hj⟩]
        have hj1_ne : j.val + 1 ≠ m := by change j.val < m - 1 at hj; omega
        rw [if_neg hj1_ne]
        have hmu_eq : mu' m0 j = mu m1 j := by simp [mu', ne_of_lt hj, hj]
        rw [hmu_eq]; exact gs.lam_eq m1 j (lt_trans hj hm0_lt_m1)
      · rw [if_neg h1]
        by_cases h2 : i = m1 ∧ j < m0
        · rcases h2 with ⟨hi, hj⟩
          rw [hi, if_pos ⟨rfl, hj⟩]
          have hj1_ne : j.val + 1 ≠ m := by change j.val < m - 1 at hj; omega
          rw [if_neg hj1_ne]
          have hmu_eq : mu' m1 j = mu m0 j := by
            simp [mu', hm0_ne_m1.symm, ne_of_lt (lt_trans hj hm0_lt_m1), ne_of_lt hj, hj]
          rw [hmu_eq]; exact gs.lam_eq m0 j hj
        · rw [if_neg h2]
          by_cases h3 : m1 < i ∧ j = m0
          · rcases h3 with ⟨hi, hj⟩
            rw [if_pos ⟨hi, hj⟩, hj, if_pos hm0_succ, hT3_div]
            exact (hpost i hi).2.2.1
          · rw [if_neg h3]
            by_cases h4 : m1 < i ∧ j = m1
            · rcases h4 with ⟨hi, hj⟩
              rw [if_pos ⟨hi, hj⟩, hj, if_neg (by dsimp only [m1]; omega)]
              exact (hpost i hi).2.2.2.1
            · rw [if_neg h4]
              by_cases him1j : i = m1 ∧ j = m0
              · rcases him1j with ⟨hi, hj⟩
                rw [hi, hj, if_pos hm0_succ, hT3_div, hd_new_eq]
                have hmu_eq : mu' m1 m0 = nu := by simp [mu', hm0_ne_m1, hm0_ne_m1.symm]
                rw [hmu_eq, gs.lam_eq m1 m0 hm0_lt_m1, gs.d_eq m0]
                dsimp only [m0, nu]; field_simp [hv_ne0]
              · have hj1_ne : j.val + 1 ≠ m := by
                  intro heq
                  have hj0 : j = m0 := Fin.ext (by dsimp only [m0]; omega)
                  by_cases hi0 : i = m0
                  · exact ne_of_lt hji (hj0.trans hi0.symm)
                  · by_cases hi1 : i = m1
                    · exact him1j ⟨hi1, hj0⟩
                    · have hgt : m1 < i := by
                        change m < i.val
                        have : m - 1 < i.val := by change m0.val < i.val; rw [← hj0]; exact hji
                        have : i.val ≠ m := fun h => hi1 (Fin.ext h)
                        omega
                      exact h3 ⟨hgt, hj0⟩
                rw [if_neg hj1_ne]
                have hi0 : i ≠ m0 := by intro hi; subst hi; exact h1 ⟨rfl, hji⟩
                have hi1 : i ≠ m1 := by
                  intro hi; subst hi
                  by_cases hj0 : j = m0
                  · exact him1j ⟨rfl, hj0⟩
                  · have hlt : j < m0 := by
                      change j.val < m - 1
                      have : j.val < m := hji
                      have : j.val ≠ m - 1 := fun h => hj0 (Fin.ext h)
                      omega
                    exact h2 ⟨rfl, hlt⟩
                have hmu_eq : mu' i j = mu i j := by
                  simp only [mu', hi0, hi1, ↓reduceIte]
                  rw [if_neg h3, if_neg h4]
                rw [hmu_eq]; exact gs.lam_eq i j hji
  -- 5. Potential strictly shrinks: `30 * pot st' < 29 * pot st`
  have hpot_shrink : 30 * pot st' < 29 * pot st := by
    have hm_mem : m ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hm1, hmk⟩
    have hrest_eq : ∏ j ∈ (Finset.Ico 1 k).erase m, st'.d j = ∏ j ∈ (Finset.Ico 1 k).erase m, st.d j := by
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ m := (Finset.mem_erase.mp hj).1
      simp [st', hne]
    have hrest_pos : 0 < ∏ j ∈ (Finset.Ico 1 k).erase m, st.d j :=
      Finset.prod_pos (fun j hj => gs.d_pos j (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp hj).2).2; omega))
    have hP_eq : ∏ j ∈ Finset.Ico 1 k, st.d j = st.d m * ∏ j ∈ (Finset.Ico 1 k).erase m, st.d j :=
      (Finset.mul_prod_erase (Finset.Ico 1 k) st.d hm_mem).symm
    have hP'_eq : ∏ j ∈ Finset.Ico 1 k, st'.d j = d_new * ∏ j ∈ (Finset.Ico 1 k).erase m, st.d j := by
      rw [← Finset.mul_prod_erase (Finset.Ico 1 k) st'.d hm_mem, hrest_eq]
      simp [st', hT3_div]
    have hP_pos : 0 < ∏ j ∈ Finset.Ico 1 k, st.d j := by rw [hP_eq]; exact mul_pos hdm_pos hrest_pos
    have hP'_pos : 0 < ∏ j ∈ Finset.Ico 1 k, st'.d j := by rw [hP'_eq]; exact mul_pos hd_new_pos hrest_pos
    have hI : (30 : Int) * (∏ j ∈ Finset.Ico 1 k, st'.d j) < 29 * (∏ j ∈ Finset.Ico 1 k, st.d j) := by
      rw [hP'_eq, hP_eq]
      have := mul_lt_mul_of_pos_right hd_new_shrink hrest_pos
      linarith
    unfold pot
    have h1 : ((∏ j ∈ Finset.Ico 1 k, st'.d j).toNat : Int) = ∏ j ∈ Finset.Ico 1 k, st'.d j :=
      Int.toNat_of_nonneg (le_of_lt hP'_pos)
    have h2 : ((∏ j ∈ Finset.Ico 1 k, st.d j).toNat : Int) = ∏ j ∈ Finset.Ico 1 k, st.d j :=
      Int.toNat_of_nonneg (le_of_lt hP_pos)
    omega
  -- 6. Prove `LLLInv basis0 (if m = 1 then 1 else m - 1) st'`
  have hinv' : LLLInv basis0 (if m = 1 then 1 else m - 1) st' := by
    by_cases hm_eq1 : m = 1
    · rw [if_pos hm_eq1]
      -- Row `m1 = 1` was completely size-reduced (`2 * |lam 1 0| ≤ d 1`), so `normSqZ (st.B m1) ≤ 2^506`!
      have hred_m1_all : ∀ j : Fin k, j < m1 → 2 * |st.lam m1 j| ≤ st.d (j.val + 1) := by
        intro j hj
        have hj0 : j = m0 := Fin.ext (by change j.val < m at hj; dsimp only [m0]; omega)
        rw [hj0, hm0_succ]; exact hred_m
      have hnorm_m1 : normSqZ (st.B m1) ≤ (2 : Int) ^ 506 :=
        gs.sizeReduced_norm_bound hk12 m1 hred_m1_all
      have hnorm_all' : ∀ i : Fin k, normSqZ (st'.B i) ≤ (2 : Int) ^ 506 := by
        intro i
        by_cases hi0 : i = m0
        · have hBeq : st'.B i = st.B m1 := funext fun t => by simp [st', B', hi0]
          rw [hBeq]; exact hnorm_m1
        · by_cases hi1 : i = m1
          · have hBeq : st'.B i = st.B m0 := funext fun t => by dsimp only [st', B']; rw [if_neg hi0, if_pos hi1]
            rw [hBeq]; exact hnorm_ne m0 (by dsimp only [m0]; omega)
          · have hBeq : st'.B i = st.B i := funext fun t => by dsimp only [st', B']; rw [if_neg hi0, if_neg hi1]
            rw [hBeq]; exact hnorm_ne i (by intro h; exact hi1 (Fin.ext h))
      exact
        { hm_pos := le_rfl
          hm_le := by omega
          exists_gs := ⟨bstar', mu', hgs',
            fun i hi j hj => by omega,
            fun i hi => by omega,
            fun i _ => hnorm_all' i,
            fun h1lt j _ => (hgs'.mu_bound_of_normSq hk12 ⟨1, h1lt⟩ j (hnorm_all' _)).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))⟩ }
    · rw [if_neg hm_eq1]
      refine
        { hm_pos := by omega
          hm_le := by omega
          exists_gs := ⟨bstar', mu', hgs', ?_, ?_, ?_, ?_⟩ }
      · intro i hi j hj
        have hi0 : i ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [m0] at this; omega
        have hi1 : i ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m1] at this; omega
        have hnotgt : ¬(m1 < i) := by change ¬(m < i.val); omega
        have hj1_ne : j.val + 1 ≠ m := by change j.val < i.val at hj; omega
        have hlam_eq : st'.lam i j = st.lam i j := by simp [st', hi0, hi1, hnotgt]
        have hd_eq : st'.d (j.val + 1) = st.d (j.val + 1) := by simp [st', hj1_ne]
        rw [hlam_eq, hd_eq]; exact hred_lt i (by omega) j hj
      · intro i hi
        have hdi : st'.d i.val = st.d i.val := by simp [st', show i.val ≠ m by omega]
        have hdi1 : st'.d (i.val + 1) = st.d (i.val + 1) := by simp [st', show i.val + 1 ≠ m by omega]
        have hdi2 : st'.d (i.val + 2) = st.d (i.val + 2) := by simp [st', show i.val + 2 ≠ m by omega]
        have hi1_ne0 : (⟨i.val + 1, by omega⟩ : Fin k) ≠ m0 := fun h => by have := congrArg Fin.val h; dsimp only [m0] at this; omega
        have hi1_ne1 : (⟨i.val + 1, by omega⟩ : Fin k) ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp only [m1] at this; omega
        have hi1_notgt : ¬(m1 < (⟨i.val + 1, by omega⟩ : Fin k)) := by change ¬(m < i.val + 1); omega
        have hlam_eq : st'.lam ⟨i.val + 1, by omega⟩ i = st.lam ⟨i.val + 1, by omega⟩ i := by
          simp [st', hi1_ne0, hi1_ne1, hi1_notgt]
        rw [hdi, hdi1, hdi2, hlam_eq]
        exact hlov_lt i (by omega)
      · intro i hi
        have hi0 : i ≠ m0 := fun h => hi (by have := congrArg Fin.val h; dsimp only [m0] at this; exact this)
        by_cases hi1 : i = m1
        · have hBeq : st'.B i = st.B m0 := funext fun t => by dsimp only [st', B']; rw [if_neg hi0, if_pos hi1]
          rw [hBeq]; exact hnorm_ne m0 (by dsimp only [m0]; omega)
        · have hBeq : st'.B i = st.B i := funext fun t => by dsimp only [st', B']; rw [if_neg hi0, if_neg hi1]
          rw [hBeq]; exact hnorm_ne i (fun h => hi1 (Fin.ext h))
      · intro hm_lt j hj
        have hjlt : j < m0 := hj
        have hmu_eq : mu' ⟨m - 1, hm_lt⟩ j = mu m1 j := by
          change mu' m0 j = mu m1 j
          simp [mu', ne_of_lt hjlt, hjlt]
        rw [hmu_eq]
        have hexp : 506 + (k - 1 - m) = 505 + (k - 1 - (m - 1)) := by omega
        rw [← hexp]
        exact hmu_m j (by omega)
  refine ⟨⟨hdm_dvd_T3, fun i hi => ?_⟩, hpot_shrink, hinv'⟩
  have hp := hpost i hi
  exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
         hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩

/-- Helper to advance `LLLInv` from `m` to `m + 1` once Lovász holds and row `m` is fully size-reduced. -/
theorem advance_m_inv {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred_lt : ∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1))
    (hlov_lt : ∀ i : Fin k, (hi : i.val + 1 < m) →
      DELTA_NUM * (st.d (i.val + 1)) ^ 2 ≤
        DELTA_DEN * (st.d i.val * st.d (i.val + 2) + (st.lam ⟨i.val + 1, by omega⟩ i) ^ 2))
    (hnorm_ne : ∀ i : Fin k, i.val ≠ m → normSqZ (st.B i) ≤ (2 : Int) ^ 506)
    (hred_m : ∀ j : Fin k, j.val < m → 2 * |st.lam ⟨m, hmk⟩ j| ≤ st.d (j.val + 1))
    (hlov_m : DELTA_NUM * (st.d m) ^ 2 ≤
      DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2)) :
    LLLInv basis0 (m + 1) st := by
  have hnorm_m : normSqZ (st.B ⟨m, hmk⟩) ≤ (2 : Int) ^ 506 :=
    gs.sizeReduced_norm_bound hk12 ⟨m, hmk⟩ (fun j hj => hred_m j hj)
  have hnorm_all : ∀ i : Fin k, normSqZ (st.B i) ≤ (2 : Int) ^ 506 := by
    intro i
    by_cases him : i.val = m
    · have : i = ⟨m, hmk⟩ := Fin.ext him; rw [this]; exact hnorm_m
    · exact hnorm_ne i him
  refine
    { hm_pos := by omega
      hm_le := by omega
      exists_gs := ⟨bstar, mu, gs, ?_, ?_, fun i _ => hnorm_all i, ?_⟩ }
  · intro i hi j hj
    by_cases him : i.val < m
    · exact hred_lt i him j hj
    · have hi_eq : i = ⟨m, hmk⟩ := Fin.ext (by change i.val = m; omega)
      rw [hi_eq] at hj ⊢; exact hred_m j hj
  · intro i hi
    by_cases hil : i.val + 1 < m
    · exact hlov_lt i hil
    · have him : i.val = m - 1 := by omega
      have h1 : i.val + 1 = m := by omega
      have h2 : i.val + 2 = m + 1 := by omega
      have hlam_eq : st.lam ⟨i.val + 1, by omega⟩ i = st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩ := by
        congr 1
        · exact Fin.ext h1
        · exact Fin.ext him
      rw [hlam_eq, h2, h1, him]
      exact hlov_m
  · intro hm1_lt j _
    exact (gs.mu_bound_of_normSq hk12 ⟨m + 1, hm1_lt⟩ j (hnorm_all _)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

end HermiteSVP.LLL12
