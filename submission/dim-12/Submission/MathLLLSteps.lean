import Submission.MathLLL

namespace HermiteSVP.LLL12

open Matrix

-- ============================================================================
-- Helper arithmetic bounds
-- ============================================================================

theorem finset_prod_le_prod_int {α : Type*} {s : Finset α} {f g : α → Int}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

theorem finset_prod_le_prod_rat {α : Type*} {s : Finset α} {f g : α → ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

theorem two_mul_pow_le_pow {a c : Nat} (h : a + 1 ≤ c) :
    (2 : Int) * (2 : Int) ^ a ≤ (2 : Int) ^ c := by
  rw [← pow_succ']; exact pow_le_pow_right₀ (by decide) h

theorem two_pow_add_le_pow {a b c : Nat} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (2 : Int) ^ a + (2 : Int) ^ b ≤ (2 : Int) ^ c := by
  have h1 : (2 : Int) ^ a ≤ (2 : Int) ^ (c - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h2 : (2 : Int) ^ b ≤ (2 : Int) ^ (c - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h3 : (2 : Int) ^ (c - 1) + (2 : Int) ^ (c - 1) = (2 : Int) ^ c := by
    rw [show (2 : Int) ^ (c - 1) + (2 : Int) ^ (c - 1) = 2 * (2 : Int) ^ (c - 1) by ring,
        ← pow_succ', show c - 1 + 1 = c by omega]
  linarith

theorem M0_pos : (0 : Int) < M0_INT := by unfold M0_INT; positivity

theorem M0_pow_le {j : Nat} (hj : j ≤ 12) : M0_INT ^ j ≤ (2 : Int) ^ (42 * j) := by
  unfold M0_INT; rw [← pow_mul]

theorem M0_pow_le_504 {j : Nat} (hj : j ≤ 12) : M0_INT ^ j ≤ (2 : Int) ^ 504 := by
  calc M0_INT ^ j ≤ (2 : Int) ^ (42 * j) := M0_pow_le hj
    _ ≤ (2 : Int) ^ 504 := pow_le_pow_right₀ (by decide) (by omega)

theorem GSWitness.bstar_norm_le_504 {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (hk : k ≤ 12) (j : Fin k) :
    normSqQ (bstar j) ≤ (2 : ℚ) ^ 504 := by
  have hd1 : 1 ≤ st.d j.val := gs.d_pos j.val (by omega)
  have hd2 : st.d (j.val + 1) ≤ (2 : Int) ^ 504 :=
    (gs.d_bound (j.val + 1) (by omega)).trans (M0_pow_le_504 (by omega))
  have hd1Q : (1 : ℚ) ≤ (st.d j.val : ℚ) := by exact_mod_cast hd1
  have hd2Q : (st.d (j.val + 1) : ℚ) ≤ (2 : ℚ) ^ 504 := by exact_mod_cast hd2
  have heq := gs.d_eq j
  have hnn := normSqQ_nonneg (bstar j)
  nlinarith

theorem GSWitness.sizeReduced_norm_bound {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (hk : k ≤ 12) (i : Fin k)
    (hred : ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1)) :
    normSqZ (st.B i) ≤ (2 : Int) ^ 506 := by
  have hQ : (normSqZ (st.B i) : ℚ) ≤ (2 : ℚ) ^ 506 := by
    rw [gs.normSq_eq i]
    have hterm : ∀ r : Fin k, (mu i r) ^ 2 * normSqQ (bstar r) ≤
        (if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) * (2 : ℚ) ^ 504 := by
      intro r
      have hbr := gs.bstar_norm_le_504 hk r
      have hbr_nn := normSqQ_nonneg (bstar r)
      by_cases heq : r = i
      · subst heq; rw [if_pos rfl, gs.diag_one, one_pow, one_mul, one_mul]; exact hbr
      · rw [if_neg heq]
        by_cases hlt : r < i
        · rw [if_pos hlt]
          have hlr := hred r hlt
          have hdpos : (0 : ℚ) < (st.d (r.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (r.val + 1) (by omega)
          have hlamQ : (st.lam i r : ℚ) = (st.d (r.val + 1) : ℚ) * mu i r := gs.lam_eq i r hlt
          have hlrQ : 2 * |(st.lam i r : ℚ)| ≤ (st.d (r.val + 1) : ℚ) := by exact_mod_cast hlr
          rw [hlamQ, abs_mul, abs_of_pos hdpos] at hlrQ
          have hmu_half : |mu i r| ≤ 1 / 2 := by nlinarith
          have hmu_sq : (mu i r) ^ 2 ≤ 1 / 4 := by
            have hsq := sq_le_sq' (by linarith [abs_le.mp hmu_half]) (abs_le.mp hmu_half).2
            have h14 : (1 / 2 : ℚ) ^ 2 = 1 / 4 := by norm_num
            rw [h14] at hsq; exact hsq
          exact mul_le_mul hmu_sq hbr hbr_nn (by norm_num)
        · rw [if_neg hlt]
          have hgt : i < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [gs.upper_zero i r hgt]; simp
    have hsum_le : (∑ r : Fin k, (mu i r) ^ 2 * normSqQ (bstar r)) ≤
        (∑ r : Fin k, if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) * (2 : ℚ) ^ 504 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun r _ => hterm r)
    have hcoeff_le : (∑ r : Fin k, if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) ≤ 4 := by
      have h1 : ∀ r : Fin k, (if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) ≤
          if r = i then 1 else 1 / 4 := by
        intro r; split_ifs <;> norm_num
      have h2 := Finset.sum_le_sum (s := Finset.univ) (fun r _ => h1 r)
      have h3 : (∑ r : Fin k, if r = i then (1 : ℚ) else 1 / 4) =
          1 + ((k - 1 : Nat) : ℚ) * (1 / 4) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
        congr 1
        have hcongr : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℚ) else 1 / 4) =
            ∑ _r ∈ Finset.univ.erase i, (1 / 4 : ℚ) := by
          apply Finset.sum_congr rfl; intro r hr
          rw [if_neg (Finset.mem_erase.mp hr).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk1 : ((k - 1 : Nat) : ℚ) ≤ 11 := by exact_mod_cast (show k - 1 ≤ 11 by omega)
      linarith
    have hpow : (4 : ℚ) * (2 : ℚ) ^ 504 = (2 : ℚ) ^ 506 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq hpow)
  exact_mod_cast hQ

theorem GSWitness.sizeReduced_norm_bound_44 {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (hk : k ≤ 12) (i : Fin k)
    (hred : ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1)) :
    normSqZ (st.B i) ≤ (2 : Int) ^ 44 := by
  have hQ : (normSqZ (st.B i) : ℚ) ≤ (2 : ℚ) ^ 44 := by
    rw [gs.normSq_eq i]
    have hterm : ∀ r : Fin k, (mu i r) ^ 2 * normSqQ (bstar r) ≤
        (if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) * (2 : ℚ) ^ 42 := by
      intro r
      have hbr : normSqQ (bstar r) ≤ (2 : ℚ) ^ 42 := by
        have h1 := gs.bstar_bound r
        unfold M0_INT at h1
        push_cast at h1
        exact h1
      have hbr_nn := normSqQ_nonneg (bstar r)
      by_cases heq : r = i
      · subst heq; rw [if_pos rfl, gs.diag_one, one_pow, one_mul, one_mul]; exact hbr
      · rw [if_neg heq]
        by_cases hlt : r < i
        · rw [if_pos hlt]
          have hlr := hred r hlt
          have hdpos : (0 : ℚ) < (st.d (r.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (r.val + 1) (by omega)
          have hlamQ : (st.lam i r : ℚ) = (st.d (r.val + 1) : ℚ) * mu i r := gs.lam_eq i r hlt
          have hlrQ : 2 * |(st.lam i r : ℚ)| ≤ (st.d (r.val + 1) : ℚ) := by exact_mod_cast hlr
          rw [hlamQ, abs_mul, abs_of_pos hdpos] at hlrQ
          have hmu_half : |mu i r| ≤ 1 / 2 := by nlinarith
          have hmu_sq : (mu i r) ^ 2 ≤ 1 / 4 := by
            have hsq := sq_le_sq' (by linarith [abs_le.mp hmu_half]) (abs_le.mp hmu_half).2
            have h14 : (1 / 2 : ℚ) ^ 2 = 1 / 4 := by norm_num
            rw [h14] at hsq; exact hsq
          exact mul_le_mul hmu_sq hbr hbr_nn (by norm_num)
        · rw [if_neg hlt]
          have hgt : i < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [gs.upper_zero i r hgt]; simp
    have hsum_le : (∑ r : Fin k, (mu i r) ^ 2 * normSqQ (bstar r)) ≤
        (∑ r : Fin k, if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) * (2 : ℚ) ^ 42 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun r _ => hterm r)
    have hcoeff_le : (∑ r : Fin k, if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) ≤ 4 := by
      have h1 : ∀ r : Fin k, (if r = i then (1 : ℚ) else if r < i then (1 / 4 : ℚ) else 0) ≤
          if r = i then 1 else 1 / 4 := by
        intro r; split_ifs <;> norm_num
      have h2 := Finset.sum_le_sum (s := Finset.univ) (fun r _ => h1 r)
      have h3 : (∑ r : Fin k, if r = i then (1 : ℚ) else 1 / 4) =
          1 + ((k - 1 : Nat) : ℚ) * (1 / 4) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
        congr 1
        have hcongr : ∑ r ∈ Finset.univ.erase i, (if r = i then (1 : ℚ) else 1 / 4) =
            ∑ _r ∈ Finset.univ.erase i, (1 / 4 : ℚ) := by
          apply Finset.sum_congr rfl; intro r hr
          rw [if_neg (Finset.mem_erase.mp hr).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk1 : ((k - 1 : Nat) : ℚ) ≤ 11 := by exact_mod_cast (show k - 1 ≤ 11 by omega)
      linarith
    have hpow : (4 : ℚ) * (2 : ℚ) ^ 42 = (2 : ℚ) ^ 44 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq hpow)
  exact_mod_cast hQ

/-- From `normSqZ (st.B i) ≤ 2 ^ 506`, deduce `|mu i j| ≤ 2 ^ 505` and `|lam i j| ≤ 2 ^ 757`. -/
theorem GSWitness.mu_bound_of_normSq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (hk : k ≤ 12) (i j : Fin k)
    (hnorm : normSqZ (st.B i) ≤ (2 : Int) ^ 506) :
    |mu i j| ≤ (2 : ℚ) ^ 505 := by
  have hsq : (mu i j) ^ 2 * normSqQ (bstar j) ≤ (normSqZ (st.B i) : ℚ) := by
    rw [gs.normSq_eq i]
    exact Finset.single_le_sum (fun r _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ j)
  have hd_lo : (1 : ℚ) ≤ (st.d (j.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (j.val + 1) (by omega)
  have hd_hi : (st.d j.val : ℚ) ≤ (2 : ℚ) ^ 504 := by
    exact_mod_cast (gs.d_bound j.val (by omega)).trans (M0_pow_le_504 (by omega))
  have hd_pos : (0 : ℚ) < (st.d j.val : ℚ) := by exact_mod_cast gs.d_pos j.val (by omega)
  have hnormQ : (normSqZ (st.B i) : ℚ) ≤ (2 : ℚ) ^ 506 := by exact_mod_cast hnorm
  have hmul : (mu i j) ^ 2 ≤ (2 : ℚ) ^ 1010 := by
    have h1 : (mu i j) ^ 2 * (st.d (j.val + 1) : ℚ) ≤ (normSqZ (st.B i) : ℚ) * (st.d j.val : ℚ) := by
      rw [gs.d_eq j]; nlinarith
    have h2 : (mu i j) ^ 2 * 1 ≤ (mu i j) ^ 2 * (st.d (j.val + 1) : ℚ) :=
      mul_le_mul_of_nonneg_left hd_lo (sq_nonneg _)
    have h3 : (normSqZ (st.B i) : ℚ) * (st.d j.val : ℚ) ≤ (2 : ℚ) ^ 506 * (2 : ℚ) ^ 504 :=
      mul_le_mul hnormQ hd_hi (le_of_lt hd_pos) (by positivity)
    have hpow : (2 : ℚ) ^ 506 * (2 : ℚ) ^ 504 = (2 : ℚ) ^ 1010 := by rw [← pow_add]
    linarith
  have hpow2 : ((2 : ℚ) ^ 505) ^ 2 = (2 : ℚ) ^ 1010 := by rw [← pow_mul]
  rw [← hpow2] at hmul
  exact abs_le_of_sq_le_sq hmul (by positivity)

theorem GSWitness.lam_bound_of_normSq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (hk : k ≤ 12) (i j : Fin k) (hlt : j < i)
    (hnorm : normSqZ (st.B i) ≤ (2 : Int) ^ 506) :
    |st.lam i j| ≤ (2 : Int) ^ 757 := by
  have hsq : (mu i j) ^ 2 * normSqQ (bstar j) ≤ (normSqZ (st.B i) : ℚ) := by
    rw [gs.normSq_eq i]
    exact Finset.single_le_sum (fun r _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ j)
  have hd_j : (st.d j.val : ℚ) ≤ (2 : ℚ) ^ 462 := by
    exact_mod_cast (gs.d_bound j.val (by omega)).trans
      ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
  have hd_j1 : (st.d (j.val + 1) : ℚ) ≤ (2 : ℚ) ^ 504 := by
    exact_mod_cast (gs.d_bound (j.val + 1) (by omega)).trans (M0_pow_le_504 (by omega))
  have hd_j_pos : (0 : ℚ) < (st.d j.val : ℚ) := by exact_mod_cast gs.d_pos j.val (by omega)
  have hd_j1_pos : (0 : ℚ) < (st.d (j.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (j.val + 1) (by omega)
  have hnormQ : (normSqZ (st.B i) : ℚ) ≤ (2 : ℚ) ^ 506 := by exact_mod_cast hnorm
  have hlam_sq : ((st.lam i j : ℚ)) ^ 2 ≤ (2 : ℚ) ^ 1472 := by
    have h1 : (st.lam i j : ℚ) ^ 2 = (st.d (j.val + 1) : ℚ) * (st.d j.val : ℚ) * ((mu i j) ^ 2 * normSqQ (bstar j)) := by
      rw [gs.lam_eq i j hlt, gs.d_eq j]; ring
    rw [h1]
    have h2 : (st.d (j.val + 1) : ℚ) * (st.d j.val : ℚ) ≤ (2 : ℚ) ^ 504 * (2 : ℚ) ^ 462 :=
      mul_le_mul hd_j1 hd_j (le_of_lt hd_j_pos) (by positivity)
    have h3 : (st.d (j.val + 1) : ℚ) * (st.d j.val : ℚ) * ((mu i j) ^ 2 * normSqQ (bstar j)) ≤
        ((2 : ℚ) ^ 504 * (2 : ℚ) ^ 462) * (2 : ℚ) ^ 506 :=
      mul_le_mul h2 (hsq.trans hnormQ) (mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (by positivity)
    have hpow : ((2 : ℚ) ^ 504 * (2 : ℚ) ^ 462) * (2 : ℚ) ^ 506 = (2 : ℚ) ^ 1472 := by
      rw [← pow_add, ← pow_add]
    exact h3.trans_eq hpow
  have hpow2 : ((2 : ℚ) ^ 757) ^ 2 = (2 : ℚ) ^ 1514 := by rw [← pow_mul]
  have hle : (2 : ℚ) ^ 1472 ≤ (2 : ℚ) ^ 1514 := pow_le_pow_right₀ (by norm_num) (by omega)
  have habsQ : |(st.lam i j : ℚ)| ≤ (2 : ℚ) ^ 757 :=
    abs_le_of_sq_le_sq (hlam_sq.trans (hle.trans_eq hpow2.symm)) (by positivity)
  exact_mod_cast habsQ

-- ============================================================================
-- Main LLL Loop Invariant (`LLLInv`)
-- ============================================================================

/-- Main invariant maintained at the entry of `lll_loop` with index `m ∈ [1, k]`. -/
structure LLLInv {k : Nat} (basis0 : Basis k) (m : Nat) (st : LLLState k) : Prop where
  hm_pos : 1 ≤ m
  hm_le : m ≤ k
  exists_gs : ∃ bstar mu, GSWitness basis0 st bstar mu ∧
    (∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1)) ∧
    (∀ i : Fin k, (hi : i.val + 1 < m) →
      DELTA_NUM * (st.d (i.val + 1)) ^ 2 ≤
        DELTA_DEN * (st.d i.val * st.d (i.val + 2) + (st.lam ⟨i.val + 1, by omega⟩ i) ^ 2)) ∧
    (∀ i : Fin k, i.val ≠ m → normSqZ (st.B i) ≤ (2 : Int) ^ 506) ∧
    (∀ (hm_lt : m < k) (j : Fin k), j.val < m → |mu ⟨m, hm_lt⟩ j| ≤ (2 : ℚ) ^ (505 + (k - 1 - m)))

-- ============================================================================
-- 1. Initial Gram-Schmidt Construction & `init` Recurrence
-- ============================================================================

private noncomputable def gsVecAux {k : Nat} (b0 : Fin k → Fin k → ℚ) : Nat → Fin k → ℚ
  | j =>
    if h : j < k then
      fun t => b0 ⟨j, h⟩ t -
        ∑ r : Fin j,
          (dotQ (b0 ⟨j, h⟩) (gsVecAux b0 r.val) / normSqQ (gsVecAux b0 r.val)) * gsVecAux b0 r.val t
    else 0
termination_by j => j
decreasing_by all_goals exact r.isLt

theorem init_gs_exists {k : Nat} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (basis0 : Basis k)
    (hdet : basis0.det ≠ 0) (hfit : EntriesFit 19 basis0) :
    ∃ (st0 : LLLState k) (bstar0 mu0 : Fin k → Fin k → ℚ),
      (∀ i t : Fin k, st0.B i t = basis0 t i) ∧
      GSWitness basis0 st0 bstar0 mu0 ∧
      (∀ i : Fin k, normSqZ (st0.B i) ≤ M0_INT) ∧
      LLLInv basis0 1 st0 ∧
      -- Exact Bareiss recurrence values `S i j l` matching `init_l`!
      ∃ S : Fin k → Fin k → Nat → Int,
        (∀ i j : Fin k, j ≤ i → S i j 0 = dotZ (st0.B i) (st0.B j)) ∧
        (∀ i j : Fin k, j ≤ i → ∀ l (hl : l < j.val),
          st0.d l ∣ (st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩) ∧
          S i j (l + 1) = (st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩) / st0.d l ∧
          |st0.d (l + 1) * S i j l| ≤ (2 : Int) ^ 1000 ∧
          |st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩| ≤ (2 : Int) ^ 1000 ∧
          |st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩| ≤ (2 : Int) ^ 1001) ∧
        (∀ i : Fin k, S i i i.val = st0.d (i.val + 1)) ∧
        (∀ i j : Fin k, j < i → S i j j.val = st0.lam i j) := by
  let B0 : Fin k → Fin k → Int := fun i t => basis0 t i
  let b0Q : Fin k → Fin k → ℚ := fun i t => (B0 i t : ℚ)
  let bstar0 : Fin k → Fin k → ℚ := fun j => gsVecAux b0Q j.val
  let mu0 : Fin k → Fin k → ℚ := fun i j =>
    if j < i then dotQ (b0Q i) (bstar0 j) / normSqQ (bstar0 j)
    else if j = i then 1 else 0
  have hmu0_diag : ∀ u : Fin k, mu0 u u = 1 := fun u => by
    dsimp only [mu0]; rw [if_neg (lt_irrefl u), if_pos rfl]
  have hmu0_zero : ∀ u v : Fin k, u < v → mu0 u v = 0 := fun u v huv => by
    dsimp only [mu0]; rw [if_neg (not_lt.mpr (le_of_lt huv)), if_neg (ne_of_gt huv)]
  -- Prove orthogonality and positivity of `bstar0` by strong induction on `n ≤ k`
  have hgs_ind : ∀ n, n ≤ k →
      (∀ i j : Fin k, i.val < n → j.val < n → i ≠ j → dotQ (bstar0 i) (bstar0 j) = 0) ∧
      (∀ i : Fin k, i.val < n → 0 < normSqQ (bstar0 i)) ∧
      (∀ i : Fin k, i.val < n → ∀ t : Fin k, b0Q i t = ∑ r : Fin k, mu0 i r * bstar0 r t) := by
    intro n
    induction n with
    | zero => intro _; refine ⟨fun i _ h => by omega, fun i h => by omega, fun i h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨horth_prev, hpos_prev, hdec_prev⟩ := ih (by omega)
      let mf : Fin k := ⟨m, by omega⟩
      have hm_unfold : ∀ t : Fin k, bstar0 mf t = b0Q mf t -
          ∑ r : Fin m, (dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩)) *
            bstar0 ⟨r.val, by omega⟩ t := by
        intro t; dsimp only [bstar0, mf]; rw [gsVecAux]; simp [show m < k by omega]
      have horth_m : ∀ j : Fin k, j.val < m → dotQ (bstar0 mf) (bstar0 j) = 0 := by
        intro j hj
        unfold dotQ
        simp_rw [hm_unfold, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun t (r : Fin m) =>
          dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩) *
            bstar0 ⟨r.val, by omega⟩ t * bstar0 j t)]
        have hinner : ∀ r : Fin m,
            (∑ t : Fin k, dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩) *
              bstar0 ⟨r.val, by omega⟩ t * bstar0 j t) =
            if r.val = j.val then dotQ (b0Q mf) (bstar0 j) else 0 := by
          intro r
          have hfac : (∑ t : Fin k, dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩) *
              bstar0 ⟨r.val, by omega⟩ t * bstar0 j t) =
              (dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩)) *
                dotQ (bstar0 ⟨r.val, by omega⟩) (bstar0 j) := by
            unfold dotQ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
          rw [hfac]
          by_cases hreq : r.val = j.val
          · rw [if_pos hreq]
            have hrf : (⟨r.val, by omega⟩ : Fin k) = j := Fin.ext hreq
            rw [hrf]
            have hnpos : normSqQ (bstar0 j) ≠ 0 := ne_of_gt (hpos_prev j hj)
            unfold normSqQ at hnpos ⊢
            exact div_mul_cancel₀ _ hnpos
          · rw [if_neg hreq]
            have hrne : (⟨r.val, by omega⟩ : Fin k) ≠ j := fun h => hreq (congrArg Fin.val h)
            rw [horth_prev _ j r.isLt hj hrne, mul_zero]
        simp_rw [hinner]
        have hsum_single : (∑ r : Fin m, if r.val = j.val then dotQ (b0Q mf) (bstar0 j) else 0) =
            dotQ (b0Q mf) (bstar0 j) := by
          rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp
          · intro r _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_single]; unfold dotQ; ring
      have hdec_m : ∀ t : Fin k, b0Q mf t = ∑ r : Fin k, mu0 mf r * bstar0 r t := by
        intro t
        have h1 := hm_unfold t
        have h2 : ∑ r : Fin k, mu0 mf r * bstar0 r t =
            bstar0 mf t + ∑ r : Fin m, (dotQ (b0Q mf) (bstar0 ⟨r.val, by omega⟩) / normSqQ (bstar0 ⟨r.val, by omega⟩)) *
              bstar0 ⟨r.val, by omega⟩ t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
          have hmf : mu0 mf mf * bstar0 mf t = bstar0 mf t := by simp [mu0]
          rw [hmf]; congr 1
          have hfilt : ∑ r ∈ Finset.univ.erase mf, mu0 mf r * bstar0 r t =
              ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), mu0 mf r * bstar0 r t := by
            rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun r : Fin k => r.val < m))
                (s₂ := Finset.univ.erase mf)]
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              simp [Fin.ext_iff, mf]; omega
            · intro r hr hnot
              have hne : r ≠ mf := (Finset.mem_erase.mp hr).1
              have hge : m ≤ r.val := by simp at hnot; exact hnot
              have hgt : mf < r := by
                change m < r.val
                have : r.val ≠ m := fun h => hne (Fin.ext h)
                omega
              have hnotlt : ¬(r < mf) := not_lt.mpr (le_of_lt hgt)
              simp [mu0, hnotlt, hne]
          rw [hfilt]
          refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r1 _ r2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro r _; exact ⟨⟨r.val, by omega⟩, by simp [r.isLt], Fin.ext rfl⟩
          · intro r hr
            have hlt : r < mf := (Finset.mem_filter.mp hr).2
            simp [mu0, hlt]
        linarith
      -- Prove `normSqQ (bstar0 mf) > 0` by showing `bstar0 mf ≠ 0` using `basis0.det ≠ 0`!
      have hpos_m : 0 < normSqQ (bstar0 mf) := by
        have hnn := normSqQ_nonneg (bstar0 mf)
        by_contra hle
        have hz : normSqQ (bstar0 mf) = 0 := le_antisymm (not_lt.mp hle) hnn
        have hall0 : ∀ t : Fin k, bstar0 mf t = 0 := by
          intro t
          have hle_t : bstar0 mf t * bstar0 mf t ≤ normSqQ (bstar0 mf) :=
            Finset.single_le_sum (fun s _ => mul_self_nonneg (bstar0 mf s)) (Finset.mem_univ t)
          have hsq0 : bstar0 mf t * bstar0 mf t = 0 := le_antisymm (hz ▸ hle_t) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp hsq0
        -- Build upper-triangular `Mmu` on `Fin k` with 1s on diagonal, `M_B = M_star_partial * Mmu`!
        let MB : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix basis0
        let Mmu : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun r i =>
          if i.val ≤ m then mu0 i r else if r = i then 1 else 0)
        let Ms : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun t r =>
          if r.val ≤ m then bstar0 r t else b0Q r t)
        have hMB_eq : MB = Ms * Mmu := by
          ext t i
          simp only [MB, Ms, Mmu, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
                     Matrix.of_apply, eq_intCast]
          change b0Q i t = _
          by_cases hi : i.val ≤ m
          · have hdec_i : b0Q i t = ∑ r : Fin k, mu0 i r * bstar0 r t := by
              by_cases hlt : i.val < m
              · exact hdec_prev i hlt t
              · have heq : i = mf := Fin.ext (by dsimp only [mf]; omega)
                rw [heq]; exact hdec_m t
            rw [hdec_i]
            apply Finset.sum_congr rfl; intro r _
            simp only [hi, ↓reduceIte]
            by_cases hr : r.val ≤ m
            · rw [if_pos hr]; ring
            · rw [if_neg hr]
              have hgt : i < r := by change i.val < r.val; omega
              rw [hmu0_zero i r hgt]; ring
          · simp only [hi, ↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp [hi]
            · intro r _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
        have hMs_col0 : ∀ t : Fin k, Ms t mf = 0 := by
          intro t; simp only [Ms, Matrix.of_apply, mf, le_refl, ↓reduceIte]; exact hall0 t
        have hMs_det0 : Ms.det = 0 := Matrix.det_eq_zero_of_column_eq_zero mf hMs_col0
        have hMB_det0 : MB.det = 0 := by rw [hMB_eq, Matrix.det_mul, hMs_det0, zero_mul]
        have hdetQ : (basis0.det : ℚ) = 0 := by
          have hmap := RingHom.map_det (Int.castRingHom ℚ) basis0
          exact hmap.trans hMB_det0
        exact hdet (by exact_mod_cast hdetQ)
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj hne
        by_cases hi' : i.val < m <;> by_cases hj' : j.val < m
        · exact horth_prev i j hi' hj' hne
        · have heq : j = mf := Fin.ext (by dsimp only [mf]; omega)
          rw [heq, dotQ_comm]; exact horth_m i hi'
        · have heq : i = mf := Fin.ext (by dsimp only [mf]; omega)
          rw [heq]; exact horth_m j hj'
        · exact absurd (Fin.ext (by omega) : i = j) hne
      · intro i hi
        by_cases hi' : i.val < m
        · exact hpos_prev i hi'
        · have heq : i = mf := Fin.ext (by dsimp only [mf]; omega)
          rw [heq]; exact hpos_m
      · intro i hi t
        by_cases hi' : i.val < m
        · exact hdec_prev i hi' t
        · have heq : i = mf := Fin.ext (by dsimp only [mf]; omega)
          rw [heq]; exact hdec_m t
  obtain ⟨horth0, hpos0, hdec0⟩ := hgs_ind k le_rfl
  -- Norm bound on initial columns `B0 i`
  have hnorm0 : ∀ i : Fin k, normSqZ (B0 i) ≤ M0_INT := by
    intro i
    unfold normSqZ dotZ M0_INT
    have hterm : ∀ t : Fin k, B0 i t * B0 i t ≤ (2 : Int) ^ 38 := by
      intro t
      have hf : (basis0 t i).natAbs < 2 ^ 19 := hfit t i
      have h1 : -(2 : Int) ^ 19 < basis0 t i ∧ basis0 t i < (2 : Int) ^ 19 := by omega
      have hsq : basis0 t i * basis0 t i ≤ ((2 : Int) ^ 19) * ((2 : Int) ^ 19) := by nlinarith
      have h38 : ((2 : Int) ^ 19) * ((2 : Int) ^ 19) = (2 : Int) ^ 38 := by norm_num
      change basis0 t i * basis0 t i ≤ (2 : Int) ^ 38
      omega
    calc ∑ t : Fin k, B0 i t * B0 i t
        ≤ ∑ _t : Fin k, (2 : Int) ^ 38 := Finset.sum_le_sum (fun t _ => hterm t)
      _ = (k : Int) * (2 : Int) ^ 38 := by simp
      _ ≤ 12 * (2 : Int) ^ 38 := by nlinarith
      _ ≤ (2 : Int) ^ 42 := by norm_num
  -- Define `d0` and `lam0` as exact Gram determinants!
  let d0_rat : Nat → ℚ := fun j => ∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < j), normSqQ (bstar0 r)
  have hd0_succ : ∀ j : Fin k, d0_rat (j.val + 1) = d0_rat j.val * normSqQ (bstar0 j) := by
    intro j; dsimp only [d0_rat]
    have hfilt : Finset.univ.filter (fun r : Fin k => r.val < j.val + 1) =
        insert j (Finset.univ.filter (fun r : Fin k => r.val < j.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp), mul_comm]
  -- Construct `S i j l` via Gram matrix determinant for `l ≤ j ≤ i`!
  let gramDet : Fin k → Fin k → Nat → Int := fun i j l =>
    (Matrix.of (fun a b : Fin (l + 1) =>
      dotZ (if h : a.val < l ∧ a.val < k then B0 ⟨a.val, h.2⟩ else B0 i)
           (if h : b.val < l ∧ b.val < k then B0 ⟨b.val, h.2⟩ else B0 j))).det
  -- Temporary `GSWitness` over `d0_int`, `lam0_int`? Better: prove directly that `gramDet i j l = d0_rat l * tail(i,j,l)`!
  -- Notice `d0_int 0 = 1`, `d0_int (j+1) = gramDet j j j`, `lam0_int i j = gramDet i j j`!
  let d0_int : Nat → Int := fun m =>
    if h : m = 0 then 1
    else if hm : m ≤ k then gramDet ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ (m - 1)
    else 1
  let lam0_int : Fin k → Fin k → Int := fun i j => gramDet i j j.val
  let st0 : LLLState k := ⟨B0, lam0_int, d0_int⟩
  -- Prove `gramDet i j l` equals `d0_rat l * ∑_{r ≥ l} mu0 i r * mu0 j r * ‖bstar0 r‖²`!
  have hgramDet_eq : ∀ (i j : Fin k) (l : Nat) (hl : l < k),
      (gramDet i j l : ℚ) =
        d0_rat l * ∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0 := by
    intro i j l hl
    -- Build a dummy `GSWitness`? No, we can prove this 10-line factorization directly using `PAᵀ * (Dl * PC)`!
    -- Wait: to avoid duplicating `gram_det_int`, just observe `gramDet` IS the exact same matrix `G`!
    -- Let's prove `b0_dot` first:
    have hb0_dot : ∀ u v : Fin k, (dotZ (B0 u) (B0 v) : ℚ) = ∑ r : Fin k, mu0 u r * mu0 v r * normSqQ (bstar0 r) := by
      intro u v
      rw [← dotQ_cast]
      unfold dotQ normSqQ
      have hdu : ∀ t, (B0 u t : ℚ) = ∑ r : Fin k, mu0 u r * bstar0 r t := fun t => hdec0 u u.isLt t
      have hdv : ∀ t, (B0 v t : ℚ) = ∑ s : Fin k, mu0 v s * bstar0 s t := fun t => hdec0 v v.isLt t
      simp_rw [hdu, hdv]
      calc ∑ t : Fin k, (∑ r : Fin k, mu0 u r * bstar0 r t) * (∑ s : Fin k, mu0 v s * bstar0 s t)
          = ∑ r : Fin k, ∑ s : Fin k, (mu0 u r * mu0 v s) * dotQ (bstar0 r) (bstar0 s) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s _
            unfold dotQ; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _; ring
        _ = ∑ r : Fin k, mu0 u r * mu0 v r * dotQ (bstar0 r) (bstar0 r) := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_eq_single r]
            · intro s _ hne; rw [horth0 r s r.isLt s.isLt hne.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ r) h
    let G : Matrix (Fin (l + 1)) (Fin (l + 1)) Int := Matrix.of (fun a b : Fin (l + 1) =>
      dotZ (if h : a.val < l ∧ a.val < k then B0 ⟨a.val, h.2⟩ else B0 i)
           (if h : b.val < l ∧ b.val < k then B0 ⟨b.val, h.2⟩ else B0 j))
    let PA : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.of (fun s a =>
      if hs : s.val < l then
        if ha : a.val < l then mu0 ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩
        else mu0 i ⟨s.val, Nat.lt_trans hs hl⟩
      else if a.val < l then 0 else 1)
    let PC : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.of (fun s b =>
      if hs : s.val < l then
        if hb : b.val < l then mu0 ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩
        else mu0 j ⟨s.val, Nat.lt_trans hs hl⟩
      else if b.val < l then 0 else 1)
    let tailVal : ℚ := ∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0
    let diagVec : Fin (l + 1) → ℚ := fun s =>
      if hs : s.val < l then normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) else tailVal
    let Dl : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.diagonal diagVec
    have hPA_det : PA.det = 1 := by
      rw [Matrix.det_of_upperTriangular (by
        intro s a hsa; simp only [PA, Matrix.of_apply]
        have hlt : a.val < s.val := hsa
        have ha : a.val < l := by omega
        by_cases hs : s.val < l
        · simp only [hs, ha, ↓reduceDIte]
          exact hmu0_zero ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ hlt
        · simp [hs, ha])]
      apply Finset.prod_eq_one; intro s _
      simp only [PA, Matrix.of_apply]
      by_cases hs : s.val < l
      · simp only [hs, ↓reduceDIte]; exact hmu0_diag _
      · simp [hs]
    have hPC_det : PC.det = 1 := by
      rw [Matrix.det_of_upperTriangular (by
        intro s b hsb; simp only [PC, Matrix.of_apply]
        have hlt : b.val < s.val := hsb
        have hb : b.val < l := by omega
        by_cases hs : s.val < l
        · simp only [hs, hb, ↓reduceDIte]
          exact hmu0_zero ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ hlt
        · simp [hs, hb])]
      apply Finset.prod_eq_one; intro s _
      simp only [PC, Matrix.of_apply]
      by_cases hs : s.val < l
      · simp only [hs, ↓reduceDIte]; exact hmu0_diag _
      · simp [hs]
    have hG_eq : (Int.castRingHom ℚ).mapMatrix G = PAᵀ * (Dl * PC) := by
      ext a b
      rw [show (Dl * PC) = Matrix.of (fun s b => diagVec s * PC s b) by ext s b'; simp [Dl, Matrix.diagonal_mul]]
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
                 Matrix.transpose_apply, eq_intCast]
      have hsum_split : ∀ (f : Fin (l + 1) → ℚ),
          ∑ s : Fin (l + 1), f s = (∑ s : Fin (l + 1), if s.val < l then f s else 0) + f ⟨l, Nat.lt_succ_self l⟩ := by
        intro f; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨l, Nat.lt_succ_self l⟩)]; congr 1
        rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq, Fin.ext_iff]
        have hs := s.isLt; omega
      have hlt_sum : ∀ (u v : Fin k),
          (∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 v ⟨s.val, Nat.lt_trans hs hl⟩) else 0) =
          ∑ r : Fin k, if r.val < l then mu0 u r * mu0 v r * normSqQ (bstar0 r) else 0 := by
        intro u v
        have hL : (∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 v ⟨s.val, Nat.lt_trans hs hl⟩) else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin (l + 1) => s.val < l),
              if hs : s.val < l then
                mu0 u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 v ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
          by_cases hs : s.val < l <;> simp [hs]
        rw [hL, ← Finset.sum_filter]
        refine Finset.sum_bij (fun s hs => ⟨s.val, Nat.lt_trans (Finset.mem_filter.mp hs).2 hl⟩) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
        · intro s1 _ s2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro r hr; have hrlt := (Finset.mem_filter.mp hr).2
          exact ⟨⟨r.val, Nat.lt_succ_of_lt hrlt⟩, by simp [hrlt], Fin.ext rfl⟩
        · intro s hs; have hslt := (Finset.mem_filter.mp hs).2; simp only [hslt, ↓reduceDIte]; ring
      have hlt_eq_full : ∀ (u v : Fin k), u.val < l ∨ v.val < l →
          (∑ r : Fin k, if r.val < l then mu0 u r * mu0 v r * normSqQ (bstar0 r) else 0) =
          ∑ r : Fin k, mu0 u r * mu0 v r * normSqQ (bstar0 r) := by
        intro u v huv; apply Finset.sum_congr rfl; intro r _
        by_cases hr : r.val < l
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          rcases huv with hu | hv
          · rw [hmu0_zero u r (by change u.val < r.val; omega), zero_mul, zero_mul]
          · rw [hmu0_zero v r (by change v.val < r.val; omega), mul_zero, zero_mul]
      rw [hsum_split]
      by_cases ha : a.val < l <;> by_cases hb : b.val < l
      · have ha' : a.val < l ∧ a.val < k := ⟨ha, Nat.lt_trans ha hl⟩
        have hb' : b.val < l ∧ b.val < k := ⟨hb, Nat.lt_trans hb hl⟩
        rw [dif_pos ha', dif_pos hb', hb0_dot]
        rw [show PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 by simp [PA, ha], add_zero]
        have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
            ∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ *
                (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
          apply Finset.sum_congr rfl; intro s _; by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
        rw [h1, hlt_sum, hlt_eq_full ⟨a.val, Nat.lt_trans ha hl⟩ ⟨b.val, Nat.lt_trans hb hl⟩ (Or.inl ha)]
      · have ha' : a.val < l ∧ a.val < k := ⟨ha, Nat.lt_trans ha hl⟩
        have hb' : ¬(b.val < l ∧ b.val < k) := fun h => hb h.1
        rw [dif_pos ha', dif_neg hb', hb0_dot]
        rw [show PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 by simp [PA, ha], add_zero]
        have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
            ∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ *
                (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 j ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
          apply Finset.sum_congr rfl; intro s _; by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
        rw [h1, hlt_sum, hlt_eq_full ⟨a.val, Nat.lt_trans ha hl⟩ j (Or.inl ha)]
      · have ha' : ¬(a.val < l ∧ a.val < k) := fun h => ha h.1
        have hb' : b.val < l ∧ b.val < k := ⟨hb, Nat.lt_trans hb hl⟩
        rw [dif_neg ha', dif_pos hb', hb0_dot]
        rw [show PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 by simp [PC, hb], add_zero]
        have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
            ∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 i ⟨s.val, Nat.lt_trans hs hl⟩ *
                (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
          apply Finset.sum_congr rfl; intro s _; by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
        rw [h1, hlt_sum, hlt_eq_full i ⟨b.val, Nat.lt_trans hb hl⟩ (Or.inr hb)]
      · have ha' : ¬(a.val < l ∧ a.val < k) := fun h => ha h.1
        have hb' : ¬(b.val < l ∧ b.val < k) := fun h => hb h.1
        simp only [ha', hb', ↓reduceDIte, hb0_dot]
        rw [show PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = tailVal by simp [PA, PC, diagVec, ha, hb]]
        have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
            ∑ s : Fin (l + 1), if hs : s.val < l then
              mu0 i ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar0 ⟨s.val, Nat.lt_trans hs hl⟩) * mu0 j ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
          apply Finset.sum_congr rfl; intro s _; by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
        rw [h1, hlt_sum]; dsimp only [tailVal]; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        by_cases hr : r.val < l
        · simp [hr, show ¬(l ≤ r.val) by omega]
        · simp [hr, show l ≤ r.val by omega]
    have hdetG : (gramDet i j l : ℚ) = Dl.det := by
      have hmap := congrArg Matrix.det hG_eq
      rw [← RingHom.map_det (Int.castRingHom ℚ) G] at hmap
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPA_det, hPC_det, one_mul, mul_one] at hmap
      exact hmap
    rw [hdetG, Matrix.det_diagonal, ← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨l, Nat.lt_succ_self l⟩)]
    rw [show diagVec ⟨l, Nat.lt_succ_self l⟩ = tailVal by simp [diagVec]]
    dsimp only [d0_rat, tailVal]; congr 1
    refine Finset.prod_bij (fun s hs => ⟨s.val, by
        have hne := (Finset.mem_erase.mp hs).1; have : s.val ≠ l := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
    · intro s hs; have hne := (Finset.mem_erase.mp hs).1; have : s.val ≠ l := fun h => hne (Fin.ext h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro s1 _ s2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro r hr; have hrlt := (Finset.mem_filter.mp hr).2
      exact ⟨⟨r.val, by omega⟩, by simp [Fin.ext_iff]; omega, Fin.ext rfl⟩
    · intro s hs; have hne := (Finset.mem_erase.mp hs).1; have : s.val ≠ l := fun h => hne (Fin.ext h)
      simp [diagVec, show s.val < l by omega]
  -- Deduce `d0_int m = d0_rat m` and `lam0_int i j = d0_rat (j+1) * mu0 i j`
  have hd0_eq_rat : ∀ m ≤ k, (d0_int m : ℚ) = d0_rat m := by
    intro m hm
    cases m with
    | zero => simp [d0_int, d0_rat]
    | succ j =>
      simp only [d0_int, Nat.succ_ne_zero, ↓reduceDIte, hm, Nat.add_sub_cancel]
      rw [hgramDet_eq ⟨j, by omega⟩ ⟨j, by omega⟩ j (by omega), hd0_succ ⟨j, by omega⟩]
      congr 1
      rw [Finset.sum_eq_single ⟨j, by omega⟩]
      · simp [hmu0_diag]
      · intro r _ hne
        by_cases hr : j ≤ r.val
        · rw [if_pos hr]
          have hgt : (⟨j, by omega⟩ : Fin k) < r := by
            change j < r.val; have : r.val ≠ j := fun h => hne (Fin.ext h); omega
          rw [hmu0_zero ⟨j, by omega⟩ r hgt, zero_mul, zero_mul]
        · rw [if_neg hr]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hlam0_eq_rat : ∀ i j : Fin k, j < i → (lam0_int i j : ℚ) = (d0_int (j.val + 1) : ℚ) * mu0 i j := by
    intro i j hlt
    rw [hd0_eq_rat (j.val + 1) (by omega), hd0_succ j]
    dsimp only [lam0_int]
    rw [hgramDet_eq i j j.val j.isLt]
    have hsum : (∑ r : Fin k, if j.val ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0) =
        mu0 i j * normSqQ (bstar0 j) := by
      rw [Finset.sum_eq_single j]
      · simp [hmu0_diag]
      · intro r _ hne
        by_cases hr : j.val ≤ r.val
        · rw [if_pos hr]
          have hgt : j < r := by
            change j.val < r.val; have : r.val ≠ j.val := fun h => hne (Fin.ext h); omega
          rw [hmu0_zero j r hgt, mul_zero, zero_mul]
        · rw [if_neg hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; ring
  have hd0_pos : ∀ m ≤ k, 0 < d0_int m := by
    intro m hm
    have hQ : (0 : ℚ) < (d0_int m : ℚ) := by
      rw [hd0_eq_rat m hm]; exact Finset.prod_pos (fun r _ => hpos0 r r.isLt)
    exact_mod_cast hQ
  have hbstar0_le_M0 : ∀ r : Fin k, normSqQ (bstar0 r) ≤ (M0_INT : ℚ) := by
    intro r
    have h1 : (normSqZ (B0 r) : ℚ) = ∑ s : Fin k, (mu0 r s) ^ 2 * normSqQ (bstar0 s) := by
      rw [← normSqQ_cast]
      have hd : ∀ t, (B0 r t : ℚ) = ∑ s : Fin k, mu0 r s * bstar0 s t := fun t => hdec0 r r.isLt t
      calc normSqQ (fun t => (B0 r t : ℚ))
          = ∑ t : Fin k, (∑ s : Fin k, mu0 r s * bstar0 s t) * (∑ s' : Fin k, mu0 r s' * bstar0 s' t) := by
            unfold normSqQ dotQ; simp_rw [hd]
        _ = ∑ s : Fin k, ∑ s' : Fin k, (mu0 r s * mu0 r s') * dotQ (bstar0 s) (bstar0 s') := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s' _; unfold dotQ; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t _; ring
        _ = ∑ s : Fin k, (mu0 r s) ^ 2 * normSqQ (bstar0 s) := by
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_eq_single s]
            · unfold normSqQ; ring
            · intro s' _ hne; rw [horth0 s s' s.isLt s'.isLt hne.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ s) h
    have hle := Finset.single_le_sum (f := fun s : Fin k => (mu0 r s) ^ 2 * normSqQ (bstar0 s))
      (fun s _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ r)
    rw [hmu0_diag r, one_pow, one_mul, ← h1] at hle
    exact hle.trans (by exact_mod_cast hnorm0 r)
  have hd0_bound : ∀ m ≤ k, d0_int m ≤ M0_INT ^ m := by
    intro m hm
    have hQ : (d0_int m : ℚ) ≤ (M0_INT : ℚ) ^ m := by
      rw [hd0_eq_rat m hm]
      induction m with
      | zero => simp [d0_rat]
      | succ j ih =>
        rw [hd0_succ ⟨j, by omega⟩, pow_succ]
        exact mul_le_mul (ih (by omega)) (hbstar0_le_M0 _) (normSqQ_nonneg _)
          (by exact_mod_cast pow_nonneg (le_of_lt M0_pos) j)
    exact_mod_cast hQ
  have hgs0 : GSWitness basis0 st0 bstar0 mu0 :=
    { unimod := ⟨1, Or.inl Matrix.det_one, fun i t => by
        change basis0 t i = ∑ r : Fin k, basis0 t r * (1 : Matrix (Fin k) (Fin k) Int) r i
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply]
        · intro r _ hne; simp [Matrix.one_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
      orth := fun i j hne => horth0 i j i.isLt j.isLt hne
      norm_pos := fun i => hpos0 i i.isLt
      diag_one := hmu0_diag
      upper_zero := hmu0_zero
      decomp := fun i t => hdec0 i i.isLt t
      d_zero := by simp [st0, d0_int]
      d_pos := hd0_pos
      d_bound := hd0_bound
      bstar_bound := hbstar0_le_M0
      d_eq := fun j => by dsimp only [st0]; rw [hd0_eq_rat (j.val + 1) (by omega), hd0_eq_rat j.val (by omega), hd0_succ j]
      lam_eq := hlam0_eq_rat }
  have hnorm_506 : ∀ i : Fin k, normSqZ (st0.B i) ≤ (2 : Int) ^ 506 := fun i =>
    (hnorm0 i).trans (by unfold M0_INT; exact pow_le_pow_right₀ (by decide) (by decide))
  have hinv0 : LLLInv basis0 1 st0 :=
    { hm_pos := le_rfl
      hm_le := hk1
      exists_gs := ⟨bstar0, mu0, hgs0,
        fun i hi j hj => by omega,
        fun i hi => by omega,
        fun i _ => hnorm_506 i,
        fun hm_lt j _ => (hgs0.mu_bound_of_normSq hk12 ⟨1, hm_lt⟩ j (hnorm_506 _)).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))⟩ }
  refine ⟨st0, bstar0, mu0, fun _ _ => rfl, hgs0, hnorm0, hinv0, gramDet, ?_, ?_, ?_, ?_⟩
  · intro i j _
    have hQ : (gramDet i j 0 : ℚ) = (dotZ (st0.B i) (st0.B j) : ℚ) := by
      rw [hgramDet_eq i j 0 hk1, hgs0.dot_eq i j]
      simp [d0_rat]
    exact_mod_cast hQ
  · intro i j hji l hl
    have hnum_Q : ((st0.d (l + 1) * gramDet i j l - st0.lam i ⟨l, by omega⟩ * st0.lam j ⟨l, by omega⟩ : Int) : ℚ) =
        (st0.d l : ℚ) * (gramDet i j (l + 1) : ℚ) := by
      push_cast
      rw [hgramDet_eq i j l (by omega), hgramDet_eq i j (l + 1) (by omega),
          hgs0.lam_eq i ⟨l, by omega⟩ (by change l < i.val; omega),
          hgs0.lam_eq j ⟨l, by omega⟩ (by change l < j.val; omega)]
      dsimp only [st0]
      rw [hd0_eq_rat (l + 1) (by omega), hd0_eq_rat l (by omega), hd0_succ ⟨l, by omega⟩]
      have hsplit : (∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0) =
          mu0 i ⟨l, by omega⟩ * mu0 j ⟨l, by omega⟩ * normSqQ (bstar0 ⟨l, by omega⟩) +
          (∑ r : Fin k, if l + 1 ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨l, by omega⟩)]
        simp only [le_refl, ↓reduceIte]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨l, by omega⟩)]
        simp only [show ¬(l + 1 ≤ l) by omega, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro r hr
        have hne : r.val ≠ l := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases h1 : l ≤ r.val
        · simp [h1, show l + 1 ≤ r.val by omega]
        · simp [h1, show ¬(l + 1 ≤ r.val) by omega]
      rw [hsplit]; ring
    have hnum_Z : st0.d (l + 1) * gramDet i j l - st0.lam i ⟨l, by omega⟩ * st0.lam j ⟨l, by omega⟩ =
        st0.d l * gramDet i j (l + 1) := by exact_mod_cast hnum_Q
    have hdl_pos : 0 < st0.d l := hgs0.d_pos l (by omega)
    have hS_bound : |gramDet i j l| ≤ (2 : Int) ^ 462 := by
      have htriM : |∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0| ≤ (M0_INT : ℚ) := by
        have htri : |∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0| ≤
            ((normSqZ (B0 i) : ℚ) + (normSqZ (B0 j) : ℚ)) / 2 := by
          have h1 : ∀ r : Fin k, |(if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0)| ≤
              ((mu0 i r) ^ 2 * normSqQ (bstar0 r) + (mu0 j r) ^ 2 * normSqQ (bstar0 r)) / 2 := by
            intro r
            have hbr := normSqQ_nonneg (bstar0 r)
            by_cases hr : l ≤ r.val
            · rw [if_pos hr, abs_mul, abs_of_nonneg hbr]
              have h2ab : 2 * |mu0 i r * mu0 j r| ≤ (mu0 i r) ^ 2 + (mu0 j r) ^ 2 := by
                have hsq := sq_nonneg (|mu0 i r| - |mu0 j r|)
                rw [abs_mul]; nlinarith [sq_abs (mu0 i r), sq_abs (mu0 j r)]
              nlinarith
            · rw [if_neg hr, abs_zero]
              have := mul_nonneg (sq_nonneg (mu0 i r)) hbr
              have := mul_nonneg (sq_nonneg (mu0 j r)) hbr
              linarith
          calc |∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0|
              ≤ ∑ r : Fin k, |if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin k, ((mu0 i r) ^ 2 * normSqQ (bstar0 r) + (mu0 j r) ^ 2 * normSqQ (bstar0 r)) / 2 :=
                Finset.sum_le_sum (fun r _ => h1 r)
            _ = ((∑ r : Fin k, (mu0 i r) ^ 2 * normSqQ (bstar0 r)) + (∑ r : Fin k, (mu0 j r) ^ 2 * normSqQ (bstar0 r))) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]
            _ = ((normSqZ (B0 i) : ℚ) + (normSqZ (B0 j) : ℚ)) / 2 := by rw [← hgs0.normSq_eq i, ← hgs0.normSq_eq j]
        have hM0_i : (normSqZ (B0 i) : ℚ) ≤ (M0_INT : ℚ) := by exact_mod_cast hnorm0 i
        have hM0_j : (normSqZ (B0 j) : ℚ) ≤ (M0_INT : ℚ) := by exact_mod_cast hnorm0 j
        linarith
      have habsQ : |(gramDet i j l : ℚ)| ≤ (2 : ℚ) ^ 462 := by
        rw [hgramDet_eq i j l (by omega), abs_mul, ← hd0_eq_rat l (by omega),
            abs_of_pos (by exact_mod_cast hdl_pos : (0 : ℚ) < (st0.d l : ℚ))]
        have hd_le : (st0.d l : ℚ) ≤ (M0_INT : ℚ) ^ l := by exact_mod_cast hgs0.d_bound l (by omega)
        have h1 : (st0.d l : ℚ) * |∑ r : Fin k, if l ≤ r.val then mu0 i r * mu0 j r * normSqQ (bstar0 r) else 0| ≤
            (M0_INT : ℚ) ^ (l + 1) := by
          rw [pow_succ]; exact mul_le_mul hd_le htriM (abs_nonneg _) (by exact_mod_cast pow_nonneg (le_of_lt M0_pos) l)
        have h2 : (M0_INT : ℚ) ^ (l + 1) ≤ (2 : ℚ) ^ 462 := by
          exact_mod_cast (M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega))
        exact h1.trans h2
      exact_mod_cast habsQ
    have hdl1_le : |st0.d (l + 1)| ≤ (2 : Int) ^ 462 := by
      rw [abs_of_pos (hgs0.d_pos (l + 1) (by omega))]
      exact (hgs0.d_bound (l + 1) (by omega)).trans
        ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
    have hprod1 : |st0.d (l + 1) * gramDet i j l| ≤ (2 : Int) ^ 1000 := by
      rw [abs_mul]
      calc |st0.d (l + 1)| * |gramDet i j l|
          ≤ (2 : Int) ^ 462 * (2 : Int) ^ 462 := mul_le_mul hdl1_le hS_bound (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 924 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1000 := pow_le_pow_right₀ (by decide) (by decide)
    have hlam_bound : ∀ u : Fin k, l < u.val → |st0.lam u ⟨l, by omega⟩| ≤ (2 : Int) ^ 462 := by
      intro u hu
      have hsq : (mu0 u ⟨l, by omega⟩) ^ 2 * normSqQ (bstar0 ⟨l, by omega⟩) ≤ (M0_INT : ℚ) := by
        have := Finset.single_le_sum (f := fun r : Fin k => (mu0 u r) ^ 2 * normSqQ (bstar0 r))
          (fun r _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ ⟨l, by omega⟩)
        rw [← hgs0.normSq_eq u] at this
        exact this.trans (by exact_mod_cast hnorm0 u)
      have hlsq : (st0.lam u ⟨l, by omega⟩ : ℚ) ^ 2 =
          (st0.d (l + 1) : ℚ) * (st0.d l : ℚ) * ((mu0 u ⟨l, by omega⟩) ^ 2 * normSqQ (bstar0 ⟨l, by omega⟩)) := by
        rw [hgs0.lam_eq u ⟨l, by omega⟩ (by change l < u.val; omega), hgs0.d_eq ⟨l, by omega⟩]; ring
      have hd1 : (st0.d (l + 1) : ℚ) ≤ (2 : ℚ) ^ 462 := by
        exact_mod_cast (abs_of_pos (hgs0.d_pos (l + 1) (by omega)) ▸ hdl1_le)
      have hd0 : (st0.d l : ℚ) ≤ (2 : ℚ) ^ 420 := by
        exact_mod_cast (hgs0.d_bound l (by omega)).trans
          ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
      have hM : (M0_INT : ℚ) = (2 : ℚ) ^ 42 := by unfold M0_INT; push_cast; rfl
      have hlsq_le : (st0.lam u ⟨l, by omega⟩ : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 462) ^ 2 := by
        rw [hlsq]
        have h1' : (st0.d (l + 1) : ℚ) * (st0.d l : ℚ) ≤ (2 : ℚ) ^ 462 * (2 : ℚ) ^ 420 :=
          mul_le_mul hd1 hd0 (by exact_mod_cast le_of_lt hdl_pos) (by positivity)
        have h2' : (st0.d (l + 1) : ℚ) * (st0.d l : ℚ) *
            ((mu0 u ⟨l, by omega⟩) ^ 2 * normSqQ (bstar0 ⟨l, by omega⟩)) ≤
            ((2 : ℚ) ^ 462 * (2 : ℚ) ^ 420) * (2 : ℚ) ^ 42 :=
          mul_le_mul h1' (hM ▸ hsq) (mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (by positivity)
        have hpow : ((2 : ℚ) ^ 462 * (2 : ℚ) ^ 420) * (2 : ℚ) ^ 42 = ((2 : ℚ) ^ 462) ^ 2 := by
          rw [← pow_add, ← pow_add, ← pow_mul]
        exact h2'.trans_eq hpow
      exact_mod_cast abs_le_of_sq_le_sq hlsq_le (by positivity)
    have hprod2 : |st0.lam i ⟨l, by omega⟩ * st0.lam j ⟨l, by omega⟩| ≤ (2 : Int) ^ 1000 := by
      rw [abs_mul]
      calc |st0.lam i ⟨l, by omega⟩| * |st0.lam j ⟨l, by omega⟩|
          ≤ (2 : Int) ^ 462 * (2 : Int) ^ 462 :=
            mul_le_mul (hlam_bound i (by omega)) (hlam_bound j hl) (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 924 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1000 := pow_le_pow_right₀ (by decide) (by decide)
    have hdiff_le : |st0.d (l + 1) * gramDet i j l - st0.lam i ⟨l, by omega⟩ * st0.lam j ⟨l, by omega⟩| ≤ (2 : Int) ^ 1001 := by
      have htri := abs_sub (st0.d (l + 1) * gramDet i j l) (st0.lam i ⟨l, by omega⟩ * st0.lam j ⟨l, by omega⟩)
      have h2 := two_pow_add_le_pow (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide)
      exact htri.trans ((add_le_add hprod1 hprod2).trans h2)
    exact ⟨⟨gramDet i j (l + 1), hnum_Z⟩,
      by rw [hnum_Z, Int.mul_ediv_cancel_left _ (by omega)],
      hprod1, hprod2, hdiff_le⟩
  · intro i
    have hi : i.val + 1 ≤ k := i.isLt
    simp [st0, d0_int, hi]
  · intro i j _
    rfl

-- ============================================================================
-- 2. Size-Reduction Step (`sizeReduce_step`)
-- ============================================================================

/-- Exact integer rounding property of `q = (2 * a + b) / (2 * b)` for `b > 0`. -/
theorem rdiv_rem_bound {a b : Int} (hb : 0 < b) :
    let q := (2 * a + b) / (2 * b)
    2 * |a - q * b| ≤ b := by
  dsimp only
  have hdm := Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  have hlo := Int.emod_nonneg (2 * a + b) (show 2 * b ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos (2 * a + b) (show 0 < 2 * b by omega)
  set q := (2 * a + b) / (2 * b)
  set r := (2 * a + b) % (2 * b)
  have h2a : 2 * (a - q * b) = r - b := by linarith
  rw [show 2 * |a - q * b| = |2 * (a - q * b)| by rw [abs_mul]; norm_num, h2a, abs_le]
  omega

/-- Elementary upper-triangular column operation matrix `E_{j,m}(c) = I + c * e_{j,m}` (`j < m`) has determinant 1. -/
theorem elemColOp_det {k : Nat} (j m : Fin k) (hjm : j < m) (c : Int) :
    (Matrix.of (fun r s : Fin k => (if r = s then (1 : Int) else 0) + if r = j ∧ s = m then c else 0)).det = 1 := by
  let E : Matrix (Fin k) (Fin k) Int :=
    Matrix.of (fun r s => (if r = s then (1 : Int) else 0) + if r = j ∧ s = m then c else 0)
  have htri : E.BlockTriangular id := by
    intro r s hrs
    simp only [E, Matrix.of_apply]
    have hne : r ≠ s := ne_of_gt hrs
    have hnot : ¬(r = j ∧ s = m) := by
      intro ⟨hr, hs⟩; subst hr; subst hs; exact not_lt.mpr (le_of_lt hjm) hrs
    simp [hne, hnot]
  change E.det = 1
  rw [Matrix.det_of_upperTriangular htri]
  apply Finset.prod_eq_one; intro r _
  simp only [E, Matrix.of_apply, ↓reduceIte]
  have hnot : ¬(r = j ∧ r = m) := by intro ⟨h1, h2⟩; subst h1; exact ne_of_lt hjm h2
  simp [hnot]

/-- Single `size_reduce(m, j)` transition with full bit-width safety bounds (`|x| < HALF20`). -/
theorem sizeReduce_step {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu)
    (m j : Fin k) (hjm : j < m)
    (hredJ : ∀ r : Fin k, r < j → 2 * |st.lam j r| ≤ st.d (r.val + 1))
    (hnormJ : normSqZ (st.B j) ≤ (2 : Int) ^ 506)
    (Bexp : Nat) (hBexp : Bexp ≤ 516)
    (hmuM : ∀ r : Fin k, r < m → |mu m r| ≤ (2 : ℚ) ^ Bexp) :
    let q : Int := (2 * st.lam m j + st.d (j.val + 1)) / (2 * st.d (j.val + 1))
    let st' : LLLState k :=
      { B := fun i t => if i = m then st.B m t - q * st.B j t else st.B i t
        lam := fun i r =>
          if i = m ∧ r = j then st.lam m j - q * st.d (j.val + 1)
          else if i = m ∧ r < j then st.lam m r - q * st.lam j r
          else st.lam i r
        d := st.d }
    let mu' : Fin k → Fin k → ℚ := fun i r =>
      if i = m ∧ r = j then mu m j - (q : ℚ)
      else if i = m ∧ r < j then mu m r - (q : ℚ) * mu j r
      else mu i r
    -- Bit-width safety for EVERY intermediate operation in `size_reduce`!
    (0 < st.d (j.val + 1) ∧
     |2 * st.lam m j| ≤ (2 : Int) ^ 985 ∧
     |2 * st.lam m j + st.d (j.val + 1)| ≤ (2 : Int) ^ 986 ∧
     2 * st.d (j.val + 1) ≤ (2 : Int) ^ 505 ∧
     |q| ≤ (2 : Int) ^ (Bexp + 1) ∧
     (∀ t : Fin k, |q * st.B j t| ≤ (2 : Int) ^ 775 ∧ |st.B m t - q * st.B j t| ≤ (2 : Int) ^ 1050) ∧
     |q * st.d (j.val + 1)| ≤ (2 : Int) ^ 985 ∧
     |st.lam m j - q * st.d (j.val + 1)| ≤ (2 : Int) ^ 504 ∧
     (∀ r : Fin k, r < j → |q * st.lam j r| ≤ (2 : Int) ^ 1025 ∧ |st.lam m r - q * st.lam j r| ≤ (2 : Int) ^ 1026)) ∧
    -- Mathematical postconditions
    GSWitness basis0 st' bstar mu' ∧
    2 * |st'.lam m j| ≤ st'.d (j.val + 1) ∧
    (∀ r : Fin k, r < m → |mu' m r| ≤ (2 : ℚ) ^ (Bexp + 1)) := by
  dsimp only
  set q : Int := (2 * st.lam m j + st.d (j.val + 1)) / (2 * st.d (j.val + 1))
  set st' : LLLState k :=
    { B := fun i t => if i = m then st.B m t - q * st.B j t else st.B i t
      lam := fun i r =>
        if i = m ∧ r = j then st.lam m j - q * st.d (j.val + 1)
        else if i = m ∧ r < j then st.lam m r - q * st.lam j r
        else st.lam i r
      d := st.d }
  set mu' : Fin k → Fin k → ℚ := fun i r =>
    if i = m ∧ r = j then mu m j - (q : ℚ)
    else if i = m ∧ r < j then mu m r - (q : ℚ) * mu j r
    else mu i r
  have hdj1_pos : 0 < st.d (j.val + 1) := gs.d_pos (j.val + 1) (by omega)
  have hdj1_le : st.d (j.val + 1) ≤ (2 : Int) ^ 462 :=
    (gs.d_bound (j.val + 1) (by omega)).trans
      ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
  have h2dj1 : 2 * st.d (j.val + 1) ≤ (2 : Int) ^ 505 :=
    (mul_le_mul_of_nonneg_left hdj1_le (by decide)).trans (two_mul_pow_le_pow (a := 462) (c := 505) (by decide))
  have hmu_mj : |mu m j| ≤ (2 : ℚ) ^ Bexp := hmuM j hjm
  have hlam_mj_le : |st.lam m j| ≤ (2 : Int) ^ 978 := by
    have hQ : |(st.lam m j : ℚ)| ≤ (2 : ℚ) ^ 978 := by
      rw [gs.lam_eq m j hjm, abs_mul, abs_of_pos (by exact_mod_cast hdj1_pos : (0 : ℚ) < (st.d (j.val + 1) : ℚ))]
      have hdQ : (st.d (j.val + 1) : ℚ) ≤ (2 : ℚ) ^ 462 := by exact_mod_cast hdj1_le
      have hB : (2 : ℚ) ^ Bexp ≤ (2 : ℚ) ^ 516 := pow_le_pow_right₀ (by norm_num) hBexp
      have hmul : (st.d (j.val + 1) : ℚ) * |mu m j| ≤ (2 : ℚ) ^ 462 * (2 : ℚ) ^ 516 :=
        mul_le_mul hdQ (hmu_mj.trans hB) (abs_nonneg _) (by positivity)
      have hpow : (2 : ℚ) ^ 462 * (2 : ℚ) ^ 516 = (2 : ℚ) ^ 978 := by rw [← pow_add]
      exact hmul.trans_eq hpow
    exact_mod_cast hQ
  have h2lam : |2 * st.lam m j| ≤ (2 : Int) ^ 985 := by
    rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]
    exact (mul_le_mul_of_nonneg_left hlam_mj_le (by decide)).trans (two_mul_pow_le_pow (a := 978) (c := 985) (by decide))
  have hnum_le : |2 * st.lam m j + st.d (j.val + 1)| ≤ (2 : Int) ^ 986 := by
    have h1 := abs_add_le (2 * st.lam m j) (st.d (j.val + 1))
    rw [abs_of_pos hdj1_pos] at h1
    exact h1.trans ((add_le_add h2lam hdj1_le).trans (two_pow_add_le_pow (a := 985) (b := 462) (c := 986) (by decide) (by decide)))
  have hrem_mj : 2 * |st.lam m j - q * st.d (j.val + 1)| ≤ st.d (j.val + 1) := rdiv_rem_bound hdj1_pos
  have hmu_diff_half : |mu m j - (q : ℚ)| ≤ 1 / 2 := by
    have hremQ : 2 * |(st.lam m j : ℚ) - (q : ℚ) * (st.d (j.val + 1) : ℚ)| ≤ (st.d (j.val + 1) : ℚ) := by
      exact_mod_cast hrem_mj
    have hposQ : (0 : ℚ) < (st.d (j.val + 1) : ℚ) := by exact_mod_cast hdj1_pos
    rw [gs.lam_eq m j hjm, show (st.d (j.val + 1) : ℚ) * mu m j - (q : ℚ) * (st.d (j.val + 1) : ℚ) =
        (st.d (j.val + 1) : ℚ) * (mu m j - (q : ℚ)) by ring, abs_mul,
        abs_of_pos hposQ] at hremQ
    nlinarith
  have hq_abs : |q| ≤ (2 : Int) ^ (Bexp + 1) := by
    have hQ : |(q : ℚ)| ≤ (2 : ℚ) ^ (Bexp + 1) := by
      have htri : |(q : ℚ)| ≤ |mu m j| + |mu m j - (q : ℚ)| := by
        have := abs_sub_abs_le_abs_sub (q : ℚ) (mu m j)
        rw [abs_sub_comm] at this; linarith
      have h1le : (1 : ℚ) ≤ (2 : ℚ) ^ Bexp := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    exact_mod_cast hQ
  have hq_517 : |q| ≤ (2 : Int) ^ 517 :=
    hq_abs.trans (pow_le_pow_right₀ (by decide) (by omega))
  have hqd_le : |q * st.d (j.val + 1)| ≤ (2 : Int) ^ 985 := by
    rw [abs_mul, abs_of_pos hdj1_pos]
    calc |q| * st.d (j.val + 1)
        ≤ (2 : Int) ^ 517 * (2 : Int) ^ 462 := mul_le_mul hq_517 hdj1_le (le_of_lt hdj1_pos) (by positivity)
      _ = (2 : Int) ^ 979 := by rw [← pow_add]
      _ ≤ (2 : Int) ^ 985 := pow_le_pow_right₀ (by decide) (by decide)
  have hnew_lam_mj : |st.lam m j - q * st.d (j.val + 1)| ≤ (2 : Int) ^ 504 := by
    have : (2 : Int) ^ 462 ≤ (2 : Int) ^ 504 := pow_le_pow_right₀ (by decide) (by decide)
    omega
  have hBj_le : ∀ t : Fin k, |st.B j t| ≤ (2 : Int) ^ 253 := by
    intro t
    have hsq := (coord_sq_le_normSqZ (st.B j) t).trans hnormJ
    rw [← sq] at hsq
    have hpow : ((2 : Int) ^ 253) ^ 2 = (2 : Int) ^ 506 := by rw [← pow_mul]
    rw [← hpow] at hsq
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hBm_le : ∀ t : Fin k, |st.B m t| ≤ (2 : Int) ^ 1040 := by
    intro t
    have hnormM : (normSqZ (st.B m) : ℚ) ≤ (2 : ℚ) ^ 1542 := by
      rw [gs.normSq_eq m]
      have hterm : ∀ r : Fin k, (mu m r) ^ 2 * normSqQ (bstar r) ≤ (2 : ℚ) ^ 1536 := by
        intro r
        have hbr := gs.bstar_norm_le_504 hk12 r
        have hbr_nn := normSqQ_nonneg (bstar r)
        have hmu_sq : (mu m r) ^ 2 ≤ (2 : ℚ) ^ 1032 := by
          by_cases hlt : r < m
          · have h1 := (hmuM r hlt).trans (pow_le_pow_right₀ (by norm_num) hBexp)
            have h2 := sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
            rw [← pow_mul] at h2; exact h2
          · by_cases heq : r = m
            · subst heq; rw [gs.diag_one, one_pow]; exact one_le_pow₀ (by norm_num)
            · rw [gs.upper_zero m r (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)), zero_pow (by decide)]
              positivity
        have hmul := mul_le_mul hmu_sq hbr hbr_nn (by positivity)
        have hpow : (2 : ℚ) ^ 1032 * (2 : ℚ) ^ 504 = (2 : ℚ) ^ 1536 := by rw [← pow_add]
        exact hmul.trans_eq hpow
      calc ∑ r : Fin k, (mu m r) ^ 2 * normSqQ (bstar r)
          ≤ ∑ _r : Fin k, (2 : ℚ) ^ 1536 := Finset.sum_le_sum (fun r _ => hterm r)
        _ = (k : ℚ) * (2 : ℚ) ^ 1536 := by simp
        _ ≤ 12 * (2 : ℚ) ^ 1536 := by
            have hkQ : (k : ℚ) ≤ 12 := by exact_mod_cast hk12
            exact mul_le_mul_of_nonneg_right hkQ (by positivity)
        _ ≤ (2 : ℚ) ^ 1542 := by
            have h64 : (12 : ℚ) ≤ (2 : ℚ) ^ 6 := by norm_num
            have h1 := mul_le_mul_of_nonneg_right h64 (pow_nonneg (show (0 : ℚ) ≤ 2 by norm_num) 1536)
            rw [← pow_add] at h1; exact h1
    have hsq : ((st.B m t : ℚ)) ^ 2 ≤ ((2 : ℚ) ^ 1040) ^ 2 := by
      have h1 : (st.B m t : ℚ) ^ 2 ≤ (normSqZ (st.B m) : ℚ) := by
        rw [sq]; exact_mod_cast coord_sq_le_normSqZ (st.B m) t
      have h2 : (2 : ℚ) ^ 1542 ≤ ((2 : ℚ) ^ 1040) ^ 2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      exact (h1.trans hnormM).trans h2
    exact_mod_cast abs_le_of_sq_le_sq hsq (by positivity)
  have hB_bounds : ∀ t : Fin k, |q * st.B j t| ≤ (2 : Int) ^ 775 ∧ |st.B m t - q * st.B j t| ≤ (2 : Int) ^ 1050 := by
    intro t
    have h1 : |q * st.B j t| ≤ (2 : Int) ^ 775 := by
      rw [abs_mul]
      calc |q| * |st.B j t|
          ≤ (2 : Int) ^ 517 * (2 : Int) ^ 253 := mul_le_mul hq_517 (hBj_le t) (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 770 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 775 := pow_le_pow_right₀ (by decide) (by decide)
    have h2 : |st.B m t - q * st.B j t| ≤ (2 : Int) ^ 1050 := by
      have htri := abs_sub (st.B m t) (q * st.B j t)
      have hle := two_pow_add_le_pow (a := 1040) (b := 775) (c := 1050) (by decide) (by decide)
      exact htri.trans ((add_le_add (hBm_le t) h1).trans hle)
    exact ⟨h1, h2⟩
  have hlam_r_bounds : ∀ r : Fin k, r < j →
      |q * st.lam j r| ≤ (2 : Int) ^ 1025 ∧ |st.lam m r - q * st.lam j r| ≤ (2 : Int) ^ 1026 := by
    intro r hrj
    have hdr_pos : 0 < st.d (r.val + 1) := gs.d_pos (r.val + 1) (by omega)
    have hdr_le : st.d (r.val + 1) ≤ (2 : Int) ^ 462 :=
      (gs.d_bound (r.val + 1) (by omega)).trans
        ((M0_pow_le (by omega)).trans (pow_le_pow_right₀ (by decide) (by omega)))
    have hljr : |st.lam j r| ≤ (2 : Int) ^ 462 := by have := hredJ r hrj; omega
    have hlmr : |st.lam m r| ≤ (2 : Int) ^ 978 := by
      have hQ : |(st.lam m r : ℚ)| ≤ (2 : ℚ) ^ 978 := by
        rw [gs.lam_eq m r (lt_trans hrj hjm), abs_mul,
            abs_of_pos (by exact_mod_cast hdr_pos : (0 : ℚ) < (st.d (r.val + 1) : ℚ))]
        have hmu_mr := (hmuM r (lt_trans hrj hjm)).trans (pow_le_pow_right₀ (by norm_num) hBexp)
        have hmul := mul_le_mul (by exact_mod_cast hdr_le : (st.d (r.val + 1) : ℚ) ≤ (2 : ℚ) ^ 462)
          hmu_mr (abs_nonneg _) (by positivity)
        have hpow : (2 : ℚ) ^ 462 * (2 : ℚ) ^ 516 = (2 : ℚ) ^ 978 := by rw [← pow_add]
        exact hmul.trans_eq hpow
      exact_mod_cast hQ
    have h1 : |q * st.lam j r| ≤ (2 : Int) ^ 1025 := by
      rw [abs_mul]
      calc |q| * |st.lam j r|
          ≤ (2 : Int) ^ 517 * (2 : Int) ^ 462 := mul_le_mul hq_517 hljr (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 979 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 1025 := pow_le_pow_right₀ (by decide) (by decide)
    have h2 : |st.lam m r - q * st.lam j r| ≤ (2 : Int) ^ 1026 := by
      have htri := abs_sub (st.lam m r) (q * st.lam j r)
      have h2p := two_pow_add_le_pow (a := 978) (b := 1025) (c := 1026) (by decide) (by decide)
      exact htri.trans ((add_le_add hlmr h1).trans h2p)
    exact ⟨h1, h2⟩
  -- Prove `GSWitness basis0 st' bstar mu'`
  have hgs' : GSWitness basis0 st' bstar mu' := by
    obtain ⟨U, hUdet, hUB⟩ := gs.unimod
    let E : Matrix (Fin k) (Fin k) Int :=
      Matrix.of (fun r s => (if r = s then (1 : Int) else 0) + if r = j ∧ s = m then -q else 0)
    have hEdet : E.det = 1 := elemColOp_det j m hjm (-q)
    refine
      { unimod := ⟨U * E, ?_, ?_⟩
        orth := gs.orth
        norm_pos := gs.norm_pos
        diag_one := fun i => by
          dsimp only [mu']
          have h1 : ¬(i = m ∧ i = j) := by intro ⟨h1, h2⟩; subst h1; exact ne_of_lt hjm h2.symm
          have h2 : ¬(i = m ∧ i < j) := by intro ⟨h1, h2⟩; subst h1; exact not_lt.mpr (le_of_lt hjm) h2
          rw [if_neg h1, if_neg h2]; exact gs.diag_one i
        upper_zero := fun i r hir => by
          dsimp only [mu']
          have h1 : ¬(i = m ∧ r = j) := by intro ⟨h1, h2⟩; subst h1; subst h2; exact not_lt.mpr (le_of_lt hjm) hir
          have h2 : ¬(i = m ∧ r < j) := by intro ⟨h1, h2⟩; subst h1; exact not_lt.mpr (le_of_lt (lt_trans h2 hjm)) hir
          rw [if_neg h1, if_neg h2]; exact gs.upper_zero i r hir
        decomp := fun i t => ?_
        d_zero := gs.d_zero
        d_pos := gs.d_pos
        d_bound := gs.d_bound
        bstar_bound := gs.bstar_bound
        d_eq := gs.d_eq
        lam_eq := fun i r hri => ?_ }
    · rw [Matrix.det_mul, hEdet, mul_one]; exact hUdet
    · intro i t
      dsimp only [st']
      have hmul : ∑ r : Fin k, basis0 t r * (U * E) r i =
          (∑ r : Fin k, basis0 t r * U r i) + (if i = m then (-q) * ∑ r : Fin k, basis0 t r * U r j else 0) := by
        simp only [Matrix.mul_apply, E, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single i]
          · simp
          · intro s _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        · by_cases hi : i = m
          · rw [hi]; simp only [↓reduceIte, and_true]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_eq_single j]
            · simp; ring
            · intro s _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ j) h
          · simp [hi]
      rw [hmul, ← hUB i t, ← hUB j t]
      by_cases hi : i = m
      · rw [hi]; simp only [↓reduceIte]; ring
      · simp [hi]
    · dsimp only [st', mu']
      by_cases hi : i = m
      · rw [hi]; simp only [↓reduceIte, true_and]
        push_cast; rw [gs.decomp m t, gs.decomp j t, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r _
        by_cases hrj : r = j
        · rw [hrj, if_pos rfl, gs.diag_one j]; ring
        · rw [if_neg hrj]
          by_cases hlt : r < j
          · rw [if_pos hlt]; ring
          · rw [if_neg hlt, gs.upper_zero j r (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hrj))]; ring
      · simp only [hi, ↓reduceIte, false_and]; exact gs.decomp i t
    · dsimp only [st', mu']
      by_cases h1 : i = m ∧ r = j
      · rw [h1.1, h1.2]
        simp only [↓reduceIte, and_self]; push_cast; rw [gs.lam_eq m j hjm]; ring
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i = m ∧ r < j
        · rw [h2.1]
          simp only [h2.2, and_self, ↓reduceIte]; push_cast
          rw [gs.lam_eq m r (h2.1 ▸ hri), gs.lam_eq j r h2.2]; ring
        · rw [if_neg h2, if_neg h2]; exact gs.lam_eq i r hri
  have hmu'_bound : ∀ r : Fin k, r < m → |mu' m r| ≤ (2 : ℚ) ^ (Bexp + 1) := by
    intro r hrm
    dsimp only [mu']
    by_cases hrj : r = j
    · subst hrj; simp only [↓reduceIte, and_self]
      have h1 : (1 / 2 : ℚ) ≤ 1 := by norm_num
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (Bexp + 1) := one_le_pow₀ (by norm_num)
      linarith
    · rw [if_neg (by intro h; exact hrj h.2)]
      by_cases hlt : r < j
      · simp only [hlt, and_self, ↓reduceIte]
        have hdr_pos : (0 : ℚ) < (st.d (r.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (r.val + 1) (by omega)
        have hmu_jr : |mu j r| ≤ 1 / 2 := by
          have h1 : 2 * |(st.lam j r : ℚ)| ≤ (st.d (r.val + 1) : ℚ) := by exact_mod_cast hredJ r hlt
          rw [gs.lam_eq j r hlt, abs_mul, abs_of_pos hdr_pos] at h1
          nlinarith
        have htri := abs_sub (mu m r) ((q : ℚ) * mu j r)
        have hqQ : |(q : ℚ)| ≤ (2 : ℚ) ^ Bexp + 1 / 2 := by
          have h1 := abs_sub_abs_le_abs_sub (q : ℚ) (mu m j)
          rw [abs_sub_comm] at h1; linarith [hmu_mj, hmu_diff_half]
        have hprod : |(q : ℚ) * mu j r| ≤ ((2 : ℚ) ^ Bexp + 1 / 2) * (1 / 2) := by
          rw [abs_mul]; exact mul_le_mul hqQ hmu_jr (abs_nonneg _) (by positivity)
        have hmr := hmuM r hrm
        have h1le : (1 : ℚ) ≤ (2 : ℚ) ^ Bexp := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      · rw [if_neg (by intro h; exact hlt h.2)]
        exact (hmuM r hrm).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨⟨hdj1_pos, h2lam, hnum_le, h2dj1, hq_abs, hB_bounds, hqd_le, hnew_lam_mj, hlam_r_bounds⟩,
    hgs', ?_, hmu'_bound⟩
  simp only [st', ↓reduceIte, and_self]; exact hrem_mj

-- ============================================================================
-- 3. Potential Function, Termination Bound, and Final Hermite-SVP Quality
-- ============================================================================

def pot {k : Nat} (st : LLLState k) : Nat :=
  (∏ j ∈ Finset.Ico 1 k, st.d j).toNat

theorem pot_pos_and_bound {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) :
    1 ≤ pot st ∧ pot st ≤ 2 ^ 2772 := by
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico 1 k, st.d j :=
    Finset.prod_pos (fun j hj => gs.d_pos j (by have := (Finset.mem_Ico.mp hj).2; omega))
  have hprod_le : ∏ j ∈ Finset.Ico 1 k, st.d j ≤ (2 : Int) ^ 2772 := by
    have h1 : ∏ j ∈ Finset.Ico 1 k, st.d j ≤ ∏ j ∈ Finset.Ico 1 k, (2 : Int) ^ (42 * j) := by
      apply finset_prod_le_prod_int
      · intro j hj; exact le_of_lt (gs.d_pos j (by have := (Finset.mem_Ico.mp hj).2; omega))
      · intro j hj
        exact (gs.d_bound j (by have := (Finset.mem_Ico.mp hj).2; omega)).trans
          (M0_pow_le (by have := (Finset.mem_Ico.mp hj).2; omega))
    rw [Finset.prod_pow_eq_pow_sum] at h1
    have hsum : ∑ j ∈ Finset.Ico 1 k, 42 * j ≤ 2772 := by
      have hsub : Finset.Ico 1 k ⊆ Finset.Ico 1 12 := Finset.Ico_subset_Ico_right hk12
      calc ∑ j ∈ Finset.Ico 1 k, 42 * j
          ≤ ∑ j ∈ Finset.Ico 1 12, 42 * j := Finset.sum_le_sum_of_subset hsub
        _ = 2772 := by decide
    exact h1.trans (pow_le_pow_right₀ (by decide) hsum)
  unfold pot
  refine ⟨by omega, ?_⟩
  have : ((∏ j ∈ Finset.Ico 1 k, st.d j).toNat : Int) = ∏ j ∈ Finset.Ico 1 k, st.d j :=
    Int.toNat_of_nonneg (le_of_lt hprod_pos)
  exact_mod_cast (this.symm ▸ hprod_le)

def MAX_SWAPS : Nat := 103 * 555 + 1

theorem two_mul_delta_pow : 32 * 29 ^ 103 ≤ 30 ^ 103 := by norm_num

private theorem max_swaps_aux {N P C : Nat} (hP : 1 ≤ P)
    (h1 : C * 29 ^ N ≤ 30 ^ N)
    (h : 30 ^ (N + 1) * P ≤ 29 ^ (N + 1) * C) : False := by
  have h2 : 29 ^ (N + 1) * C < 30 ^ (N + 1) := by
    rw [pow_succ, pow_succ]
    have hpos : 0 < 30 ^ N := Nat.pow_pos (by decide)
    calc 29 ^ N * 29 * C = 29 * (C * 29 ^ N) := by ring
      _ ≤ 29 * 30 ^ N := Nat.mul_le_mul_left 29 h1
      _ < 30 * 30 ^ N := Nat.mul_lt_mul_of_pos_right (by decide) hpos
      _ = 30 ^ N * 30 := by ring
  have h3 : 30 ^ (N + 1) ≤ 30 ^ (N + 1) * P := Nat.le_mul_of_pos_right _ hP
  exact Nat.not_lt.mpr (h3.trans h) h2

theorem max_swaps_contradiction (P : Nat) (hP : 1 ≤ P)
    (h : 30 ^ MAX_SWAPS * P ≤ 29 ^ MAX_SWAPS * 2 ^ 2772) : False := by
  have h1 : 2 ^ 2772 * 29 ^ (103 * 555) ≤ 30 ^ (103 * 555) := by
    have h2772 : 2 ^ 2772 ≤ 2 ^ 2775 := Nat.pow_le_pow_right (by decide) (by decide)
    calc 2 ^ 2772 * 29 ^ (103 * 555)
        ≤ 2 ^ 2775 * 29 ^ (103 * 555) := Nat.mul_le_mul_right _ h2772
      _ = (32 * 29 ^ 103) ^ 555 := by
          rw [Nat.mul_pow, ← pow_mul, show (32 : Nat) = 2 ^ 5 by decide, ← pow_mul]
      _ ≤ (30 ^ 103) ^ 555 := Nat.pow_le_pow_left two_mul_delta_pow 555
      _ = 30 ^ (103 * 555) := by rw [← pow_mul]
  unfold MAX_SWAPS at h
  exact max_swaps_aux (N := 103 * 555) (C := 2 ^ 2772) hP h1 h

/-- Final Hermite-SVP quality and 64-bit output fit at termination (`m = k`). -/
theorem lll_final_quality {k : Nat} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) {basis0 : Basis k}
    (hdet : basis0.det ≠ 0) {st : LLLState k} (hinv : LLLInv basis0 k st) :
    HermiteShortVector 2510000 1000000 basis0 (st.B ⟨0, hk1⟩) ∧
    ∀ t : Fin k, -(2 : Int) ^ 63 ≤ st.B ⟨0, hk1⟩ t ∧ st.B ⟨0, hk1⟩ t < (2 : Int) ^ 63 := by
  obtain ⟨bstar, mu, gs, hred, hlov, _, _⟩ := hinv.exists_gs
  let f0 : Fin k := ⟨0, hk1⟩
  -- 1. First vector `st.B f0` equals `bstar f0` and has `normSqZ = d 1 > 0`
  have hB0_norm : normSqZ (st.B f0) = st.d 1 := by
    have hQ : (normSqZ (st.B f0) : ℚ) = (st.d 1 : ℚ) := by
      rw [gs.normSq_eq f0, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single f0]
      · rw [gs.diag_one, one_pow, one_mul]
      · intro r _ hne
        have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [gs.upper_zero f0 r hgt]; simp
      · intro h; exact absurd (Finset.mem_univ f0) h
    exact_mod_cast hQ
  have hB0_pos : 0 < normSqZ (st.B f0) := by rw [hB0_norm]; exact gs.d_pos 1 hk1
  have hB0_ne0 : st.B f0 ≠ 0 := by
    intro h0; rw [h0] at hB0_pos; simp [normSqZ, dotZ] at hB0_pos
  -- 2. Coordinate fit in signed 64-bit integer (`|st.B f0 t| ≤ 2^21 < 2^63`)
  have hcoord64 : ∀ t : Fin k, -(2 : Int) ^ 63 ≤ st.B f0 t ∧ st.B f0 t < (2 : Int) ^ 63 := by
    intro t
    have h1 : st.B f0 t * st.B f0 t ≤ (2 : Int) ^ 42 := by
      have := (coord_sq_le_normSqZ (st.B f0) t).trans (hB0_norm.symm ▸ gs.d_bound 1 hk1)
      simpa [M0_INT] using this
    have h2 : |st.B f0 t| ≤ (2 : Int) ^ 21 := by
      have hsq : (st.B f0 t) ^ 2 ≤ ((2 : Int) ^ 21) ^ 2 := by rw [sq]; linarith
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have h3 : (2 : Int) ^ 21 < (2 : Int) ^ 63 := by norm_num
    have := abs_le.mp h2; omega
  -- 3. `InLattice basis0 (st.B f0)`
  have hlat : InLattice basis0 (st.B f0) := by
    obtain ⟨U, _, hUB⟩ := gs.unimod
    exact ⟨fun r => U r f0, fun t => hUB f0 t⟩
  -- 4. Lovász ratio: `normSqQ (bstar i) ≤ (60 / 43) * normSqQ (bstar (i+1))`
  have hstep_ratio : ∀ i : Fin k, (hi : i.val + 1 < k) →
      normSqQ (bstar i) ≤ (60 / 43 : ℚ) * normSqQ (bstar ⟨i.val + 1, hi⟩) := by
    intro i hi
    let i1 : Fin k := ⟨i.val + 1, hi⟩
    have hl := hlov i hi
    have hr := hred i1 hi i (by change i.val < i.val + 1; omega)
    have h4lam : 4 * (st.lam i1 i) ^ 2 ≤ (st.d (i.val + 1)) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_le.mp (show |2 * st.lam i1 i| ≤ st.d (i.val + 1) by
        rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]; exact hr)])
        (abs_le.mp (show |2 * st.lam i1 i| ≤ st.d (i.val + 1) by
          rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]; exact hr)).2
      linarith
    have h749 : 43 * (st.d (i.val + 1)) ^ 2 ≤ 60 * (st.d i.val * st.d (i.val + 2)) := by
      unfold DELTA_NUM DELTA_DEN at hl; linarith
    have h749Q : (43 : ℚ) * (st.d (i.val + 1) : ℚ) ^ 2 ≤ 60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by
      exact_mod_cast h749
    have hd_i_pos : (0 : ℚ) < (st.d i.val : ℚ) := by exact_mod_cast gs.d_pos i.val (by omega)
    have hd_i1_pos : (0 : ℚ) < (st.d (i.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (i.val + 1) (by omega)
    have hdeq1 : (st.d (i.val + 1) : ℚ) = (st.d i.val : ℚ) * normSqQ (bstar i) := gs.d_eq i
    have hdeq2 : (st.d (i.val + 2) : ℚ) = (st.d (i.val + 1) : ℚ) * normSqQ (bstar i1) := gs.d_eq i1
    have hprod_pos : (0 : ℚ) < (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) := mul_pos hd_i_pos hd_i1_pos
    have hfac : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) ≤
        (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) := by
      have hL : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) =
          43 * (st.d (i.val + 1) : ℚ) ^ 2 := by rw [hdeq1]; ring
      have hR : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) =
          60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by rw [hdeq2]; ring
      linarith
    have h749_b : 43 * normSqQ (bstar i) ≤ 60 * normSqQ (bstar i1) :=
      le_of_mul_le_mul_left hfac hprod_pos
    linarith
  have hpow_ratio : ∀ j : Fin k, normSqQ (bstar f0) ≤ (60 / 43 : ℚ) ^ j.val * normSqQ (bstar j) := by
    intro ⟨jv, hjv⟩
    induction jv with
    | zero => simp [f0]
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep_ratio ⟨m, by omega⟩ hjv
      have h3 : (60 / 43 : ℚ) ^ m * normSqQ (bstar ⟨m, by omega⟩) ≤
          (60 / 43 : ℚ) ^ m * ((60 / 43 : ℚ) * normSqQ (bstar ⟨m + 1, hjv⟩)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [pow_succ]; linarith
  have hprod_Q : (normSqZ (st.B f0) : ℚ) ^ k ≤ (60 / 43 : ℚ) ^ (k * (k - 1) / 2) * (basis0.det : ℚ) ^ 2 := by
    have hb0Q : (normSqZ (st.B f0) : ℚ) = normSqQ (bstar f0) := by
      rw [hB0_norm, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul]
    rw [hb0Q]
    have hprod_le : ∏ j : Fin k, normSqQ (bstar f0) ≤
        ∏ j : Fin k, ((60 / 43 : ℚ) ^ j.val * normSqQ (bstar j)) := by
      apply finset_prod_le_prod_rat
      · intro _ _; exact normSqQ_nonneg _
      · intro j _; exact hpow_ratio j
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum] at hprod_le
    have hsum_j : ∑ j : Fin k, j.val = k * (k - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) k]
      exact Finset.sum_range_id k
    have hprod_bstar : ∏ j : Fin k, normSqQ (bstar j) = (basis0.det : ℚ) ^ 2 := by
      have h1 := gs.d_prod k le_rfl
      have h2 := gs.dk_eq_det_sq
      rw [show Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ by ext r; simp [r.isLt]] at h1
      rw [← h1, h2]; push_cast; rfl
    rw [hsum_j, hprod_bstar] at hprod_le
    exact hprod_le
  -- 5. Cast to `ℝ` and prove `HermiteLengthBound 2510000 1000000 basis0 (st.B f0)`
  have hbound : HermiteLengthBound 2510000 1000000 basis0 (st.B f0) := by
    unfold HermiteLengthBound
    rw [← normSqZ_eq_squaredNorm]
    have hLHS_nn : (0 : ℝ) ≤ Real.sqrt (normSqZ (st.B f0) : ℝ) := Real.sqrt_nonneg _
    have hRHS_nn : (0 : ℝ) ≤ (2510000 : ℝ) / (1000000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹) := by positivity
    have hdet_pos : (0 : ℝ) < (|basis0.det| : ℝ) := by
      have : (0 : Int) < |basis0.det| := abs_pos.mpr hdet
      exact_mod_cast this
    have h4k_pos : 0 < 4 * k := by omega
    suffices hpow4k : (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) ≤
        ((2510000 : ℝ) / (1000000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) by
      by_contra hlt
      have hgt : ((2510000 : ℝ) / (1000000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) <
          (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) :=
        pow_lt_pow_left₀ (not_le.mp hlt) hRHS_nn (by omega)
      linarith
    have hL_eq : (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) = ((normSqZ (st.B f0) : ℝ) ^ k) ^ 2 := by
      rw [show 4 * k = 2 * (2 * k) by omega, pow_mul, Real.sq_sqrt (by exact_mod_cast le_of_lt hB0_pos),
          show 2 * k = k * 2 by omega, pow_mul]
    have hR_eq : ((2510000 : ℝ) / (1000000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
        ((2510000 : ℝ) / (1000000 : ℝ)) ^ (4 * k) * ((basis0.det : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)), ← Real.rpow_mul (le_of_lt hdet_pos)]
      have hexp : (k : ℝ)⁻¹ * ((4 * k : Nat) : ℝ) = (4 : ℝ) := by
        push_cast; field_simp [show (k : ℝ) ≠ 0 by positivity]
      rw [hexp, show (4 : ℝ) = ((4 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1
      have habs : (|basis0.det| : ℝ) ^ 2 = (basis0.det : ℝ) ^ 2 := by
        rw [show (|basis0.det| : ℝ) = |(basis0.det : ℝ)| by exact_mod_cast rfl, sq_abs]
      rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, habs]
    rw [hL_eq, hR_eq]
    have hprod_R : (normSqZ (st.B f0) : ℝ) ^ k ≤ (60 / 43 : ℝ) ^ (k * (k - 1) / 2) * (basis0.det : ℝ) ^ 2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hprod_Q
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat] at h
      exact h
    have hsq_R : ((normSqZ (st.B f0) : ℝ) ^ k) ^ 2 ≤
        ((60 / 43 : ℝ) ^ (k * (k - 1) / 2) * (basis0.det : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast pow_nonneg (le_of_lt hB0_pos) k) hprod_R 2
    rw [mul_pow, ← pow_mul (60 / 43 : ℝ)] at hsq_R
    have heven : k * (k - 1) / 2 * 2 = k * (k - 1) := by
      have : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      exact Nat.div_mul_cancel this
    rw [heven] at hsq_R
    have hconst_le : (60 / 43 : ℝ) ^ (k * (k - 1)) ≤ ((2510000 : ℝ) / (1000000 : ℝ)) ^ (4 * k) := by
      have h11 : (60 / 43 : ℝ) ^ 11 ≤ ((2510000 : ℝ) / (1000000 : ℝ)) ^ 4 := by norm_num
      have hkk : k * (k - 1) ≤ 11 * k := by
        have h1 : k - 1 ≤ 11 := by omega
        calc k * (k - 1) ≤ k * 11 := Nat.mul_le_mul_left k h1
          _ = 11 * k := by ring
      calc (60 / 43 : ℝ) ^ (k * (k - 1))
          ≤ (60 / 43 : ℝ) ^ (11 * k) := pow_le_pow_right₀ (by norm_num) hkk
        _ = ((60 / 43 : ℝ) ^ 11) ^ k := by rw [pow_mul]
        _ ≤ (((2510000 : ℝ) / (1000000 : ℝ)) ^ 4) ^ k := pow_le_pow_left₀ (by positivity) h11 k
        _ = ((2510000 : ℝ) / (1000000 : ℝ)) ^ (4 * k) := by rw [← pow_mul]
    have hmul_R := mul_le_mul_of_nonneg_right hconst_le (sq_nonneg ((basis0.det : ℝ) ^ 2))
    exact hsq_R.trans hmul_R
  exact ⟨⟨hB0_ne0, hlat, hbound⟩, hcoord64⟩

end HermiteSVP.LLL12


