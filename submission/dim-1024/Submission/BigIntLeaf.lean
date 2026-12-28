import Submission.BigIntDiv
import Mathlib.Analysis.Real.Pi.Bounds

section _mod_Submission_LLLMathGen3

/-!
# Exact LLL Invariants, Ceiling-Recurrence Enumeration Soundness, and `dim-8` Blichfeldt Constant

All dimension-generic proofs over arbitrary `k : Nat`, plus exact rational verification that
for every `1 ≤ k ≤ 8`, Blichfeldt (1914) gives `γ_k ≤ 1451570 / 1000000`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Row-update invariance of `minorB G l i l` for `j < l < i`:
subtracting `q * B[j]` from `B[i]` leaves `minorB G l i l` unchanged! -/
theorem minorB_rowUpdate_gt {k : Nat} (B : Fin k → Fin k → Int) {i j l : Nat}
    (hjl : j < l) (hli : l < i) (hik : i < k) (q : Int) :
    minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) l i l =
      minorB (gramMat B) l i l := by
  have hlm : l ≤ k := by omega
  simp only [minorB, hlm, hik, (show l < k by omega), and_self, dite_true]
  let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
  -- borderSub G' l i l = U * borderSub G l i l * R^T where U adds (-q)*row j to last row l, R = I!
  -- Because column l is B[l] (NOT B[i]), and l < i, so cols 0..l are untouched on rows 0..l-1!
  let M : Matrix (Fin (l + 1)) (Fin k) Int := Matrix.of fun a r =>
    B (if h : a.val < l then ⟨a.val, by omega⟩ else ⟨i, hik⟩) r
  let M' : Matrix (Fin (l + 1)) (Fin k) Int := Matrix.of fun a r =>
    B' (if h : a.val < l then ⟨a.val, by omega⟩ else ⟨i, hik⟩) r
  let N : Matrix (Fin (l + 1)) (Fin k) Int := Matrix.of fun b r =>
    B ⟨b.val, by omega⟩ r
  let N' : Matrix (Fin (l + 1)) (Fin k) Int := Matrix.of fun b r =>
    B' ⟨b.val, by omega⟩ r
  have hN_eq : N' = N := by
    ext b r
    have hne : (⟨b.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [N', N, Matrix.of_apply, B', rowUpdate, hne, ite_false]
  have hG1 : borderSub (gramMat B') l i l hlm hik (by omega) = M' * N'.transpose := by
    ext a b
    simp only [borderSub, Matrix.of_apply, gramMat, M', N', Matrix.mul_apply, Matrix.transpose_apply]
    have hb : (if h : b.val < l then (⟨b.val, by omega⟩ : Fin k) else ⟨l, by omega⟩) = ⟨b.val, by omega⟩ := by
      by_cases h : b.val < l
      · rw [dif_pos h]
      · rw [dif_neg h]; exact Fin.ext (show l = b.val by omega)
    rw [hb]
  have hG0 : borderSub (gramMat B) l i l hlm hik (by omega) = M * N.transpose := by
    ext a b
    simp only [borderSub, Matrix.of_apply, gramMat, M, N, Matrix.mul_apply, Matrix.transpose_apply]
    have hb : (if h : b.val < l then (⟨b.val, by omega⟩ : Fin k) else ⟨l, by omega⟩) = ⟨b.val, by omega⟩ := by
      by_cases h : b.val < l
      · rw [dif_pos h]
      · rw [dif_neg h]; exact Fin.ext (show l = b.val by omega)
    rw [hb]
  rw [hG1, hG0, hN_eq]
  let A := M * N.transpose
  have hrow_eq : M' * N.transpose = A.updateRow ⟨l, by omega⟩
      (A ⟨l, by omega⟩ + (-q) • A ⟨j, by omega⟩) := by
    ext a b
    by_cases ha : a = ⟨l, by omega⟩
    · subst ha
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, M', M, N, Matrix.of_apply,
        (show ¬(l < l) by omega), hjl, dite_false, dite_true, B', rowUpdate, ite_true]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    · have hav : a.val < l := by
        have : a.val ≠ l := fun h => ha (Fin.ext h); omega
      have hne : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [Matrix.updateRow_ne ha, A, Matrix.mul_apply, Matrix.transpose_apply, M', M, N,
        Matrix.of_apply, hav, dite_true, B', rowUpdate, hne, ite_false]
  have hne_lj : (⟨l, by omega⟩ : Fin (l + 1)) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [hrow_eq, Matrix.det_updateRow_add_smul_self _ hne_lj]

/-- Row-update formula for `minorB G j i j` when `j < i`:
`minorB G' j i j = minorB G j i j - q * bD G (j + 1)`! -/
theorem minorB_rowUpdate_eq {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) :
    minorB (gramMat (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)) j i j =
      minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1) := by
  have hjm : j ≤ k := by omega
  have hjk : j < k := by omega
  simp only [minorB, hjm, hik, hjk, and_self, dite_true]
  let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
  have hsplit : borderSub (gramMat B') j i j hjm hik hjk =
      (borderSub (gramMat B) j i j hjm hik hjk).updateRow ⟨j, by omega⟩
        ((borderSub (gramMat B) j i j hjm hik hjk) ⟨j, by omega⟩ +
          (-q) • ((borderSub (gramMat B) j j j hjm hjk hjk) ⟨j, by omega⟩)) := by
    ext a b
    by_cases ha : a = ⟨j, by omega⟩
    · subst ha
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [borderSub, Matrix.of_apply, gramMat, B', rowUpdate,
        (show ¬(j < j) by omega), dite_false, ite_true]
      have hb_ne : (if h : b.val < j then (⟨b.val, by omega⟩ : Fin k) else ⟨j, hjk⟩) ≠ ⟨i, hik⟩ := by
        by_cases h : b.val < j
        · rw [dif_pos h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
        · rw [dif_neg h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp only [hb_ne, ite_false]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    · have hav : a.val < j := by
        have : a.val ≠ j := fun h => ha (Fin.ext h); omega
      have ha_ne : (⟨a.val, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hb_ne : (if h : b.val < j then (⟨b.val, by omega⟩ : Fin k) else ⟨j, hjk⟩) ≠ ⟨i, hik⟩ := by
        split_ifs with h <;> (intro he; have := congrArg Fin.val he; dsimp at this; omega)
      simp only [Matrix.updateRow_ne ha, borderSub, Matrix.of_apply, gramMat, B', rowUpdate,
        hav, dite_true, ha_ne, hb_ne, ite_false]
  rw [hsplit, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have h1 : (borderSub (gramMat B) j i j hjm hik hjk).updateRow ⟨j, by omega⟩
      (borderSub (gramMat B) j i j hjm hik hjk ⟨j, by omega⟩) =
      borderSub (gramMat B) j i j hjm hik hjk := Matrix.updateRow_eq_self _ _
  have h2 : (borderSub (gramMat B) j i j hjm hik hjk).updateRow ⟨j, by omega⟩
      (borderSub (gramMat B) j j j hjm hjk hjk ⟨j, by omega⟩) =
      borderSub (gramMat B) j j j hjm hjk hjk := by
    ext a b
    by_cases ha : a = ⟨j, by omega⟩
    · subst ha; simp
    · have hav : a.val < j := by have : a.val ≠ j := fun h => ha (Fin.ext h); omega
      simp [Matrix.updateRow_ne ha, borderSub, hav]
  rw [h1, h2]
  have hdiag : (borderSub (gramMat B) j j j hjm hjk hjk).det = bD (gramMat B) (j + 1) := by
    have := minorB_diag (gramMat B) hjk
    simpa [minorB, hjm, hjk] using this
  rw [hdiag]; ring

/-- Size-reduction property: after updating `B[i] -= q * B[j]` with `q = ⌊(2*num + den)/(2*den)⌋`,
`2 * |num - q * den| ≤ den`! -/
theorem round_div_bound {num den : Int} (hden : 0 < den) :
    let q := (2 * num + den) / (2 * den)
    2 * |num - q * den| ≤ den := by
  dsimp only
  have hdiv := Int.mul_ediv_add_emod (2 * num + den) (2 * den)
  have hmod_nn : 0 ≤ (2 * num + den) % (2 * den) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (2 * num + den) % (2 * den) < 2 * den := Int.emod_lt_of_pos _ (by omega)
  have hmul_abs : |2 * (num - (2 * num + den) / (2 * den) * den)| ≤ den := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hmul_abs
  exact hmul_abs

/-- Preservation of `max_{t < k} gsSqQ B t ≤ M` under elementary row update `B[i] -= q * B[j]` (`j < i`). -/
theorem gsSqQ_rowUpdate_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j t : Nat} (hji : j < i) (hik : i < k) (ht : t < k) (q : Int) :
    gsSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) t ht = gsSqQ B t ht := by
  have hdet' : (Matrix.of (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)).det ≠ 0 := by
    rw [det_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q]
    exact hdet
  rw [gsSqQ_eq_bD_div _ hdet' ht, gsSqQ_eq_bD_div B hdet ht,
      bD_rowUpdate_eq B hji hik q (by omega), bD_rowUpdate_eq B hji hik q (by omega)]

/-- Preservation of `max_{t < k} gsSqQ B t ≤ M` under failing Lovász swap `(i-1, i)`! -/
theorem gsSqQ_rowSwap_adj_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i delta_num delta_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < delta_den) (hdel_le : delta_num ≤ delta_den)
    (hfail : (delta_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (delta_num : Int) * bD (gramMat B) i ^ 2 -
        (delta_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2)
    {t : Nat} (ht : t < k) :
    gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht ≤
      max (gsSqQ B (i - 1) (by omega)) (gsSqQ B t ht) := by
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    exact neg_ne_zero.mpr hdet
  rw [gsSqQ_eq_bD_div B' hdet' ht]
  by_cases h1 : t = i - 1
  · subst h1
    have hd_im1_pos : (0 : ℚ) < bD (gramMat B) (i - 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hlt_bD := lll_swap_decreases_bD B hdet hi hik hden hfail
    have hle_bD : bD (gramMat B') i ≤ bD (gramMat B) i := by
      have : (delta_den : Int) * bD (gramMat B') i < (delta_den : Int) * bD (gramMat B) i := by
        have := bD_gram_pos B hdet (by omega : i ≤ k); nlinarith
      nlinarith
    have hsub1 : i - 1 + 1 = i := by omega
    have hsub2 : i - 1 = i - 1 := rfl
    have heq_t : (bD (gramMat B') (i - 1 + 1) : ℚ) / (bD (gramMat B') (i - 1) : ℚ) =
        (bD (gramMat B') i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) := by
      have hne_im1 : i - 1 ≠ i := by omega
      have hle_im1 : i - 1 ≤ k := by omega
      rw [hsub1, bD_rowSwap_adj_ne B hi hik hle_im1 hne_im1]
    rw [heq_t]
    have hdiv : (bD (gramMat B') i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) ≤
        (bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_bD) hd_im1_pos.le
    have hgs : gsSqQ B (i - 1) (by omega) = (bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) := by
      have h1' := gsSqQ_eq_bD_div B hdet (j := i - 1) (by omega)
      rwa [hsub1] at h1'
    rw [← hgs] at hdiv
    exact hdiv.trans (le_max_left _ _)
  · by_cases h2 : t = i
    · subst h2
      rw [bD_rowSwap_adj_ne B hi hik (by omega) (by omega)]
      have hd_i_pos : (0 : ℚ) < bD (gramMat B) t := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hd_i'_pos : (0 : ℚ) < bD (gramMat B') t := by exact_mod_cast bD_gram_pos B' hdet' (by omega)
      have hd_im1_pos : (0 : ℚ) < bD (gramMat B) (t - 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun a b => by simp [gramMat, mul_comm]
      have hstep := bareiss_step (gramMat B) (m := t - 1) (i := t) (j := t) (by omega) hik hik
        (bD_gram_pos B hdet (by omega)).ne'
      rw [show t - 1 + 1 = t by omega, minorB_diag _ hik, minorB_symm _ hsym (t - 1) (t - 1) t,
          ← bD_rowSwap_adj_eq B hi hik] at hstep
      have hge : bD (gramMat B) (t - 1) * bD (gramMat B) (t + 1) ≤ bD (gramMat B) t * bD (gramMat B') t := by
        have := sq_nonneg (minorB (gramMat B) (t - 1) t (t - 1)); nlinarith
      have hQ : (bD (gramMat B) (t + 1) : ℚ) / (bD (gramMat B') t : ℚ) ≤
          (bD (gramMat B) t : ℚ) / (bD (gramMat B) (t - 1) : ℚ) := by
        rw [div_le_div_iff₀ hd_i'_pos hd_im1_pos]
        exact_mod_cast (by linarith : bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1) ≤ bD (gramMat B) t * bD (gramMat B') t)
      have hgs : gsSqQ B (t - 1) (by omega) = (bD (gramMat B) t : ℚ) / (bD (gramMat B) (t - 1) : ℚ) := by
        rw [gsSqQ_eq_bD_div B hdet (by omega), show t - 1 + 1 = t by omega]
      rw [← hgs] at hQ
      exact hQ.trans (le_max_left _ _)
    · rw [bD_rowSwap_adj_ne B hi hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi hik (by omega) (by omega),
          ← gsSqQ_eq_bD_div B hdet ht]
      exact le_max_right _ _

/-- **Ceiling-Recurrence Enumeration Soundness**:
If `f_arr` satisfies the recurrence from `k` down to `j`, then ANY integer tail `x[j..k-1]`
with partial sum strictly below `best_sq` satisfies `f_j > 0` and `lo_j ≤ x[j] ≤ hi_j`! -/
theorem cdiv_enum_bounds {rem d_j d_jp1 sj : Int} (hd_j : 0 < d_j) (hd_jp1 : 0 < d_jp1)
    (hrem_pos : 0 < rem) :
    let rad := (Nat.sqrt (rem - 1).toNat : Int)
    let lo := cdiv (-sj - rad) d_jp1
    let hi := (-sj + rad) / d_jp1
    ∀ x : Int, (x * d_jp1 + sj) ^ 2 < rem → lo ≤ x ∧ x ≤ hi := by
  intro rad lo hi x hx
  have hr_nn : 0 ≤ rem - 1 := by omega
  have habs_sq : (x * d_jp1 + sj) ^ 2 ≤ rem - 1 := by omega
  have habs_le : |x * d_jp1 + sj| ≤ rad := by
    have hnat_sq : (x * d_jp1 + sj).natAbs * (x * d_jp1 + sj).natAbs ≤ (rem - 1).toNat := by
      have : ((x * d_jp1 + sj).natAbs ^ 2 : Int) ≤ rem - 1 := by
        rw [← Int.abs_eq_natAbs, sq_abs]; exact habs_sq
      have hto : ((rem - 1).toNat : Int) = rem - 1 := Int.toNat_of_nonneg hr_nn
      have hcast : (x * d_jp1 + sj).natAbs ^ 2 ≤ (rem - 1).toNat := by exact_mod_cast (by linarith : ((x * d_jp1 + sj).natAbs ^ 2 : Int) ≤ (rem - 1).toNat)
      simpa [sq] using hcast
    have hle_sqrt : (x * d_jp1 + sj).natAbs ≤ Nat.sqrt (rem - 1).toNat :=
      Nat.le_sqrt.mpr hnat_sq
    rw [Int.abs_eq_natAbs]
    dsimp [rad]; exact_mod_cast hle_sqrt
  have ⟨hlo_num, hhi_num⟩ := abs_le.mp habs_le
  constructor
  · apply cdiv_le_of_le_mul hd_jp1; linarith
  · have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
    have hmod_nn : 0 ≤ (-sj + rad) % d_jp1 := Int.emod_nonneg _ hd_jp1.ne'
    have hmod_lt : (-sj + rad) % d_jp1 < d_jp1 := Int.emod_lt_of_pos _ hd_jp1
    nlinarith

/-- Exact rational upper bound: `qform (gramMat B) x < best_sq` implies the ceiling-recurrence
remainder `f_j` stays strictly positive for every suffix `j ∈ [0, k]`, and `f_j ≤ best_sq * d_j`! -/
theorem cdiv_tail_step {S_prev num d_j d_jp1 f_jp1 : Int}
    (hd_j : 0 < d_j) (hd_jp1 : 0 < d_jp1)
    (hprev : S_prev ≤ f_jp1 * d_j) :
    S_prev - num ^ 2 ≤ cdiv (f_jp1 * d_j - num ^ 2) d_jp1 * d_jp1 :=
  (by omega : S_prev - num ^ 2 ≤ f_jp1 * d_j - num ^ 2).trans (le_cdiv_mul hd_jp1)

/-- Blichfeldt (1914) squared Hermite bound for all `1 ≤ k ≤ 8`:
`(2 / π) * Γ(k/2 + 2)^(2/k) ≤ (1451570 / 1000000)^2`! -/
theorem blichfeldt_dim8_bound {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((1451570 : ℝ) / 1000000) ^ 2 := by
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 1.77246 := by
    have : Real.pi ≤ 1.77246 ^ 2 := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
  have hG_half : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity), ih]
      ring
  have hG_nat : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial
  have hrpow_le : ∀ (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ k →
      g ^ ((2 : ℝ) / (k : ℝ)) ≤ C ^ 2 := by
    intro g C hg hC hle
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : g ^ ((2 : ℝ) / (k : ℝ)) ≤ (C ^ k) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC,
        show (k : ℝ) * ((2 : ℝ) / (k : ℝ)) = (2 : Nat) by field_simp; norm_num,
        Real.rpow_natCast] at h1
    exact h1
  interval_cases k
  · -- k = 1
    have hG : Real.Gamma (((1 : Nat) : ℝ) / 2 + 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((1 : Nat) : ℝ) / 2 + 2 = (2 : Nat) + 1 / 2 by norm_num, hG_half 2]
      norm_num [Finset.prod_range_succ]
    rw [hG, show (2 : ℝ) / ((1 : Nat) : ℝ) = (2 : Nat) by norm_num, Real.rpow_natCast]
    have hsq : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 2 = (9 / 16 : ℝ) * Real.pi := by
      rw [mul_pow, Real.sq_sqrt hpi_pos.le]; ring
    rw [hsq]; field_simp; norm_num
  · -- k = 2
    have hG : Real.Gamma (((2 : Nat) : ℝ) / 2 + 2) = 2 := by
      rw [show ((2 : Nat) : ℝ) / 2 + 2 = (2 : Nat) + 1 by norm_num, hG_nat 2]; norm_num
    rw [hG, show (2 : ℝ) / ((2 : Nat) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [show (2 / Real.pi) * 2 = 4 / Real.pi by ring, div_le_iff₀ hpi_pos]
    nlinarith
  · -- k = 3
    have hG : Real.Gamma (((3 : Nat) : ℝ) / 2 + 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((3 : Nat) : ℝ) / 2 + 2 = (3 : Nat) + 1 / 2 by norm_num, hG_half 3]
      norm_num [Finset.prod_range_succ]
    have h1 : ((15 / 8 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((3 : Nat) : ℝ)) ≤ (1.5 : ℝ) ^ 2 :=
      hrpow_le _ 1.5 (by positivity) (by norm_num) (by nlinarith)
    have hd : (2 / Real.pi) ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [hG]
    calc (2 / Real.pi) * ((15 / 8 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((3 : Nat) : ℝ))
        ≤ (2 / 3.14159) * (1.5 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 4
    have hG : Real.Gamma (((4 : Nat) : ℝ) / 2 + 2) = 6 := by
      rw [show ((4 : Nat) : ℝ) / 2 + 2 = (3 : Nat) + 1 by norm_num, hG_nat 3]; norm_num
    rw [hG]
    have h1 : (6 : ℝ) ^ ((2 : ℝ) / ((4 : Nat) : ℝ)) ≤ (1.6 : ℝ) ^ 2 :=
      hrpow_le _ 1.6 (by norm_num) (by norm_num) (by norm_num)
    have hd : (2 / Real.pi) ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    calc (2 / Real.pi) * (6 : ℝ) ^ ((2 : ℝ) / ((4 : Nat) : ℝ))
        ≤ (2 / 3.14159) * (1.6 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 5
    have hG : Real.Gamma (((5 : Nat) : ℝ) / 2 + 2) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((5 : Nat) : ℝ) / 2 + 2 = (4 : Nat) + 1 / 2 by norm_num, hG_half 4]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((105 / 16 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((5 : Nat) : ℝ)) ≤ (1.64 : ℝ) ^ 2 :=
      hrpow_le _ 1.64 (by positivity) (by norm_num) (by nlinarith)
    have hd : (2 / Real.pi) ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    calc (2 / Real.pi) * ((105 / 16 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((5 : Nat) : ℝ))
        ≤ (2 / 3.14159) * (1.64 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 6
    have hG : Real.Gamma (((6 : Nat) : ℝ) / 2 + 2) = 24 := by
      rw [show ((6 : Nat) : ℝ) / 2 + 2 = (4 : Nat) + 1 by norm_num, hG_nat 4]; norm_num
    rw [hG]
    have h1 : (24 : ℝ) ^ ((2 : ℝ) / ((6 : Nat) : ℝ)) ≤ (1.7 : ℝ) ^ 2 :=
      hrpow_le _ 1.7 (by norm_num) (by norm_num) (by norm_num)
    have hd : (2 / Real.pi) ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    calc (2 / Real.pi) * (24 : ℝ) ^ ((2 : ℝ) / ((6 : Nat) : ℝ))
        ≤ (2 / 3.14159) * (1.7 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 7
    have hG : Real.Gamma (((7 : Nat) : ℝ) / 2 + 2) = (945 / 32 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((7 : Nat) : ℝ) / 2 + 2 = (5 : Nat) + 1 / 2 by norm_num, hG_half 5]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((945 / 32 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((7 : Nat) : ℝ)) ≤ (1.77 : ℝ) ^ 2 :=
      hrpow_le _ 1.77 (by positivity) (by norm_num) (by
        have : (945 / 32 : ℝ) * Real.sqrt Real.pi ≤ (945 / 32 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (945 / 32 : ℝ) * 1.77246 ≤ (1.77 : ℝ) ^ 7 := by norm_num
        linarith)
    have hd : (2 / Real.pi) ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    calc (2 / Real.pi) * ((945 / 32 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((7 : Nat) : ℝ))
        ≤ (2 / 3.14159) * (1.77 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 8
    have hG : Real.Gamma (((8 : Nat) : ℝ) / 2 + 2) = 120 := by
      rw [show ((8 : Nat) : ℝ) / 2 + 2 = (5 : Nat) + 1 by norm_num, hG_nat 5]; norm_num
    rw [hG]
    have hC : (120 : ℝ) ^ ((2 : ℝ) / ((8 : Nat) : ℝ)) ≤ (3.309752 : ℝ) := by
      have : (120 : ℝ) ≤ (3.309752 : ℝ) ^ 4 := by norm_num
      have h1 := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / ((8 : Nat) : ℝ))
      rw [← Real.rpow_natCast (3.309752 : ℝ) 4, ← Real.rpow_mul (by norm_num),
          show ((4 : Nat) : ℝ) * ((2 : ℝ) / ((8 : Nat) : ℝ)) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hd : (2 / Real.pi) ≤ 2 / 3.141592 := by
      have := Real.pi_gt_d6
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    calc (2 / Real.pi) * (120 : ℝ) ^ ((2 : ℝ) / ((8 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 3.309752 := mul_le_mul hd hC (by positivity) (by norm_num)
      _ ≤ ((1451570 : ℝ) / 1000000) ^ 2 := by norm_num

/-- Blichfeldt (1914) squared Hermite bound for all `1 ≤ k ≤ 16`:
`(2 / π) * Γ(k/2 + 2)^(2/k) ≤ (1775928 / 1000000)^2`! -/
theorem blichfeldt_dim16_bound {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((1775928 : ℝ) / 1000000) ^ 2 := by
  by_cases hk8 : k ≤ 8
  · exact (blichfeldt_dim8_bound hk1 hk8).trans (by norm_num)
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hd : (2 / Real.pi) ≤ 2 / 3.141592 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi6.le
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 1.77246 := by
    have : Real.pi ≤ 1.77246 ^ 2 := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
  have hG_half : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity), ih]
      ring
  have hG_nat : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial
  have hrpow_odd : ∀ (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ k →
      g ^ ((2 : ℝ) / (k : ℝ)) ≤ C ^ 2 := by
    intro g C hg hC hle
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : g ^ ((2 : ℝ) / (k : ℝ)) ≤ (C ^ k) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC,
        show (k : ℝ) * ((2 : ℝ) / (k : ℝ)) = (2 : Nat) by field_simp; norm_num,
        Real.rpow_natCast] at h1
    exact h1
  have hrpow_even : ∀ (q : Nat) (hq : 2 * q = k) (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ q →
      g ^ ((2 : ℝ) / (k : ℝ)) ≤ C := by
    intro q hq g C hg hC hle
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h1 : g ^ ((2 : ℝ) / (k : ℝ)) ≤ (C ^ q) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq.symm
    rw [← Real.rpow_natCast C q, ← Real.rpow_mul hC,
        show (q : ℝ) * ((2 : ℝ) / (k : ℝ)) = 1 by rw [hk_eq]; field_simp,
        Real.rpow_one] at h1
    exact h1
  have hk9 : 9 ≤ k := by omega
  interval_cases k
  · -- k = 9
    have hG : Real.Gamma (((9 : Nat) : ℝ) / 2 + 2) = (10395 / 64 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((9 : Nat) : ℝ) / 2 + 2 = (6 : Nat) + 1 / 2 by norm_num, hG_half 6]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((10395 / 64 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((9 : Nat) : ℝ)) ≤ (1.877 : ℝ) ^ 2 :=
      hrpow_odd _ 1.877 (by positivity) (by norm_num) (by
        have : (10395 / 64 : ℝ) * Real.sqrt Real.pi ≤ (10395 / 64 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (10395 / 64 : ℝ) * 1.77246 ≤ (1.877 : ℝ) ^ 9 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((10395 / 64 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((9 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (1.877 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 10
    have hG : Real.Gamma (((10 : Nat) : ℝ) / 2 + 2) = 720 := by
      rw [show ((10 : Nat) : ℝ) / 2 + 2 = (6 : Nat) + 1 by norm_num, hG_nat 6]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (720 : ℝ) ^ ((2 : ℝ) / ((10 : Nat) : ℝ)) ≤ 3.727920 :=
      hrpow_even 5 rfl 720 3.727920 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (720 : ℝ) ^ ((2 : ℝ) / ((10 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 3.727920 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 11
    have hG : Real.Gamma (((11 : Nat) : ℝ) / 2 + 2) = (135135 / 128 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((11 : Nat) : ℝ) / 2 + 2 = (7 : Nat) + 1 / 2 by norm_num, hG_half 7]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((135135 / 128 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((11 : Nat) : ℝ)) ≤ (1.984 : ℝ) ^ 2 :=
      hrpow_odd _ 1.984 (by positivity) (by norm_num) (by
        have : (135135 / 128 : ℝ) * Real.sqrt Real.pi ≤ (135135 / 128 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (135135 / 128 : ℝ) * 1.77246 ≤ (1.984 : ℝ) ^ 11 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((135135 / 128 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((11 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (1.984 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 12
    have hG : Real.Gamma (((12 : Nat) : ℝ) / 2 + 2) = 5040 := by
      rw [show ((12 : Nat) : ℝ) / 2 + 2 = (7 : Nat) + 1 by norm_num, hG_nat 7]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (5040 : ℝ) ^ ((2 : ℝ) / ((12 : Nat) : ℝ)) ≤ 4.140681 :=
      hrpow_even 6 rfl 5040 4.140681 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (5040 : ℝ) ^ ((2 : ℝ) / ((12 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 4.140681 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 13
    have hG : Real.Gamma (((13 : Nat) : ℝ) / 2 + 2) = (2027025 / 256 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((13 : Nat) : ℝ) / 2 + 2 = (8 : Nat) + 1 / 2 by norm_num, hG_half 8]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((2027025 / 256 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((13 : Nat) : ℝ)) ≤ (2.085 : ℝ) ^ 2 :=
      hrpow_odd _ 2.085 (by positivity) (by norm_num) (by
        have : (2027025 / 256 : ℝ) * Real.sqrt Real.pi ≤ (2027025 / 256 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (2027025 / 256 : ℝ) * 1.77246 ≤ (2.085 : ℝ) ^ 13 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((2027025 / 256 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((13 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (2.085 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 14
    have hG : Real.Gamma (((14 : Nat) : ℝ) / 2 + 2) = 40320 := by
      rw [show ((14 : Nat) : ℝ) / 2 + 2 = (8 : Nat) + 1 by norm_num, hG_nat 8]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (40320 : ℝ) ^ ((2 : ℝ) / ((14 : Nat) : ℝ)) ≤ 4.549164 :=
      hrpow_even 7 rfl 40320 4.549164 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (40320 : ℝ) ^ ((2 : ℝ) / ((14 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 4.549164 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 15
    have hG : Real.Gamma (((15 : Nat) : ℝ) / 2 + 2) = (34459425 / 512 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((15 : Nat) : ℝ) / 2 + 2 = (9 : Nat) + 1 / 2 by norm_num, hG_half 9]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((34459425 / 512 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((15 : Nat) : ℝ)) ≤ (2.180 : ℝ) ^ 2 :=
      hrpow_odd _ 2.180 (by positivity) (by norm_num) (by
        have : (34459425 / 512 : ℝ) * Real.sqrt Real.pi ≤ (34459425 / 512 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (34459425 / 512 : ℝ) * 1.77246 ≤ (2.180 : ℝ) ^ 15 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((34459425 / 512 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((15 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (2.180 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num
  · -- k = 16
    have hG : Real.Gamma (((16 : Nat) : ℝ) / 2 + 2) = 362880 := by
      rw [show ((16 : Nat) : ℝ) / 2 + 2 = (9 : Nat) + 1 by norm_num, hG_nat 9]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (362880 : ℝ) ^ ((2 : ℝ) / ((16 : Nat) : ℝ)) ≤ 4.954164 :=
      hrpow_even 8 rfl 362880 4.954164 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (362880 : ℝ) ^ ((2 : ℝ) / ((16 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 4.954164 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1775928 : ℝ) / 1000000) ^ 2 := by norm_num

end HermiteSVP.Gen

end _mod_Submission_LLLMathGen3

section _mod_Submission_FPCholeskyMath

/-!
# Exact Error Analysis and Termination of Fixed-Point Cholesky LLL (`1 ≤ k ≤ 1024`)

Provides a completely general, pure-power-of-2 error analysis of fixed-point
Cholesky LLL with fractional scale `2^P` (`P = 64 * P_words`):

1. `gsR_eq_cholesky`: exact Cholesky identity
   `gsR B i j = (gramMat B i j : ℚ) - ∑ l < j, gsMuQ B j l * gsR B i l`.
2. `FPCholeskyInv`: static invariant on rows `0 .. i - 1`:
   - `|gsMuQ B a b| ≤ 500001 / 1000000`
   - `gsSqQ B a ≤ alpha * gsSqQ B (a + 1)` (for `alpha ≤ 7 / 5`)
   - `|(D a : ℚ) / 2^P - gsSqQ B a| ≤ 8^a / 2^P * gsSqQ B a`
   - `|(MU a b : ℚ) / 2^P - gsMuQ B a b| ≤ 4 * 8^b / 2^P`
3. `fp_cholesky_reduced_err`: proves a single Cholesky pass on a size-reduced row `i`
   preserves `|R_row[j]/2^P - gsR B i j| ≤ 8^j/2^P * gsSqQ B j` (`j < i`),
   `|MU_row[j]/2^P - gsMuQ B i j| ≤ 4 * 8^j/2^P` (`j < i`), and
   `|R_row[i]/2^P - gsSqQ B i| ≤ (7/10) * 8^i/2^P * gsSqQ B (i - 1)`.
4. `fp_cholesky_unreduced_err`: proves a single Cholesky pass on an unreduced row `i`
   (with `rowSqQ B i ≤ M1`) satisfies `|R_row[j]/2^P - gsR B i j| ≤ 16^j * S1 / 2^P * gsSqQ B j`
   and `|MU_row[j]/2^P - gsMuQ B i j| ≤ 2^(4*j + 3) * S1 / 2^P`.
5. `fp_size_reduce_correct`: proves 1-pass backward size-reduction (`j = i - 1 .. 0`)
   with `q = round(MU_row[j] / 2^P)` achieves exact `|gsMuQ B' i j| ≤ 500001 / 1000000` for all
   `j < i`, while bounding `|q| ≤ 2^(j + 2) * S1` and `|B'[i][c]|`.
6. `fp_lovasz_sound`: proves the integer fixed-point Lovasz test guarantees either
   exact Lovasz reduction `gsSqQ B (i - 1) ≤ alpha * gsSqQ B i` (preserving `FPCholeskyInv`
   to `i + 1`) or strict potential decrease `lllPhi B' * delta_den ≤ lllPhi B * delta_swap_num`.
7. `fp_lll_hermite_bound`: proves `squaredNorm (B 0) ≤ alpha^((k - 1) / 2) * |det B|^(2 / k)`.
-/

namespace HermiteSVP.FP

open scoped BigOperators
open HermiteSVP.Gen

/-- Exact Gram-Schmidt projection inner product `r_{i,j} = ⟨b_i, b_j^*⟩`. -/
noncomputable def gsR {k : Nat} (B : Fin k → Fin k → Int) (i j : Nat) (hi : i < k) (hj : j < k) : ℚ :=
  gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B j hj)

/-- Rational squared norm of row `i`. -/
def rowSqQ {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) : ℚ :=
  (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ)

theorem rowSqQ_eq_sum {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) :
    rowSqQ B i hi = ∑ r : Fin k, (B ⟨i, hi⟩ r : ℚ) ^ 2 := by
  simp [rowSqQ, gramMat, sq]

theorem gsR_self {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i : Nat} (hi : i < k) : gsR B i i hi hi = gsSqQ B i hi := by
  have hb := bStar_props B hdet
  unfold gsR gsSqQ
  have hrow : (fun r => (B ⟨i, hi⟩ r : ℚ)) =
      fun r => bStar B i hi r + ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B hi r
  rw [hrow]
  have hadd : gsDot (fun r => bStar B i hi r +
        ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r) (bStar B i hi) =
      gsDot (bStar B i hi) (bStar B i hi) +
        ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsDot (bStar B l.val (by omega)) (bStar B i hi) := by
    simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hadd]
  have hzero : ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsDot (bStar B l.val (by omega)) (bStar B i hi) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [gsDot_comm, (hb i hi).1 l.val l.isLt, mul_zero]
  rw [hzero, add_zero]

theorem gsR_eq_mu_mul_gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hi : i < k) (hj : j < k) (_hji : j < i) :
    gsR B i j hi hj = gsMuQ B i j hi hj * gsSqQ B j hj := by
  have hpos := (bStar_props B hdet j hj).2.1
  unfold gsMuQ gsR
  exact (div_mul_cancel₀ _ hpos.ne').symm

theorem gsR_eq_cholesky {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    gsR B i j hi hj = (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * gsR B i l.val hi (by omega) := by
  have hrow : (fun r => (B ⟨j, hj⟩ r : ℚ)) =
      fun r => bStar B j hj r + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B hj r
  have hgram : (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) =
      gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (fun r => (B ⟨j, hj⟩ r : ℚ)) := by
    simp [gramMat, gsDot]
  rw [hgram, hrow]
  have hsplit : gsDot (fun r => (B ⟨i, hi⟩ r : ℚ))
        (fun r => bStar B j hj r + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) =
      gsR B i j hi hj + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * gsR B i l.val hi (by omega) := by
    simp only [gsDot, gsR, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  linarith

/-- Cauchy-Schwarz: `(gsR B i j)^2 ≤ rowSqQ B i * gsSqQ B j`. -/
theorem gsR_sq_le_rowSqQ_mul_gsSqQ {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    (gsR B i j hi hj) ^ 2 ≤ rowSqQ B i hi * gsSqQ B j hj := by
  unfold gsR gsSqQ
  rw [rowSqQ_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun r => (B ⟨i, hi⟩ r : ℚ)) (g := fun r => bStar B j hj r)
  simpa [gsDot, sq] using hcs

/-- Floor division by `2^P` error: `0 ≤ x / 2^P - (x / 2^P_floor) < 1`. -/
theorem floor_div_pow2_err (x : Int) (P : Nat) :
    |(x : ℚ) / (2 : ℚ) ^ P - ((x / ((2 : Int) ^ P) : Int) : ℚ)| < 1 := by
  have hpos : (0 : Int) < 2 ^ P := by positivity
  have hdiv := Int.mul_ediv_add_emod x ((2 : Int) ^ P)
  have hmod_nn := Int.emod_nonneg x hpos.ne'
  have hmod_lt := Int.emod_lt_of_pos x hpos
  have hQ : (x : ℚ) = (2 : ℚ) ^ P * ((x / ((2 : Int) ^ P) : Int) : ℚ) + ((x % ((2 : Int) ^ P) : Int) : ℚ) := by
    exact_mod_cast hdiv.symm
  have hposQ : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hdiff : (x : ℚ) / (2 : ℚ) ^ P - ((x / ((2 : Int) ^ P) : Int) : ℚ) =
      ((x % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P := by
    rw [hQ]; field_simp [hposQ.ne']; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod_nn) hposQ.le), div_lt_one hposQ]
  exact_mod_cast hmod_lt

/-- Rounding division by `2^P`: `q = (x + 2^(P-1)) / 2^P` satisfies `|x / 2^P - q| ≤ 1/2`. -/
theorem round_div_pow2_err (x : Int) {P : Nat} (hP : 1 ≤ P) :
    let q := (x + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    |(x : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 := by
  intro q
  have hpos : (0 : Int) < 2 ^ P := by positivity
  have hposQ : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h2 : (2 : Int) ^ P = 2 * 2 ^ (P - 1) := by
    conv_lhs => rw [show P = (P - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hdiv := Int.mul_ediv_add_emod (x + (2 : Int) ^ (P - 1)) ((2 : Int) ^ P)
  have hmod_nn := Int.emod_nonneg (x + (2 : Int) ^ (P - 1)) hpos.ne'
  have hmod_lt := Int.emod_lt_of_pos (x + (2 : Int) ^ (P - 1)) hpos
  have hbound : |2 * (x - q * 2 ^ P)| ≤ 2 ^ P := by
    rw [abs_le]; constructor <;> nlinarith
  have hboundQ : |(2 : ℚ) * ((x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P)| ≤ (2 : ℚ) ^ P := by
    exact_mod_cast hbound
  have h1 : (x : ℚ) / (2 : ℚ) ^ P - (q : ℚ) = ((x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P) / (2 : ℚ) ^ P := by
    field_simp [hposQ.ne']
  rw [h1, abs_div, abs_of_pos hposQ, div_le_iff₀ hposQ]
  have h2q : 2 * |(x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P| ≤ (2 : ℚ) ^ P := by
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at hboundQ
  linarith

/-- Static Cholesky invariant on the already-reduced prefix `0 .. i - 1`. -/
structure FPCholeskyInv {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (i P : Nat) (alpha : ℚ) : Prop where
  hi : i ≤ k
  hdet : (Matrix.of B).det ≠ 0
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 1336 / 1000
  hP_big : (607 / 200 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ P
  hP_tight : (607 / 200 : ℚ) ^ k * 10000000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 500001 / 1000000
  hlov : ∀ a (ha : a + 1 < i), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤ 100 * ((607 / 200 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤ 152 * ((607 / 200 : ℚ) ^ b / (2 : ℚ) ^ P)

/-- Lower bound `1 ≤ alpha^j * gsSqQ B j` for any `j < i` under `FPCholeskyInv`. -/
theorem fp_gsSqQ_lower {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {j : Nat} (hj : j < i) :
    (1 : ℚ) ≤ alpha ^ j * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  have hchain : ∀ m (hm : m < i), gsSqQ B 0 (by omega) ≤ alpha ^ m * gsSqQ B m (by omega) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := inv.hlov m hm
      have ha_nn : (0 : ℚ) ≤ alpha ^ m := pow_nonneg (by linarith [inv.halpha_ge]) m
      calc gsSqQ B 0 (by omega) ≤ alpha ^ m * gsSqQ B m (by omega) := h1
        _ ≤ alpha ^ m * (alpha * gsSqQ B (m + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (m + 1) * gsSqQ B (m + 1) (by omega) := by rw [pow_succ]; ring
  have h0_ge1 : (1 : ℚ) ≤ gsSqQ B 0 (by omega) := by
    rw [gsSqQ_eq_bD_div B inv.hdet (by omega), bD_zero]
    have hpos : 0 < bD (gramMat B) 1 := bD_gram_pos B inv.hdet (by omega)
    have h1 : (1 : Int) ≤ bD (gramMat B) 1 := by omega
    simp only [Int.cast_one, div_one]; exact_mod_cast h1
  exact h0_ge1.trans (hchain j hj)

/-- Ratio bound `gsSqQ B l ≤ alpha^(j - l) * gsSqQ B j` for `l ≤ j < i`. -/
theorem fp_gsSqQ_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {l j : Nat} (hlj : l ≤ j) (hj : j < i) :
    gsSqQ B l (lt_of_le_of_lt hlj (lt_of_lt_of_le hj inv.hi)) ≤
      alpha ^ (j - l) * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := inv.hlov (l + d) (by omega)
    have ha_nn : (0 : ℚ) ≤ alpha ^ d := pow_nonneg (by linarith [inv.halpha_ge]) d
    calc gsSqQ B l (by omega) ≤ alpha ^ d * gsSqQ B (l + d) (by omega) := h1
      _ ≤ alpha ^ d * (alpha * gsSqQ B (l + d + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
      _ = alpha ^ (d + 1) * gsSqQ B (l + (d + 1)) (by omega) := by rw [pow_succ]; ring

/-- Positive diagonal guarantee: `(999/1000) * gsSqQ B a ≤ (D a : ℚ) / 2^P` and `0 < D a`. -/
theorem fp_D_pos {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {a : Nat} (ha : a < i) :
    (999 / 1000 : ℚ) * gsSqQ B a (lt_of_lt_of_le ha inv.hi) ≤ (D a : ℚ) / (2 : ℚ) ^ P ∧ 0 < D a := by
  have hik : i ≤ k := inv.hi
  have hgs_pos : 0 < gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1
  have hB : (607 / 200 : ℚ) ^ a ≤ (607 / 200 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : 100 * ((607 / 200 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have herr := (abs_le.mp (inv.hD_err a ha)).1
  have hlow : (999 / 1000 : ℚ) * gsSqQ B a (by omega) ≤ (D a : ℚ) / (2 : ℚ) ^ P := by
    nlinarith
  have hD_posQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_pos : (0 : ℚ) < (D a : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  exact ⟨hlow, by exact_mod_cast hD_pos⟩

/-- Quotient error lemma: if `|r_hat - r| ≤ eR * d`, `|d_hat - d| ≤ eD * d`, `|r / d| ≤ M`,
`(999/1000)*d ≤ d_hat`, and `mu_hat = floor(2^P * R_hat / D_hat) / 2^P`, then
`|mu_hat - r / d| ≤ (1000/999) * (eR + M * eD) + 1 / 2^P`. -/
theorem fp_quot_err {R_hat D_hat : Int} {r d eR eD M : ℚ} {P : Nat}
    (hd : 0 < d) (hD_low : (999 / 1000 : ℚ) * d ≤ (D_hat : ℚ) / (2 : ℚ) ^ P)
    (hR : |(R_hat : ℚ) / (2 : ℚ) ^ P - r| ≤ eR * d)
    (hD : |(D_hat : ℚ) / (2 : ℚ) ^ P - d| ≤ eD * d)
    (hM : |r / d| ≤ M) :
    let q : Int := (R_hat * (2 : Int) ^ P) / D_hat
    |(q : ℚ) / (2 : ℚ) ^ P - r / d| ≤ (1000 / 999 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := by
  intro q
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hD_posQ : (0 : ℚ) < (D_hat : ℚ) / (2 : ℚ) ^ P := by linarith
  have hD_pos_rat : (0 : ℚ) < (D_hat : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  have hD_pos : 0 < D_hat := by exact_mod_cast hD_pos_rat
  -- Integer floor division error: |(q : ℚ) - (R_hat * 2^P : ℚ) / D_hat| < 1
  have hfloor : |(q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ)| < 1 := by
    have hdiv := Int.mul_ediv_add_emod (R_hat * (2 : Int) ^ P) D_hat
    have hmod_nn := Int.emod_nonneg (R_hat * (2 : Int) ^ P) hD_pos.ne'
    have hmod_lt := Int.emod_lt_of_pos (R_hat * (2 : Int) ^ P) hD_pos
    have hQ : ((R_hat : ℚ) * (2 : ℚ) ^ P) = (D_hat : ℚ) * (q : ℚ) + ((R_hat * (2 : Int) ^ P % D_hat : Int) : ℚ) := by
      exact_mod_cast hdiv.symm
    have hdiff : (q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ) =
        -(((R_hat * (2 : Int) ^ P % D_hat : Int) : ℚ) / (D_hat : ℚ)) := by
      rw [hQ]; field_simp [hD_pos_rat.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod_nn) hD_pos_rat.le),
      div_lt_one hD_pos_rat]
    exact_mod_cast hmod_lt
  have hfl_div : |(q : ℚ) / (2 : ℚ) ^ P - ((R_hat : ℚ) / (2 : ℚ) ^ P) / ((D_hat : ℚ) / (2 : ℚ) ^ P)| ≤
      1 / (2 : ℚ) ^ P := by
    have heq : (q : ℚ) / (2 : ℚ) ^ P - ((R_hat : ℚ) / (2 : ℚ) ^ P) / ((D_hat : ℚ) / (2 : ℚ) ^ P) =
        ((q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ)) / (2 : ℚ) ^ P := by
      field_simp [hP_pos.ne', hD_pos_rat.ne']
    rw [heq, abs_div, abs_of_pos hP_pos]
    exact (div_le_div_iff_of_pos_right hP_pos).mpr hfloor.le
  -- Continuous quotient perturbation: |r_hat / d_hat - r / d| = |(r_hat - r) - (r/d)*(d_hat - d)| / d_hat
  let r_hat : ℚ := (R_hat : ℚ) / (2 : ℚ) ^ P
  let d_hat : ℚ := (D_hat : ℚ) / (2 : ℚ) ^ P
  have hcont : |r_hat / d_hat - r / d| ≤ (1000 / 999 : ℚ) * (eR + M * eD) := by
    have hdhat_pos : 0 < d_hat := hD_posQ
    have hid : r_hat / d_hat - r / d = ((r_hat - r) - (r / d) * (d_hat - d)) / d_hat := by
      field_simp [hd.ne', hdhat_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hD_posQ, div_le_iff₀ hD_posQ]
    have hnum : |(r_hat - r) - (r / d) * (d_hat - d)| ≤ (eR + M * eD) * d := by
      calc |(r_hat - r) - (r / d) * (d_hat - d)|
          ≤ |r_hat - r| + |(r / d) * (d_hat - d)| := abs_sub _ _
        _ = |r_hat - r| + |r / d| * |d_hat - d| := by rw [abs_mul]
        _ ≤ eR * d + M * (eD * d) := add_le_add hR (mul_le_mul hM hD (abs_nonneg _) (le_trans (abs_nonneg _) hM))
        _ = (eR + M * eD) * d := by ring
    have henn : 0 ≤ eR + M * eD := by
      have heR : 0 ≤ eR := by nlinarith [abs_nonneg (r_hat - r)]
      have heD : 0 ≤ eD := by nlinarith [abs_nonneg (d_hat - d)]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
      positivity
    calc |(r_hat - r) - (r / d) * (d_hat - d)|
        ≤ (eR + M * eD) * d := hnum
      _ = (1000 / 999 : ℚ) * (eR + M * eD) * ((999 / 1000 : ℚ) * d) := by ring
      _ ≤ (1000 / 999 : ℚ) * (eR + M * eD) * d_hat :=
          mul_le_mul_of_nonneg_left hD_low (by positivity)
  calc |(q : ℚ) / (2 : ℚ) ^ P - r / d|
      = |((q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat) + (r_hat / d_hat - r / d)| := by congr 1; ring
    _ ≤ |(q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat| + |r_hat / d_hat - r / d| := abs_add_le _ _
    _ ≤ 1 / (2 : ℚ) ^ P + (1000 / 999 : ℚ) * (eR + M * eD) := add_le_add hfl_div hcont
    _ = (1000 / 999 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := add_comm _ _

/-- Key geometric contraction for base `B = 4`, `C_D = 100`, `C_MU = 152`, `alpha ≤ 1336 / 1000`:
`∑_{l < j} (15794/125) * 4^l * alpha^(j - l) + j * alpha^j ≤ 100 * 4^j` for all `j ≥ 1`. -/
theorem fp_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 1336 / 1000) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 100 * (607 / 200 : ℚ) ^ j := by
  intro j hj
  have hterm : ∀ l ∈ Finset.range j,
      (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (j - l) ≤
        (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * (1336 / 1000 : ℚ) ^ (j - l) := fun l _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h1 := Finset.sum_le_sum hterm
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (1336 / 1000 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hgeom : ∑ l ∈ Finset.range j, (607 / 200 : ℚ) ^ l * (1336 / 1000 : ℚ) ^ (j - l) =
      (1336 / 1699 : ℚ) * ((607 / 200 : ℚ) ^ j - (1336 / 1000 : ℚ) ^ j) := by
    clear hj h1 h2 hterm
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (607 / 200 : ℚ) ^ l * (1336 / 1000 : ℚ) ^ (m + 1 - l) =
          (1336 / 1000 : ℚ) * ∑ l ∈ Finset.range m, (607 / 200 : ℚ) ^ l * (1336 / 1000 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]
      ring
  have hlin : (j : ℚ) * (1336 / 3035 : ℚ) ^ j ≤ 1 / 2 := by
    clear h1 h2 hterm hgeom
    induction j with
    | zero => simp
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have ihm := ih (by omega)
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hstep : ((m + 1 : Nat) : ℚ) ≤ 2 * (m : ℚ) := by
          rw [Nat.cast_add, Nat.cast_one]; linarith
        rw [pow_succ]
        calc ((m + 1 : Nat) : ℚ) * ((1336 / 3035 : ℚ) ^ m * (1336 / 3035))
            ≤ (2 * (m : ℚ)) * ((1336 / 3035 : ℚ) ^ m * (1336 / 3035)) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = (2 * (1336 / 3035 : ℚ)) * ((m : ℚ) * (1336 / 3035 : ℚ) ^ m) := by ring
          _ ≤ (2 * (1336 / 3035 : ℚ)) * (1 / 2) := mul_le_mul_of_nonneg_left ihm (by norm_num)
          _ ≤ 1 / 2 := by norm_num
  have hsum_eq : ∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * (1336 / 1000 : ℚ) ^ (j - l) =
      (15794 / 125 : ℚ) * ((1336 / 1699 : ℚ) * ((607 / 200 : ℚ) ^ j - (1336 / 1000 : ℚ) ^ j)) := by
    rw [← hgeom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hpow_nn : (0 : ℚ) ≤ (1336 / 1000 : ℚ) ^ j := by positivity
  have hB_nn : (0 : ℚ) ≤ (607 / 200 : ℚ) ^ j := by positivity
  have hrel : (1336 / 1000 : ℚ) ^ j = (1336 / 3035 : ℚ) ^ j * (607 / 200 : ℚ) ^ j := by
    rw [← mul_pow]; norm_num
  have hK : (0 : ℚ) ≤ (15794 / 125 : ℚ) * (1336 / 1699) := by norm_num
  have hpow40 : (0 : ℚ) ≤ (1336 / 3035 : ℚ) ^ j := by positivity
  have hbr : (15794 / 125 : ℚ) * (1336 / 1699) +
      ((j : ℚ) - (15794 / 125 : ℚ) * (1336 / 1699)) * (1336 / 3035 : ℚ) ^ j ≤ 100 := by
    have h1' : ((j : ℚ) - (15794 / 125 : ℚ) * (1336 / 1699)) * (1336 / 3035 : ℚ) ^ j ≤
        (j : ℚ) * (1336 / 3035 : ℚ) ^ j :=
      mul_le_mul_of_nonneg_right (by linarith) hpow40
    have hKp : 0 ≤ (15794 / 125 : ℚ) * (1336 / 1699) := hK
    nlinarith [h1', hlin, hKp]
  have hexp : (15794 / 125 : ℚ) * ((1336 / 1699 : ℚ) * ((607 / 200 : ℚ) ^ j - (1336 / 1000 : ℚ) ^ j)) +
      (j : ℚ) * (1336 / 1000 : ℚ) ^ j ≤ 100 * (607 / 200 : ℚ) ^ j := by
    rw [hrel]
    have heq : (15794 / 125 : ℚ) * ((1336 / 1699 : ℚ) * ((607 / 200 : ℚ) ^ j - (1336 / 3035 : ℚ) ^ j * (607 / 200 : ℚ) ^ j)) +
        (j : ℚ) * ((1336 / 3035 : ℚ) ^ j * (607 / 200 : ℚ) ^ j) =
      ((15794 / 125 : ℚ) * (1336 / 1699) +
        ((j : ℚ) - (15794 / 125 : ℚ) * (1336 / 1699)) * (1336 / 3035 : ℚ) ^ j) * (607 / 200 : ℚ) ^ j := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hbr hB_nn
  linarith [h1, h2, hsum_eq, hexp]



/-- Pure Hermite factor theorem for `(alpha)`-LLL reduced bases (arbitrary `k ≥ 1`, any rational `alpha ≥ 1`). -/
theorem fp_lll_hermite_sq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k) {alpha : ℚ} (halpha : 1 ≤ alpha)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)) :
    (gsSqQ B 0 (by omega) : ℝ) ^ k ≤
      ((alpha : ℝ) ^ (k * (k - 1) / 2)) * (((Matrix.of B).det : ℝ) ^ 2) := by
  have hchain : ∀ j (hj : j < k), gsSqQ B 0 (by omega) ≤ alpha ^ j * gsSqQ B j hj := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlov j hj
      have ha_nn : (0 : ℚ) ≤ alpha ^ j := pow_nonneg (by linarith) j
      calc gsSqQ B 0 (by omega) ≤ alpha ^ j * gsSqQ B j (by omega) := h1
        _ ≤ alpha ^ j * (alpha * gsSqQ B (j + 1) hj) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (j + 1) * gsSqQ B (j + 1) hj := by rw [pow_succ]; ring
  have hprodQ : (gsSqQ B 0 (by omega)) ^ k ≤
      (∏ j : Fin k, alpha ^ j.val) * (∏ j : Fin k, gsSqQ B j.val j.isLt) := by
    rw [← Finset.prod_mul_distrib]
    have h0nn : 0 ≤ gsSqQ B 0 (by omega) := (bStar_props B hdet 0 (by omega)).2.1.le
    have hstep : ∀ m (hm : m ≤ k), (gsSqQ B 0 (by omega)) ^ m ≤
        ∏ j ∈ Finset.range m, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [pow_succ, Finset.prod_range_succ]
        simp only [show m < k by omega, dite_true]
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1 := by
          refine Finset.prod_nonneg fun x _ => ?_
          by_cases hx : x < k
          · simp only [hx, dite_true]
            exact mul_nonneg (pow_nonneg (by linarith) x) (bStar_props B hdet x hx).2.1.le
          · simp [hx]
        exact mul_le_mul (ih (by omega)) (hchain m (by omega)) h0nn hprod_nn
    have hfin := hstep k le_rfl
    have hprod_eq : (∏ j ∈ Finset.range k, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1) =
        ∏ j : Fin k, (alpha ^ j.val * gsSqQ B j.val j.isLt) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => if hj : j < k then alpha ^ j * gsSqQ B j hj else 1) k]
      exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rwa [hprod_eq] at hfin
  have hsum_idx : ∑ j : Fin k, j.val = k * (k - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) k]
    exact Finset.sum_range_id k
  have halpha_prod : ∏ j : Fin k, alpha ^ j.val = alpha ^ (k * (k - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum_idx]
  have hgs_prod : ∏ j : Fin k, gsSqQ B j.val j.isLt = (((Matrix.of B).det : ℚ) ^ 2) := by
    have hbd := bD_eq_prod_gsSqQ B hdet (le_refl k)
    have hself := bD_self (gramMat B)
    have hgram_det : (gramMat B).det = (Matrix.of B).det ^ 2 := by
      unfold gramMat
      have hmul : Matrix.of (fun i j : Fin k => ∑ r : Fin k, B i r * B j r) =
          (Matrix.of B) * (Matrix.of B).transpose := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmul, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hself, hgram_det] at hbd
    have hfin : ∏ j : Fin k, gsSqQ B j.val j.isLt =
        ∏ j : Fin k, gsSqQ B j.val (by omega) := rfl
    rw [← hbd]; push_cast; rfl
  rw [halpha_prod, hgs_prod] at hprodQ
  have hR := Rat.cast_le (K := ℝ).mpr hprodQ
  simpa using hR

-- =====================================================================
-- 2. Fixed-point Cholesky row error bounds (reduced & unreduced rows)
-- =====================================================================

/-- Exact single-term product error:
`|floor(MU * R / 2^P) / 2^P - mu * r| ≤ |MU/2^P - mu| * |r| + |MU/2^P| * |R/2^P - r| + 1/2^P`. -/
theorem fp_prod_term_err (MU R : Int) (mu r : ℚ) (P : Nat) :
    let prod_shift : Int := (MU * R) / ((2 : Int) ^ P)
    |(prod_shift : ℚ) / (2 : ℚ) ^ P - mu * r| ≤
      |(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
        |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r| + 1 / (2 : ℚ) ^ P := by
  intro prod_shift
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hfl := floor_div_pow2_err (MU * R) P
  have hfl_div : |(prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P)| ≤
      1 / (2 : ℚ) ^ P := by
    have heq : (prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) =
        -(((MU * R : Int) : ℚ) / (2 : ℚ) ^ P - (prod_shift : ℚ)) / (2 : ℚ) ^ P := by
      push_cast; field_simp [hP_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hP_pos]
    exact (div_le_div_iff_of_pos_right hP_pos).mpr hfl.le
  have hbilin : |((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r| ≤
      |(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
        |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r| := by
    have hid : ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r =
        ((MU : ℚ) / (2 : ℚ) ^ P - mu) * r + ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P - r) := by ring
    rw [hid]
    calc _ ≤ |((MU : ℚ) / (2 : ℚ) ^ P - mu) * r| + |((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P - r)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  calc |(prod_shift : ℚ) / (2 : ℚ) ^ P - mu * r|
      = |((prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P)) +
          (((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / (2 : ℚ) ^ P + (|(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
          |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r|) := add_le_add hfl_div hbilin
    _ = _ := by ring

/-- Fixed-point Cholesky row error for a SIZE-REDUCED row `i` (`∀ l < i, |gsMuQ B i l| ≤ 501/1000`):
proves `|R_row[j]/2^P - gsR B i j| ≤ 100 * (13/4)^j / 2^P * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 152 * (13/4)^j / 2^P` for all `j < i`, AND
`|R_row[i]/2^P - gsSqQ B i| ≤ (1 / alpha) * (100 * ((13/4)^i / 2^P)) * gsSqQ B (i - 1)` when `1 ≤ i`. -/
theorem fp_cholesky_reduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 500001 / 1000000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 152 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 152 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
            simpa using hR_def 0 (Nat.zero_le i)
          have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
          positivity
        · have hj1 : 1 ≤ j := by omega
          have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
              ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_def j (by omega)]
            push_cast
            rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
              Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
            congr 1; refine Finset.sum_congr rfl fun l _ => by simp [hj]
          have hch : gsR B i j hi (by omega) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
              ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) :=
            gsR_eq_cholesky B hi (by omega)
          have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
              ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          rw [hsub]
          have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
              ∑ l : Fin j, ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                  (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := Finset.sum_le_sum fun l _ => by
                have hlj : l.val < j := l.isLt
                rw [abs_sub_comm]
                have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                  (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
                have hM_err := inv.hMU_err j l.val hj hlj
                have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                  have hmu_jl := inv.hmu j l.val hj hlj
                  have hB : (607 / 200 : ℚ) ^ l.val ≤ (607 / 200 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hsm : 152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
                  rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega), abs_mul,
                    abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
                  exact mul_le_mul_of_nonneg_right ((hmu_i l.val (by omega)).trans (by norm_num)) (bStar_props B inv.hdet l.val (by omega)).2.1.le
                have hRl := (ih l.val hlj (by omega)).1
                have hrat := fp_gsSqQ_ratio inv hlj.le hj
                have hlow := fp_gsSqQ_lower inv hj
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsR B i l.val hi (by omega)| ≤
                    (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                  have : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
                  rw [this]
                  calc _ ≤ ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                    ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (show 0 ≤ alpha by linarith [inv.halpha_ge]) (show alpha ≤ 1336 / 1000 by linarith [inv.halpha_le]) j hj1
          have hfact : ∑ l : Fin j, ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              ((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hfinal : ((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              (100 * (607 / 200 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le
          have hring : (100 * (607 / 200 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
          exact hsum_le.trans (hfinal.trans_eq hring)
      refine ⟨hR_err, ?_⟩
      -- Deduce MU_row j error via fp_quot_err
      have hD_pos := (fp_D_pos inv hj).1
      have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ 501 / 1000 := by
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
        exact (hmu_i j hj).trans (by norm_num)
      have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
      rw [hMU_def j hj]
      have hBge1 : (1 : ℚ) ≤ (607 / 200 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hstep : (1000 / 999 : ℚ) * (100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) +
          501 / 1000 * (100 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P))) +
          1 / (2 : ℚ) ^ P ≤ 152 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        have h1P : 1 / (2 : ℚ) ^ P ≤ (607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P := (div_le_div_iff_of_pos_right hP_pos).mpr hBge1
        have hBP : 0 ≤ (607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
        linarith
      exact hq.trans hstep
  refine ⟨hpref, ?_⟩
  intro hi1
  -- Diagonal entry j = i: bound error relative to (1 / alpha) * gsSqQ B (i - 1) (no wasted alpha factor!)
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl]
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; refine Finset.sum_congr rfl fun l _ => by simp
  have hch : gsSqQ B i hi = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) := by
    rw [← gsR_self B inv.hdet hi]
    exact gsR_eq_cholesky B hi hi
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ∑ l : Fin i, (1 / alpha) * (((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    calc _ ≤ ∑ l : Fin i, |gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
          (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
        have hli : l.val < i := l.isLt
        rw [abs_sub_comm]
        have hpt := fp_prod_term_err (MU_row l.val) (R_row l.val)
          (gsMuQ B i l.val hi (by omega)) (gsR B i l.val hi (by omega)) P
        have hM_err := (hpref l.val hli).2
        have hM_abs : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
          have hmu_il := hmu_i l.val hli
          have hB : (607 / 200 : ℚ) ^ l.val ≤ (607 / 200 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsm : 152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith
        have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
          rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hli, abs_mul,
            abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
          exact mul_le_mul_of_nonneg_right ((hmu_i l.val hli).trans (by norm_num))
            (bStar_props B inv.hdet l.val (by omega)).2.1.le
        have hRl := (hpref l.val hli).1
        have hrat0 := fp_gsSqQ_ratio inv (show l.val ≤ i - 1 by omega) (by omega : i - 1 < i)
        have hrat : gsSqQ B l.val (by omega) ≤ (1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1 - l.val) = (1 / alpha) * alpha ^ (i - l.val) := by
            rw [show i - l.val = (i - 1 - l.val) + 1 by omega, pow_succ]
            field_simp [halpha_pos.ne']
          rwa [ha_eq] at hrat0
        have hlow0 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ (1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1) = (1 / alpha) * alpha ^ i := by
            conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
            field_simp [halpha_pos.ne']
          rwa [ha_eq] at hlow0
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsR B i l.val hi (by omega)| ≤
            (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            (1 / alpha) * (((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
          have : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (100 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
          rw [this]
          calc _ ≤ ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                ((1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * ((1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : (1 / alpha) * (((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) +
            (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) =
            (1 / alpha) * (((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (show 0 ≤ alpha by linarith [inv.halpha_ge]) (show alpha ≤ 1336 / 1000 by linarith [inv.halpha_le]) i hi1
  have hfact : ∑ l : Fin i, (1 / alpha) * (((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) =
      (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (607 / 200 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := hsum_le
    _ ≤ (1 / alpha) * ((100 * (607 / 200 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le)
          (by positivity)
    _ = (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := by ring

/-- Soundness of the fixed-point Lovasz test (`delta_den * (R_row i + mu2_d) < delta_num * D (i-1)`):
guarantees either exact potential drop (`< delta_swap`) or exact Lovasz condition (`≥ delta_pass`)
AND exact static diagonal error `|R_row i / 2^P - gsSqQ B i| ≤ 100 * (13/4)^i / 2^P * gsSqQ B i`! -/
theorem fp_lovasz_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 500001 / 1000000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega))
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      152 * ((607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000 - (500001 / 1000000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ 100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hBi : (607 / 200 : ℚ) ^ i ≤ (607 / 200 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBim1 : (607 / 200 : ℚ) ^ (i - 1) ≤ (607 / 200 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : 100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
    have : (1 : ℚ) ≤ 100 * (607 / 200 : ℚ) ^ i := by
      have : (1 : ℚ) ≤ (607 / 200 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      linarith
    have hdiv : 1 / (2 : ℚ) ^ P ≤ (100 * (607 / 200 : ℚ) ^ i) / (2 : ℚ) ^ P :=
      (div_le_div_iff_of_pos_right hP_pos).mpr this
    linarith [show (100 * (607 / 200 : ℚ) ^ i) / (2 : ℚ) ^ P = 100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P) by ring]
  have hlow_im1 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (607 / 200 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 607 / 200) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr ha_pow) hgs_im1.le
      _ ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
          have : (607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
            have : (0 : ℚ) ≤ (607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P := by positivity
            linarith [heps]
          exact mul_le_mul_of_nonneg_right this hgs_im1.le
  -- Bound |mu2_d / 2^P - mu^2 * d_{i-1}| <= (8/1000000) * d_{i-1}
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 1000000 := by
    have : 152 * ((607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
      have h1 : (607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      linarith [heps]
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 1000000 := by
    have hp := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hp
    rw [← ht1_def, ← sq] at hp
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| *
        |gsMuQ B i (i - 1) hi (by omega)| ≤ (4 / 1000000 : ℚ) * (500001 / 1000000) :=
      mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by positivity)
    have h2 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| *
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ (502 / 1000 : ℚ) * (4 / 1000000) :=
      mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 3 / 10 := by
    have hsq : |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ (500001 / 1000000 : ℚ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| +
        |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| := by
      have h := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2)
        ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      rwa [sub_add_cancel] at h
    linarith
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
      (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : 100 * ((607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
      have h1 : (607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      linarith [heps]
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)| ≤
      (8 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hp := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2) (gsSqQ B (i - 1) (by omega)) P
    dsimp only at hp
    rw [← hmu2d_def, abs_of_pos hgs_im1] at hp
    have h1 := mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have h2 := mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have h1a : 1 / alpha ≤ 1 := (div_le_one halpha_pos).mpr inv.halpha_ge
    have hprod : (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) ≤ 1 / 1000000 := by
      calc (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P))
          ≤ 1 * (1 / 1000000 : ℚ) := mul_le_mul h1a heps (by positivity) (by norm_num)
        _ = 1 / 1000000 := one_mul _
    exact hRi_err.trans (mul_le_mul_of_nonneg_right hprod hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 :=
    (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hpos_del : (0 : ℚ) ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
    have : (0 : ℚ) < 1 / alpha := by positivity
    linarith [halpha_def]
  have h1 := abs_le.mp hRi_sm
  have h2 := abs_le.mp hmu2d_err
  have h3 := abs_le.mp hD_sm
  constructor
  · intro hlt
    have hltQ : ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) <
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) < (delta_num : ℚ) * (D (i - 1) : ℚ) := by
        exact_mod_cast hlt
      have hz2 := (div_lt_div_iff_of_pos_right hP_pos).mpr hz
      have hz3 := (div_lt_div_iff_of_pos_right hdenQ).mpr hz2
      have hL : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      have hR : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      linarith
    have hD_ub : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) +
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have hm := mul_le_mul_of_nonneg_left (show (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤
        gsSqQ B (i - 1) (by omega) + (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by linarith [h3.2]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    linarith
  · intro hge
    have hgeQ : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_num : ℚ) * (D (i - 1) : ℚ) ≤ (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) := by
        exact_mod_cast hge
      have hz2 := (div_le_div_iff_of_pos_right hP_pos).mpr hz
      have hz3 := (div_le_div_iff_of_pos_right hdenQ).mpr hz2
      have hL : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      have hR : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      linarith
    have hD_lb : ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hm := mul_le_mul_of_nonneg_left (show gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P by linarith [h3.1]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    have hlov_exact : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      linarith
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (500001 / 1000000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hmu_sq_d := mul_le_mul_of_nonneg_right hmu_sq hgs_im1.le
    have halp_d := mul_le_mul_of_nonneg_right halpha_def hgs_im1.le
    have hratio : (1 / alpha) * gsSqQ B (i - 1) (by omega) ≤ gsSqQ B i hi := by linarith
    have hlov_out : gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi := by
      have h := mul_le_mul_of_nonneg_left hratio halpha_pos.le
      rw [← mul_assoc, mul_one_div_cancel halpha_pos.ne', one_mul] at h
      exact h
    refine ⟨hlov_out, ?_⟩
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ (1 / alpha) * (100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P)) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (by positivity)
      _ = 100 * ((607 / 200 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := by
          field_simp [halpha_pos.ne']


/-- Pure-`ℚ` Cauchy-Schwarz bound on `|gsR B i l|` and `|gsMuQ B i l|` using `alpha ≤ 7/5 < (6/5)^2`. -/
theorem fp_gsR_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ S1 * (289 / 250 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ S1 * (289 / 250 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (bStar_props B inv.hdet l (by omega)).2.1
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := fp_gsSqQ_lower inv hl
  have halp_sq : alpha ≤ (289 / 250 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((289 / 250 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((289 / 250 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((289 / 250 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1_le : (1 : ℚ) ≤ ((289 / 250 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) :=
    hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ (S1 * (289 / 250 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * ((((289 / 250 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = (S1 * (289 / 250 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ S1 * (289 / 250 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ S1 * (289 / 250 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hl, mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs


private theorem mul_pow_le_of_le_half (r : ℚ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∀ j : Nat, 1 ≤ j → (j : ℚ) * r ^ j ≤ r := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have ihk := ih (by omega)
      have hrpow_nn : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
      have hratio : r ≤ ((k + 1 : Nat) : ℚ) / ((k + 2 : Nat) : ℚ) := by
        have hge : (1 / 2 : ℚ) ≤ ((k + 1 : Nat) : ℚ) / ((k + 2 : Nat) : ℚ) := by
          rw [le_div_iff₀ (by positivity)]; push_cast; linarith
        exact hr.trans hge
      have hstep : ((k + 2 : Nat) : ℚ) * r ≤ ((k + 1 : Nat) : ℚ) := by
        have hmul := mul_le_mul_of_nonneg_right hratio (by positivity : (0 : ℚ) ≤ ((k + 2 : Nat) : ℚ))
        have hne : ((k + 2 : Nat) : ℚ) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hne] at hmul
        push_cast at hmul ⊢
        linarith
      rw [pow_succ]
      calc ((k + 2 : Nat) : ℚ) * (r ^ (k + 1) * r) =
            (((k + 2 : Nat) : ℚ) * r) * r ^ (k + 1) := by ring
        _ ≤ ((k + 1 : Nat) : ℚ) * r ^ (k + 1) := mul_le_mul_of_nonneg_right hstep hrpow_nn
        _ ≤ r := ihk

/-- Geometric sum contraction for unreduced Cholesky error with effective base `2177/600`:
`∑_{l<j} 403 * (2177/600)^l * alpha^(j - l) + j * alpha^j ≤ 500 * (2177/600)^j`. -/
theorem fp_unred_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 7 / 5) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 500 * (175423 / 50000 : ℚ) ^ j := by
  intro j hj
  have h1 : ∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * alpha ^ (j - l) ≤
      ∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (j - l) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (7 / 5 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hsum_eq : (∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (j - l)) =
      403 * ∑ l ∈ Finset.range j, (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (j - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hgeom : ∑ l ∈ Finset.range j, (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (j - l) =
      (70000 / 105423 : ℚ) * ((175423 / 50000 : ℚ) ^ j - (7 / 5 : ℚ) ^ j) := by
    clear h1 h2 hsum_eq hj
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (m + 1 - l) =
          (7 / 5 : ℚ) * ∑ l ∈ Finset.range m, (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring
  have hlin : (j : ℚ) * (7 / 5 : ℚ) ^ j ≤ (2 / 5 : ℚ) * (175423 / 50000 : ℚ) ^ j := by
    have hr0 : (0 : ℚ) ≤ 70000 / 175423 := by norm_num
    have hr : (70000 / 175423 : ℚ) ≤ 1 / 2 := by norm_num
    have hjpow := mul_pow_le_of_le_half (70000 / 175423 : ℚ) hr0 hr j hj
    have hpow : (7 / 5 : ℚ) ^ j = (70000 / 175423 : ℚ) ^ j * (175423 / 50000 : ℚ) ^ j := by
      have hbase : (7 / 5 : ℚ) = (70000 / 175423 : ℚ) * (175423 / 50000 : ℚ) := by norm_num
      rw [hbase, mul_pow]
    have hUnn : (0 : ℚ) ≤ (175423 / 50000 : ℚ) ^ j := by positivity
    rw [hpow, ← mul_assoc]
    have hcoef : (70000 / 175423 : ℚ) ≤ 2 / 5 := by norm_num
    calc ((j : ℚ) * (70000 / 175423 : ℚ) ^ j) * (175423 / 50000 : ℚ) ^ j
        ≤ (70000 / 175423 : ℚ) * (175423 / 50000 : ℚ) ^ j := mul_le_mul_of_nonneg_right hjpow hUnn
      _ ≤ (2 / 5 : ℚ) * (175423 / 50000 : ℚ) ^ j := mul_le_mul_of_nonneg_right hcoef hUnn
  have h3 : 403 * ((70000 / 105423 : ℚ) * ((175423 / 50000 : ℚ) ^ j - (7 / 5 : ℚ) ^ j)) +
      (2 / 5 : ℚ) * (175423 / 50000 : ℚ) ^ j ≤ 500 * (175423 / 50000 : ℚ) ^ j := by
    have h75_nn : (0 : ℚ) ≤ (7 / 5 : ℚ) ^ j := by positivity
    have hU_nn : (0 : ℚ) ≤ (175423 / 50000 : ℚ) ^ j := by positivity
    have hcoef : 403 * (70000 / 105423 : ℚ) + (2 / 5 : ℚ) ≤ 500 := by norm_num
    nlinarith
  calc (∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j
      ≤ (∑ l ∈ Finset.range j, (403 : ℚ) * (175423 / 50000 : ℚ) ^ l * (7 / 5 : ℚ) ^ (j - l)) +
        (j : ℚ) * (7 / 5 : ℚ) ^ j := add_le_add h1 h2
    _ = 403 * ((70000 / 105423 : ℚ) * ((175423 / 50000 : ℚ) ^ j - (7 / 5 : ℚ) ^ j)) +
        (j : ℚ) * (7 / 5 : ℚ) ^ j := by rw [hsum_eq, hgeom]
    _ ≤ 500 * (175423 / 50000 : ℚ) ^ j := by linarith [hlin, h3]

/-- Fixed-point Cholesky pass on an UNREDUCED row `i` (`rowSqQ B i ≤ S1^2`, `1 ≤ S1`):
proves `|R_row[j]/2^P - gsR B i j| ≤ (10^j * S1 / 2^P) * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 4 * ((2177/600)^j * S1 / 2^P)` for all `j < i`. -/
theorem fp_cholesky_unreduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        500 * ((175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        603 * ((175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        500 * ((175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
          simpa using hR_def 0 hj
        have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
        exact mul_nonneg (by positivity) hgs_j.le
      · have hj1 : 1 ≤ j := by omega
        have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
            ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_def j hj]
          push_cast
          rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
            Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
        have hch : gsR B i j hi (by omega) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
            ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) :=
          gsR_eq_cholesky B hi (by omega)
        have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
            ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        rw [hsub]
        have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
            ∑ l : Fin j, ((403 * (175423 / 50000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := Finset.sum_le_sum fun l _ => by
              have hlj : l.val < j := l.isLt
              rw [abs_sub_comm]
              have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
              have hM_err := inv.hMU_err j l.val hj hlj
              have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                have hmu_jl := inv.hmu j l.val hj hlj
                have h8 : (607 / 200 : ℚ) ^ l.val ≤ (607 / 200 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hsm : 152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                  rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                    |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                    |gsMuQ B j l.val (by omega) (by omega)| := by
                  have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                    (gsMuQ B j l.val (by omega) (by omega))
                  rwa [sub_add_cancel] at h
                linarith
              have hr_abs := (fp_gsR_abs_le inv hi hS1 hrow (by omega : l.val < i)).1
              have hRl := (ih l.val hlj (by omega)).1
              have hrat := fp_gsSqQ_ratio inv hlj.le hj
              have hlow := fp_gsSqQ_lower inv hj
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsR B i l.val hi (by omega)| ≤
                  (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (289 / 250 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (251 : ℚ) * (((175423 / 50000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) := by
                refine (mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)).trans_eq ?_
                ring
              have h86 : (607 / 200 : ℚ) ^ l.val * (289 / 250 : ℚ) ^ l.val = (175423 / 50000 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have ht12 : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (289 / 250 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (251 : ℚ) * (((175423 / 50000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  ((403 * (175423 / 50000 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                have heq : (152 * ((607 / 200 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (289 / 250 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (251 : ℚ) * (((175423 / 50000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    ((403 * (175423 / 50000 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      gsSqQ B l.val (by omega) := by
                  rw [← h86]; ring
                rw [heq]
                calc _ ≤ ((403 * (175423 / 50000 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                have h1s : (1 : ℚ) ≤ alpha ^ j * gsSqQ B j (by omega) * S1 := by
                  calc (1 : ℚ) = 1 * 1 := by ring
                    _ ≤ (alpha ^ j * gsSqQ B j (by omega)) * S1 := mul_le_mul hlow hS1 (by norm_num) (by linarith)
                calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                  _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega) * S1) :=
                      mul_le_mul_of_nonneg_left h1s (by positivity)
                  _ = _ := by ring
              have hcomb : ((403 * (175423 / 50000 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                  ((403 * (175423 / 50000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 7 / 5) j hj1
        have hfact : ∑ l : Fin j, ((403 * (175423 / 50000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
            ((∑ l ∈ Finset.range j, (403 * (175423 / 50000 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          rw [Fin.sum_univ_eq_sum_range (fun l => ((403 * (175423 / 50000 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, (403 * (175423 / 50000 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := hsum_le
          _ ≤ 500 * ((175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1_pos.le
              refine (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hmul) hgs_j.le).trans_eq ?_
              ring
    refine ⟨hR_err, ?_⟩
    have hD_pos := (fp_D_pos inv hj).1
    have hmu_le := (fp_gsR_abs_le inv hi hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1 * (289 / 250 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
      exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    rw [hMU_def j hj]
    have h86 : (289 / 250 : ℚ) ^ j * (607 / 200 : ℚ) ^ j ≤ (175423 / 50000 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hprod_le : S1 * (289 / 250 : ℚ) ^ j * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ (175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have heq : S1 * (289 / 250 : ℚ) ^ j * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) =
          ((289 / 250 : ℚ) ^ j * (607 / 200 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P := by ring
      rw [heq]
      exact (div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right h86 hS1_pos.le)
    have h1P : 1 / (2 : ℚ) ^ P ≤ (175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have h10ge1 : (1 : ℚ) ≤ (175423 / 50000 : ℚ) ^ j * S1 := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ (175423 / 50000 : ℚ) ^ j * S1 := mul_le_mul (one_le_pow₀ (by norm_num)) hS1 (by norm_num) (by positivity)
      exact (div_le_div_iff_of_pos_right hP_pos).mpr h10ge1
    have hbase_nn : (0 : ℚ) ≤ (175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hq, hprod_le, h1P]

-- =====================================================================
-- 4. Row-update Gram-Schmidt identities & 1-pass backward size-reduction
-- =====================================================================

/-- Updating row `i` by subtracting `q * row j` (`j < i`) does not alter `bStar` on rows `l < i`. -/
theorem bStar_rowUpdate_lt {k : Nat} (B : Fin k → Fin k → Int) {i j l : Nat}
    (hji : j < i) (hik : i < k) (hli : l < i) (q : Int) :
    bStar (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) l (by omega) = bStar B l (by omega) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    funext r
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    have hne : (⟨l, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [rowUpdate, hne, ite_false]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have htl : t.val < l := t.isLt
    have heq := ih t.val htl (by omega)
    simp only [heq]

/-- Exact effect of `rowUpdate B i j q` (`j < i`) on `gsMuQ B i l` for all `l < i`. -/
theorem gsMuQ_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j l : Nat} (hji : j < i) (hik : i < k) (hli : l < i) (q : Int) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    gsMuQ B' i l hik (by omega) =
      if j < l then gsMuQ B i l hik (by omega)
      else if l = j then gsMuQ B i j hik (by omega) - (q : ℚ)
      else gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega) := by
  intro B'
  have hb_eq : bStar B' l (by omega) = bStar B l (by omega) := bStar_rowUpdate_lt B hji hik hli q
  have hgs_pos : 0 < gsSqQ B l (by omega) := (bStar_props B hdet l (by omega)).2.1
  have hrow_i : (fun r => (B' ⟨i, hik⟩ r : ℚ)) =
      fun r => (B ⟨i, hik⟩ r : ℚ) - (q : ℚ) * (B ⟨j, by omega⟩ r : ℚ) := by
    funext r; simp [B', rowUpdate]
  have hnum : gsDot (fun r => (B' ⟨i, hik⟩ r : ℚ)) (bStar B' l (by omega)) =
      gsDot (fun r => (B ⟨i, hik⟩ r : ℚ)) (bStar B l (by omega)) -
        (q : ℚ) * gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) := by
    rw [hb_eq, hrow_i, gsDot_sub_left, gsDot_smul_left]
  unfold gsMuQ
  rw [hnum, hb_eq, sub_div, mul_div_assoc]
  by_cases hjl : j < l
  · simp only [hjl, ite_true]
    have hzero : gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) = 0 := by
      have hrowj : (fun r => (B ⟨j, by omega⟩ r : ℚ)) =
          fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r := by
        funext r; exact row_eq_bStar_sum B (by omega) r
      rw [hrowj]
      have hadd : gsDot (fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r) (bStar B l (by omega)) =
          gsDot (bStar B j (by omega)) (bStar B l (by omega)) +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) *
              gsDot (bStar B t.val (by omega)) (bStar B l (by omega)) := by
        simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hadd, gsDot_comm, (bStar_props B hdet l (by omega)).1 j hjl, zero_add]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [gsDot_comm, (bStar_props B hdet l (by omega)).1 t.val (by omega), mul_zero]
    rw [hzero, zero_div, mul_zero, sub_zero]
  · simp only [hjl, ite_false]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true]
      have hself : gsDot (fun r => (B ⟨l, by omega⟩ r : ℚ)) (bStar B l (by omega)) =
          gsDot (bStar B l (by omega)) (bStar B l (by omega)) := gsR_self B hdet (by omega)
      unfold gsSqQ at hgs_pos
      rw [hself, div_self hgs_pos.ne', mul_one]
    · simp only [hlj, ite_false]

/-- Exact Gram-Schmidt orthogonal decomposition of `rowSqQ`:
`rowSqQ B a = gsSqQ B a + ∑_{l < a} (gsMuQ B a l)^2 * gsSqQ B l`. -/
theorem rowSqQ_eq_gsSqQ_add_sum {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a : Nat} (ha : a < k) :
    rowSqQ B a ha = gsSqQ B a ha +
      ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) := by
  have hb := bStar_props B hdet
  have hrow : (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      fun r => bStar B a ha r + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B ha r
  have hsq : rowSqQ B a ha = gsDot (fun r => (B ⟨a, ha⟩ r : ℚ)) (fun r => (B ⟨a, ha⟩ r : ℚ)) := by
    simp [rowSqQ, gramMat, gsDot]
  rw [hsq]
  conv_lhs => arg 1; rw [hrow]
  have hsplit : gsDot (fun r => bStar B a ha r +
        ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r)
      (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      gsR B a a ha ha + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * gsR B a l.val ha (by omega) := by
    simp only [gsDot, gsR, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, gsR_self B hdet ha]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gsR_eq_mu_mul_gsSqQ B hdet ha (by omega) l.isLt]; ring

/-- Any size-reduced row `a` has `rowSqQ B a ≤ (1 + a) * M_sq` whenever `∀ l < k, gsSqQ B l ≤ M_sq`. -/
theorem rowSqQ_reduced_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a : Nat} (ha : a < k) {M_sq : ℚ} (_hM_nn : 0 ≤ M_sq)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq)
    (hmu_a : ∀ l (hl : l < a), |gsMuQ B a l ha (by omega)| ≤ 500001 / 1000000) :
    rowSqQ B a ha ≤ (1 + (a : ℚ)) * M_sq := by
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet ha]
  have hterm : ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin a, M_sq := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hmu_sq : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ 1 := by
      have h1 : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ (500001 / 1000000 : ℚ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmu_a l.val l.isLt) 2
      linarith
    have hgl_nn : 0 ≤ gsSqQ B l.val (by omega) := (bStar_props B hdet l.val (by omega)).2.1.le
    calc (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega)
        ≤ 1 * gsSqQ B l.val (by omega) := mul_le_mul_of_nonneg_right hmu_sq hgl_nn
      _ = gsSqQ B l.val (by omega) := one_mul _
      _ ≤ M_sq := hgs_le l.val (by omega)
  have hsum_const : ∑ _l : Fin a, M_sq = (a : ℚ) * M_sq := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_le := hgs_le a ha
  linarith

/-- Entry bound from `rowSqQ`: `rowSqQ B a ≤ S1^2` implies `∀ c, |(B a c : ℚ)| ≤ S1`. -/
theorem entry_abs_le_of_rowSqQ {k : Nat} (B : Fin k → Fin k → Int) {a : Nat} (ha : a < k)
    {S1 : ℚ} (hS1 : 0 ≤ S1) (hrow : rowSqQ B a ha ≤ S1 ^ 2) (c : Fin k) :
    |(B ⟨a, ha⟩ c : ℚ)| ≤ S1 := by
  have hsq : (B ⟨a, ha⟩ c : ℚ) ^ 2 ≤ rowSqQ B a ha := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (fun r _ => sq_nonneg (B ⟨a, ha⟩ r : ℚ)) (Finset.mem_univ c)
  have h := sq_le_sq.mp (hsq.trans hrow)
  rwa [abs_of_nonneg hS1] at h

/-- Pure functional specification of 1-pass backward size-reduction (`j = rem - 1` down to `0`). -/
def fpSizeReduceLoop {k : Nat} (MU : Nat → Nat → Int) (i P : Nat) (hi : i < k) :
    Nat → (Fin k → Fin k → Int) × (Nat → Int) → (Fin k → Fin k → Int) × (Nat → Int)
  | 0, st => st
  | j + 1, (B_cur, MU_cur) =>
    if hj : j < i then
      let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
      let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
      let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
      fpSizeReduceLoop MU i P hi j (B_next, MU_next)
    else (B_cur, MU_cur)

/-- Complete soundness and intermediate-width guarantee for 1-pass backward size-reduction:
under `1000000000 * (2177/600)^k * S1 ≤ 2^P`, proves:
1. Same row lattice, preserved determinant, all rows `< i` unchanged, all `gsSqQ` unchanged.
2. Every quotient `|q_j| ≤ 3 * (48/25)^i * S1` and every intermediate entry `|B_cur[i][c]| ≤ 6 * (48/25)^i * S1^2`.
3. Final reduced row satisfies `∀ l < i, |gsMuQ B_fin i l| ≤ 500001 / 1000000`. -/
theorem fp_size_reduce_correct {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) (hP1 : 1 ≤ P) {S1 : ℚ} (hS1 : 1 ≤ S1)
    (hP_unred : 1000000000 * (175423 / 50000 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a ≤ i), rowSqQ B a (by omega) ≤ S1 ^ 2)
    (MU_row : Nat → Int)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l hi (by omega)| ≤
        603 * ((175423 / 50000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P)) :
    let res := fpSizeReduceLoop MU i P hi i (B, MU_row)
    SameRowLat res.1 B ∧
    (Matrix.of res.1).det = (Matrix.of B).det ∧
    (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
    (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 500001 / 1000000) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (289 / 250 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (289 / 250 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (289 / 250 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (289 / 250 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (289 / 250 : ℚ) ^ i := mul_le_mul hS1 h65 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  -- Inductive loop invariant parameterized by remaining index `rem` (`0 ≤ rem ≤ i`), with `m = i - rem` steps done.
  have hloop : ∀ rem (hrem : rem ≤ i) (B_cur : Fin k → Fin k → Int) (MU_cur : Nat → Int),
      SameRowLat B_cur B →
      (Matrix.of B_cur).det = (Matrix.of B).det →
      (∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B ⟨a, by omega⟩) →
      (∀ t (ht1 : rem ≤ t) (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 500001 / 1000000) →
      (∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤ (1501 / 1000 : ℚ) ^ (i - rem) * U0) →
      (∀ l (hl : l < rem),
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
          603 * ((175423 / 50000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
            (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) →
      let res := fpSizeReduceLoop MU i P hi rem (B_cur, MU_cur)
      SameRowLat res.1 B ∧
      (Matrix.of res.1).det = (Matrix.of B).det ∧
      (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
      (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 500001 / 1000000) := by
    intro rem
    induction rem with
    | zero =>
      intro _ B_cur MU_cur hlat hdet_cur hpref hred _ _
      exact ⟨hlat, hdet_cur, hpref, fun l hl => hred l (Nat.zero_le l) hl⟩
    | succ j ih =>
      intro hj1 B_cur MU_cur hlat hdet_cur hpref hred hmag herr
      have hji : j < i := by omega
      have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [hdet_cur]; exact inv.hdet
      -- All rows < i in B_cur equal B, so gsMuQ B_cur j l = gsMuQ B j l for l < j < i!
      have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B j l (by omega) (by omega) := by
        have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B t (by omega) := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t iht =>
            intro ht
            funext r
            conv_lhs => rw [bStar]
            conv_rhs => rw [bStar]
            dsimp only
            have hr := congrFun (hpref t ht) r
            rw [hr]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            have hu := iht u.val u.isLt (by omega)
            have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B ⟨t, by omega⟩ c : ℚ) := by
              funext c; rw [congrFun (hpref t ht) c]
            simp only [hu, hru]
        intro l hl
        unfold gsMuQ
        rw [hb_same l (by omega)]
        have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B ⟨j, by omega⟩ r : ℚ) := by
          funext r; rw [congrFun (hpref j hji) r]
        rw [hrj]
      let m : Nat := i - (j + 1)
      have hm_eq : i - j = m + 1 := by omega
      -- Step 1: Show error in MU_cur j is <= 1 / 1000
      have herr_j_small : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega)| ≤ 1 / 1000000 := by
        have hej := herr j (by omega)
        have h85_le : (1501 / 1000 : ℚ) ^ m - 1 ≤ (1501 / 1000 : ℚ) ^ m := by linarith
        have hm_j : (1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ j ≤ (607 / 200 : ℚ) ^ (i - 1) := by
          calc (1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ j
              ≤ (607 / 200 : ℚ) ^ m * (607 / 200 : ℚ) ^ j :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
            _ = (607 / 200 : ℚ) ^ (m + j) := (pow_add (607 / 200 : ℚ) m j).symm
            _ = (607 / 200 : ℚ) ^ (i - 1) := by rw [show m + j = i - 1 by omega]
        have h8i : (607 / 200 : ℚ) ^ (i - 1) * (289 / 250 : ℚ) ^ i ≤ (200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i := by
          have h8split : (607 / 200 : ℚ) ^ i = (607 / 200 : ℚ) * (607 / 200 : ℚ) ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [pow_succ]; ring
          have h48 : (607 / 200 : ℚ) ^ i * (289 / 250 : ℚ) ^ i ≤ (175423 / 50000 : ℚ) ^ i := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
          rw [h8split] at h48; linarith
        have hterm2 : (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
            (300 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          have hnn : (0 : ℚ) ≤ U0 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P) := by positivity
          calc (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P)
              = (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * (U0 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
            _ ≤ (152000 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ m * (U0 * ((607 / 200 : ℚ) ^ j / (2 : ℚ) ^ P)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hnn
            _ = (152000 / 501 : ℚ) * U0 * ((1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ j) / (2 : ℚ) ^ P := by ring
            _ ≤ (152000 / 501 : ℚ) * (3 * S1 * (289 / 250 : ℚ) ^ i) * (607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 152000 / 501)
                exact mul_le_mul h1 hm_j (by positivity) (by positivity)
            _ = (456000 / 501 : ℚ) * S1 * ((607 / 200 : ℚ) ^ (i - 1) * (289 / 250 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
            _ ≤ (456000 / 501 : ℚ) * S1 * ((200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                exact mul_le_mul_of_nonneg_left h8i (by positivity)
            _ ≤ (300 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
                have hcoef : (456000 / 501 : ℚ) * (200 / 607) ≤ 300 := by norm_num
                have hnn2 : (0 : ℚ) ≤ ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by positivity
                calc (456000 / 501 : ℚ) * S1 * ((200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i) / (2 : ℚ) ^ P
                    = ((456000 / 501 : ℚ) * (200 / 607)) * (((175423 / 50000 : ℚ) ^ i * S1) / (2 : ℚ) ^ P) := by ring
                  _ ≤ 300 * (((175423 / 50000 : ℚ) ^ i * S1) / (2 : ℚ) ^ P) := mul_le_mul_of_nonneg_right hcoef hnn2
        have h10_j : (175423 / 50000 : ℚ) ^ j ≤ (175423 / 50000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h10_i : (175423 / 50000 : ℚ) ^ i ≤ (175423 / 50000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hterm1 : 603 * ((175423 / 50000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) ≤ 603 * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right h10_j (by linarith)
        have hbig : 903 * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
          rw [mul_div_assoc', div_le_iff₀ hP_pos]
          have h10s : (175423 / 50000 : ℚ) ^ i * S1 ≤ (175423 / 50000 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10_i (by linarith)
          have h1 : (903 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1) ≤
              (1000 : ℚ) * ((175423 / 50000 : ℚ) ^ k * S1) := by
            exact mul_le_mul (by norm_num) h10s (by positivity) (by positivity)
          have hP' : 1000000000 * ((175423 / 50000 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ P := by
            rw [← mul_assoc]; exact hP_unred
          calc (903 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1)
              ≤ (1000 : ℚ) * ((175423 / 50000 : ℚ) ^ k * S1) := h1
            _ = (1000000000 * ((175423 / 50000 : ℚ) ^ k * S1)) / 1000000 := by ring
            _ ≤ (2 : ℚ) ^ P / 1000000 := div_le_div_of_nonneg_right hP' (by norm_num)
            _ = (1 / 1000000) * (2 : ℚ) ^ P := by ring
        have h10nn : 0 ≤ (175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
        linarith [hej, hterm1, hterm2, hbig]
      let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
      let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
      let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
      -- Rounding bound |q - gsMuQ B_cur i j| <= 500001 / 1000000
      have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
        round_div_pow2_err (MU_cur j) hP1
      have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 500001 / 1000000 := by
        have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
          ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
        have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
            ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
        rw [heq] at htri
        rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
        linarith
      have hq_abs : |(q : ℚ)| ≤ (1501 / 1000 : ℚ) ^ m * U0 := by
        have hmag_j := hmag j (by omega)
        have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
          have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
          rwa [sub_add_cancel, abs_sub_comm] at h
        linarith
      have hstep_eq : fpSizeReduceLoop MU i P hi (j + 1) (B_cur, MU_cur) =
          fpSizeReduceLoop MU i P hi j (B_next, MU_next) := by
        simp only [fpSizeReduceLoop, hji, dite_true, q, B_next, MU_next]
      rw [hstep_eq]
      apply ih (by omega) B_next MU_next
      · exact sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm hlat
      · rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, hdet_cur]
      · intro a ha
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r
        simp only [B_next, rowUpdate, hne, ite_false]
        exact congrFun (hpref a ha) r
      · intro t ht1 ht2
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q
        dsimp only at hmu_u
        rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq
          simp only [lt_irrefl, ite_false, ite_true]
          exact hq_diff
      · intro l hl
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u
        rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| := by
          calc _ ≤ |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ) * gsMuQ B j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * (500001 / 1000000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (1501 / 1000 : ℚ) ^ (i - j) * U0 = (1501 / 1000 : ℚ) * ((1501 / 1000 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (1501 / 1000 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      · intro l hl
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u
        rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)) := by
          push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := herr l (by omega)
        have hmu_err := inv.hMU_err j l hji hl
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)| ≤
            ((1501 / 1000 : ℚ) ^ m * U0) * (152 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((1501 / 1000 : ℚ) ^ m * U0) * (152 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
  -- Instantiate loop at rem = i
  apply hloop i le_rfl B MU_row (sameRowLat_refl B) rfl (fun _ _ => rfl)
  · intro t ht1 ht2; omega
  · intro l hl
    rw [Nat.sub_self, pow_zero, one_mul]
    have hmu_le := (fp_gsR_abs_le inv hi hS1 (hrows_S1 i le_rfl) hl).2
    have h65 : (289 / 250 : ℚ) ^ l ≤ (289 / 250 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : S1 * (289 / 250 : ℚ) ^ l ≤ S1 * (289 / 250 : ℚ) ^ i := mul_le_mul_of_nonneg_left h65 (by linarith)
    dsimp only [U0]; linarith
  · intro l hl
    rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
    exact hMU_init l hl

-- =====================================================================
-- 5. Swap potential drop & monotone max(gsSqQ) bridge
-- =====================================================================

/-- Bridges the rational fixed-point Lovász swap condition directly to the Bareiss integer
condition required by `lll_swap_decreases_phi` and `gsSqQ_rowSwap_adj_le`. -/
theorem fp_swap_cond_to_bD {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i d_num d_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < d_den)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (d_num : Int) * bD (gramMat B) i ^ 2 -
        (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 := by
  have hd_i : (0 : ℚ) < bD (gramMat B) i := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_im1 : (0 : ℚ) < bD (gramMat B) (i - 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hdenQ : (0 : ℚ) < (d_den : ℚ) := by exact_mod_cast hden
  have hgs_i : gsSqQ B i hik = (bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) :=
    gsSqQ_eq_bD_div B hdet hik
  have hgs_im1 : gsSqQ B (i - 1) (by omega) = (bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) := by
    have h := gsSqQ_eq_bD_div B hdet (j := i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at h
  have hmu_eq : gsMuQ B i (i - 1) hik (by omega) =
      (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ) := by
    have h := minorB_eq_bD_mul_gsMuQ B hdet (t := i) (j := i - 1) (by omega) hik (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact (eq_div_iff hd_i.ne').mpr (by linarith)
  rw [hgs_i, hgs_im1, hmu_eq] at hlt
  have hpos_mul : (0 : ℚ) < (d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ) := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt hpos_mul
  have hL : ((bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) +
      ((minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ)) ^ 2 *
        ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ))) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_den : ℚ) * ((bD (gramMat B) (i + 1) : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) +
        (d_den : ℚ) * (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  have hR : ((d_num : ℚ) / (d_den : ℚ)) * ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ)) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_num : ℚ) * (bD (gramMat B) i : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  rw [hL, hR] at hmul
  have hQ : ((d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) : ℚ) <
      ((d_num : Int) * bD (gramMat B) i ^ 2 - (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- Direct corollary: under the fixed-point Lovász swap condition, `lllPhi` drops by `< d_num / d_den`
AND `max_t gsSqQ B t` is non-increasing. -/
theorem fp_swap_decreases_phi_and_preserves_max {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {i d_num d_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < d_den) (hdel_le : d_num ≤ d_den)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * lllPhi (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) <
      (d_num : Int) * lllPhi (gramMat B) ∧
    ∀ t (ht : t < k), gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht ≤
      max (gsSqQ B (i - 1) (by omega)) (gsSqQ B t ht) := by
  have hfail := fp_swap_cond_to_bD B hdet hi hik hden hlt
  exact ⟨lll_swap_decreases_phi B hdet hi hik hden hfail,
    fun t ht => gsSqQ_rowSwap_adj_le B hdet hi hik hden hdel_le hfail ht⟩

/-- Stepwise invariant for 1-pass backward size-reduction (directly reusable by RV64IM loop proof). -/
structure FPSizeRedInv {k : Nat} (B0 B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (MU_cur : Nat → Int) (i rem P : Nat) (hi : i < k) (S1 : ℚ) : Prop where
  hrem : rem ≤ i
  hlat : SameRowLat B_cur B0
  hdet : (Matrix.of B_cur).det = (Matrix.of B0).det
  hpref : ∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B0 ⟨a, by omega⟩
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 500001 / 1000000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (1501 / 1000 : ℚ) ^ (i - rem) * (S1 * (289 / 250 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      603 * ((175423 / 50000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * (S1 * (289 / 250 : ℚ) ^ i + 2) * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)
  hbnd : ∀ c : Fin k, |(B_cur ⟨i, hi⟩ c : ℚ)| ≤
    S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * (S1 * (289 / 250 : ℚ) ^ i + 2) * S1

/-- Single backward size-reduction step (`rem = j + 1 → j`), proving exact bit-width bounds on `q`,
`MU_cur`, and `B_cur[i][c]` alongside preservation of `FPSizeRedInv`. -/
theorem fp_size_reduce_step {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P : Nat} {alpha S1 : ℚ}
    (inv : FPCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 1000000000 * (175423 / 50000 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInv B0 B_cur MU MU_cur i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (433789 / 250000 : ℚ) ^ i * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (433789 / 250000 : ℚ) ^ i * S1) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (433789 / 250000 : ℚ) ^ i * S1 ^ 2) ∧
    FPSizeRedInv B0 B_next MU MU_next i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (289 / 250 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (289 / 250 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (289 / 250 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (289 / 250 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (289 / 250 : ℚ) ^ i := mul_le_mul hS1 h65 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht
        funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (sri.hpref t ht) r]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := iht u.val u.isLt (by omega)
        have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
          funext c; rw [congrFun (sri.hpref t ht) c]
        simp only [hu, hru]
    intro l hl
    unfold gsMuQ
    rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have hm_eq : i - j = m + 1 := by omega
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000000 := by
    intro l hl
    have hel := sri.herr l hl
    have h85_le : (1501 / 1000 : ℚ) ^ m - 1 ≤ (1501 / 1000 : ℚ) ^ m := by linarith
    have hm_l : (1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ l ≤ (607 / 200 : ℚ) ^ (i - 1) := by
      calc (1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ l
          ≤ (607 / 200 : ℚ) ^ m * (607 / 200 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (607 / 200 : ℚ) ^ (m + l) := (pow_add (607 / 200 : ℚ) m l).symm
        _ ≤ (607 / 200 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h8i : (607 / 200 : ℚ) ^ (i - 1) * (289 / 250 : ℚ) ^ i ≤ (200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i := by
      have h8split : (607 / 200 : ℚ) ^ i = (607 / 200 : ℚ) * (607 / 200 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h48 : (607 / 200 : ℚ) ^ i * (289 / 250 : ℚ) ^ i ≤ (175423 / 50000 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [h8split] at h48; linarith
    have hterm2 : (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        (300 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * (U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (152000 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ m * (U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hnn
        _ = (152000 / 501 : ℚ) * U0 * ((1501 / 1000 : ℚ) ^ m * (607 / 200 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (152000 / 501 : ℚ) * (3 * S1 * (289 / 250 : ℚ) ^ i) * (607 / 200 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 152000 / 501)
            exact mul_le_mul h1 hm_l (by positivity) (by positivity)
        _ = (456000 / 501 : ℚ) * S1 * ((607 / 200 : ℚ) ^ (i - 1) * (289 / 250 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ (456000 / 501 : ℚ) * S1 * ((200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            exact mul_le_mul_of_nonneg_left h8i (by positivity)
        _ ≤ (300 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
            have hcoef : (456000 / 501 : ℚ) * (200 / 607) ≤ 300 := by norm_num
            have hnn2 : (0 : ℚ) ≤ ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by positivity
            calc (456000 / 501 : ℚ) * S1 * ((200 / 607 : ℚ) * (175423 / 50000 : ℚ) ^ i) / (2 : ℚ) ^ P
                = ((456000 / 501 : ℚ) * (200 / 607)) * (((175423 / 50000 : ℚ) ^ i * S1) / (2 : ℚ) ^ P) := by ring
              _ ≤ 300 * (((175423 / 50000 : ℚ) ^ i * S1) / (2 : ℚ) ^ P) := mul_le_mul_of_nonneg_right hcoef hnn2
    have h10_l : (175423 / 50000 : ℚ) ^ l ≤ (175423 / 50000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h10_i : (175423 / 50000 : ℚ) ^ i ≤ (175423 / 50000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 603 * ((175423 / 50000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 603 * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right h10_l (by linarith)
    have hbig : 903 * ((175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h10s : (175423 / 50000 : ℚ) ^ i * S1 ≤ (175423 / 50000 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10_i (by linarith)
      have h1 : (903 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1) ≤
          (1000 : ℚ) * ((175423 / 50000 : ℚ) ^ k * S1) := by
        exact mul_le_mul (by norm_num) h10s (by positivity) (by positivity)
      have hP' : 1000000000 * ((175423 / 50000 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ P := by
        rw [← mul_assoc]; exact hP_unred
      calc (903 : ℚ) * ((175423 / 50000 : ℚ) ^ i * S1)
          ≤ (1000 : ℚ) * ((175423 / 50000 : ℚ) ^ k * S1) := h1
        _ = (1000000000 * ((175423 / 50000 : ℚ) ^ k * S1)) / 1000000 := by ring
        _ ≤ (2 : ℚ) ^ P / 1000000 := div_le_div_of_nonneg_right hP' (by norm_num)
        _ = (1 / 1000000) * (2 : ℚ) ^ P := by ring
    have h10nn : 0 ≤ (175423 / 50000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hel, hterm1, hterm2, hbig]
  intro q B_next MU_next
  have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
    round_div_pow2_err (MU_cur j) hP1
  have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 500001 / 1000000 := by
    have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
    have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
    rw [heq] at htri
    rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
    linarith [herr_small j (by omega)]
  have hq_abs : |(q : ℚ)| ≤ (1501 / 1000 : ℚ) ^ m * U0 := by
    have hmag_j := sri.hmag j (by omega)
    have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
      have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rwa [sub_add_cancel, abs_sub_comm] at h
    linarith
  have hpow48 : (1501 / 1000 : ℚ) ^ m * U0 ≤ 3 * (433789 / 250000 : ℚ) ^ i * S1 := by
    have hm_le_i : (1501 / 1000 : ℚ) ^ m ≤ (1501 / 1000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (1501 / 1000 : ℚ) ^ i * (289 / 250 : ℚ) ^ i = (433789 / 250000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (1501 / 1000 : ℚ) ^ m * U0
        ≤ (1501 / 1000 : ℚ) ^ i * (3 * S1 * (289 / 250 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((1501 / 1000 : ℚ) ^ i * (289 / 250 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (433789 / 250000 : ℚ) ^ i * S1 := by rw [hprod]
  have hpow48_succ : (1501 / 1000 : ℚ) ^ (m + 1) * U0 ≤ 3 * (433789 / 250000 : ℚ) ^ i * S1 := by
    have hm1_le_i : (1501 / 1000 : ℚ) ^ (m + 1) ≤ (1501 / 1000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (1501 / 1000 : ℚ) ^ i * (289 / 250 : ℚ) ^ i = (433789 / 250000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (1501 / 1000 : ℚ) ^ (m + 1) * U0
        ≤ (1501 / 1000 : ℚ) ^ i * (3 * S1 * (289 / 250 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((1501 / 1000 : ℚ) ^ i * (289 / 250 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (433789 / 250000 : ℚ) ^ i * S1 := by rw [hprod]
  have hb_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤
      S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
    intro c
    have hBc : (B_next ⟨i, hi⟩ c : ℚ) = (B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ) := by
      have hBj := congrFun (sri.hpref j hji) c
      simp only [B_next, rowUpdate, ite_true, hBj]; push_cast; rfl
    rw [hBc]
    have hBj_abs : |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ S1 :=
      entry_abs_le_of_rowSqQ B0 (by omega) (by linarith) (hrows_S1 j hji) c
    have htri : |(B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| ≤
        |(B_cur ⟨i, hi⟩ c : ℚ)| + |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| := by
      calc _ ≤ _ + |(q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| := abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hqm : |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * S1 :=
      mul_le_mul hq_abs hBj_abs (abs_nonneg _) (by positivity)
    have htele : S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * S1 + ((1501 / 1000 : ℚ) ^ m * U0) * S1 =
        S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
      rw [hm_eq, pow_succ]; ring
    linarith [htri, sri.hbnd c, hqm, htele]
  refine ⟨hq_abs.trans hpow48, ?_, ?_, ?_⟩
  · intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    have hml := sri.hmag l hl
    linarith [herr_small l hl, hpow48]
  · intro c
    have hc := hb_next_bnd c
    rw [hm_eq] at hc
    have h1 : (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ (3000 / 501 : ℚ) * (433789 / 250000 : ℚ) ^ i * S1 ^ 2 := by
      have hsub_le : (1501 / 1000 : ℚ) ^ (m + 1) - 1 ≤ (1501 / 1000 : ℚ) ^ (m + 1) := by linarith
      calc (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (1000 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (1000 / 501 : ℚ) * (3 * (433789 / 250000 : ℚ) ^ i * S1) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow48_succ (by norm_num)) (by linarith)
        _ = (3000 / 501 : ℚ) * (433789 / 250000 : ℚ) ^ i * S1 ^ 2 := by ring
    have hS1_le : S1 ≤ (433789 / 250000 : ℚ) ^ i * S1 ^ 2 := by
      have h48ge1 : (1 : ℚ) ≤ (433789 / 250000 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have hsq : S1 ≤ S1 ^ 2 := by nlinarith
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ (433789 / 250000 : ℚ) ^ i * S1 ^ 2 := mul_le_mul h48ge1 hsq (by linarith) (by positivity)
    have hX_nn : (0 : ℚ) ≤ (433789 / 250000 : ℚ) ^ i * S1 ^ 2 := by positivity
    linarith [hc, h1, hS1_le, hX_nn]
  · exact
    { hrem := by omega
      hlat := sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm sri.hlat
      hdet := by rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, sri.hdet]
      hpref := fun a ha => by
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r
        simp only [B_next, rowUpdate, hne, ite_false]; exact congrFun (sri.hpref a ha) r
      hred := fun t ht1 ht2 => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q
        dsimp only at hmu_u; rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact sri.hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq; simp only [lt_irrefl, ite_false, ite_true]; exact hq_diff
      hmag := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := sri.hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * (500001 / 1000000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (1501 / 1000 : ℚ) ^ (i - j) * U0 = (1501 / 1000 : ℚ) * ((1501 / 1000 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (1501 / 1000 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      herr := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by
          push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := sri.herr l (by omega)
        have hmu_err := inv.hMU_err j l hji hl
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
            ((1501 / 1000 : ℚ) ^ m * U0) * (152 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((1501 / 1000 : ℚ) ^ m * U0) * (152 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (152000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * ((607 / 200 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

end HermiteSVP.FP

end _mod_Submission_FPCholeskyMath
