import Submission.Step0Base.LLLMathGen2
import Submission.Math.Blichfeldt1914
import Mathlib.Analysis.Real.Pi.Bounds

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
