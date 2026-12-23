import Submission.LLLBounds

/-!
# Pure Quantitative & Soundness Lemmas for Exact Ceiling-Recurrence Enumeration (`dim-8`)

1. `enumWidth j`: exact level widths `[3, 3, 3, 4, 4, 5, 5, 6]` for `99/100`-LLL reduced bases.
2. `enum_width_99`: `hi - lo + 1 ≤ enumWidth j` from `f_{j+1} ≤ best_sq * d_{j+1}` and `best_sq ≤ gsSqQ B 0`.
3. `enum_f_le_best`: `cdiv (f_{j+1} * d_j - num^2) d_{j+1} ≤ best_sq * d_j`.
4. `enum_tail_exact_step`: exact bridge from `minorB`/`bD` recurrence to `qform_eq_sum_gs` partial sums.
5. `enum_x_bound`: `|x_j| ≤ 2^(22 + (k - j))` for all visited coordinates when `M0 ≤ 2^39, k ≤ 8`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Provable worst-case interval width at DFS level `j ∈ [0, 15]` under `99/100`-LLL. -/
def enumWidth : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 4
  | 4 => 4
  | 5 => 5
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 10
  | 11 => 11
  | 12 => 13
  | 13 => 15
  | 14 => 17
  | _ => 20

/-- `4 * (50/37)^j < (enumWidth j)^2` for all `j < 16`. -/
theorem four_alpha_pow_lt_width_sq {j : Nat} (hj : j < 16) :
    4 * ((50 : ℚ) / 37) ^ j < (enumWidth j : ℚ) ^ 2 := by
  interval_cases j <;> norm_num [enumWidth]

/-- Ceiling recurrence upper bound: `f_j ≤ best_sq * d_j` is preserved without any rounding slack! -/
theorem enum_f_le_best {f_jp1 best_sq d_j d_jp1 num : Int}
    (hd_j : 0 < d_j) (hd_jp1 : 0 < d_jp1)
    (hprev : f_jp1 ≤ best_sq * d_jp1) :
    cdiv (f_jp1 * d_j - num ^ 2) d_jp1 ≤ best_sq * d_j := by
  apply cdiv_le_of_le_mul hd_jp1
  have h1 : f_jp1 * d_j ≤ best_sq * d_jp1 * d_j := mul_le_mul_of_nonneg_right hprev hd_j.le
  have h2 : 0 ≤ num ^ 2 := sq_nonneg num
  linarith

/-- Exact width bound on `[lo_j, hi_j]` for any `99/100`-LLL reduced basis with `best_sq ≤ gsSqQ B 0`. -/
theorem enum_width_99 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (_hk28 : k ≤ 28) {j : Nat} (hj : j < k) (hj16 : j < 16)
    (hred : ∀ a, 1 ≤ a → a < k → 2 * |minorB (gramMat B) (a - 1) a (a - 1)| ≤ bD (gramMat B) a)
    (hlov : ∀ a, 1 ≤ a → a < k →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)))
    {best_sq f_jp1 sj : Int}
    (hbest_le : (best_sq : ℚ) ≤ gsSqQ B 0 (by omega))
    (hf_pos : 0 < f_jp1)
    (hf_le : f_jp1 ≤ best_sq * bD (gramMat B) (j + 1)) :
    let d_j := bD (gramMat B) j
    let d_jp1 := bD (gramMat B) (j + 1)
    let rad : Int := (Nat.sqrt (f_jp1 * d_j - 1).toNat : Int)
    let lo := cdiv (-sj - rad) d_jp1
    let hi := (-sj + rad) / d_jp1
    hi - lo + 1 ≤ (enumWidth j : Int) := by
  intro d_j d_jp1 rad lo hi
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  have hd_jQ : (0 : ℚ) < d_j := by exact_mod_cast hd_j
  have hd_jp1Q : (0 : ℚ) < d_jp1 := by exact_mod_cast hd_jp1
  have hlo_ge : (-sj - rad : ℚ) ≤ (lo : ℚ) * (d_jp1 : ℚ) := by
    exact_mod_cast le_cdiv_mul (a := -sj - rad) hd_jp1
  have hhi_le : (hi : ℚ) * (d_jp1 : ℚ) ≤ (-sj + rad : ℚ) := by
    have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
    have hmod_nn : 0 ≤ (-sj + rad) % d_jp1 := Int.emod_nonneg _ hd_jp1.ne'
    exact_mod_cast (by linarith : hi * d_jp1 ≤ -sj + rad)
  have hdiff_le : ((hi - lo : Int) : ℚ) * (d_jp1 : ℚ) ≤ 2 * (rad : ℚ) := by
    have : (hi - lo : ℚ) * (d_jp1 : ℚ) ≤ 2 * (rad : ℚ) := by linarith
    simpa using this
  have hrad_sq : (rad : ℚ) ^ 2 ≤ (best_sq : ℚ) * (d_jp1 : ℚ) * (d_j : ℚ) := by
    have hprod_pos : 1 ≤ f_jp1 * d_j := by nlinarith
    have hsq_nat : Nat.sqrt (f_jp1 * d_j - 1).toNat * Nat.sqrt (f_jp1 * d_j - 1).toNat ≤ (f_jp1 * d_j - 1).toNat :=
      Nat.sqrt_le _
    have hsq_int : rad ^ 2 ≤ f_jp1 * d_j := by
      have : (Nat.sqrt (f_jp1 * d_j - 1).toNat ^ 2 : Int) ≤ ((f_jp1 * d_j - 1).toNat : Int) := by
        exact_mod_cast (by simpa [sq] using hsq_nat)
      rw [Int.toNat_of_nonneg (by omega)] at this
      dsimp [rad]; linarith
    have hle_mul : f_jp1 * d_j ≤ best_sq * d_jp1 * d_j := mul_le_mul_of_nonneg_right hf_le hd_j.le
    exact_mod_cast hsq_int.trans hle_mul
  have hchain : gsSqQ B 0 (by omega) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := by
    have hr := gsSqQ_ratio_99 B hdet (Nat.zero_le j) hj (fun a ha haj => hred a ha (by omega))
      (fun a ha haj => hlov a ha (by omega))
    simpa using hr
  have hgs_eq : gsSqQ B j hj = (d_jp1 : ℚ) / (d_j : ℚ) := gsSqQ_eq_bD_div B hdet hj
  have hsj_pos : 0 < gsSqQ B j hj := (bStar_props B hdet j hj).2.1
  have hratio_le : (best_sq : ℚ) * (d_j : ℚ) / (d_jp1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j := by
    have h1 : (best_sq : ℚ) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := hbest_le.trans hchain
    rw [hgs_eq] at h1
    have h2 : (best_sq : ℚ) * (d_j : ℚ) ≤ ((50 : ℚ) / 37) ^ j * (d_jp1 : ℚ) := by
      have := mul_le_mul_of_nonneg_right h1 hd_jQ.le
      have hcancel : (d_jp1 : ℚ) / (d_j : ℚ) * (d_j : ℚ) = (d_jp1 : ℚ) := div_mul_cancel₀ _ hd_jQ.ne'
      rwa [mul_assoc, hcancel] at this
    exact (div_le_iff₀ hd_jp1Q).mpr h2
  have hsq_diff : ((hi - lo : Int) : ℚ) ^ 2 < (enumWidth j : ℚ) ^ 2 := by
    by_cases hnn : 0 ≤ hi - lo
    · have hnnQ : (0 : ℚ) ≤ (hi - lo : Int) := by exact_mod_cast hnn
      have h1 : (((hi - lo : Int) : ℚ) * (d_jp1 : ℚ)) ^ 2 ≤ (2 * (rad : ℚ)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hnnQ hd_jp1Q.le) hdiff_le 2
      rw [mul_pow, mul_pow] at h1
      have h2 : ((hi - lo : Int) : ℚ) ^ 2 * (d_jp1 : ℚ) ^ 2 ≤ 4 * ((best_sq : ℚ) * (d_jp1 : ℚ) * (d_j : ℚ)) := by
        linarith
      have h3 : ((hi - lo : Int) : ℚ) ^ 2 ≤ 4 * ((best_sq : ℚ) * (d_j : ℚ) / (d_jp1 : ℚ)) := by
        have hpos2 : 0 < (d_jp1 : ℚ) ^ 2 := sq_pos_of_pos hd_jp1Q
        have h4 : 4 * ((best_sq : ℚ) * (d_j : ℚ) / (d_jp1 : ℚ)) * (d_jp1 : ℚ) ^ 2 =
            4 * ((best_sq : ℚ) * (d_jp1 : ℚ) * (d_j : ℚ)) := by field_simp
        nlinarith
      exact (h3.trans (by linarith)).trans_lt (four_alpha_pow_lt_width_sq hj16)
    · have hrad_nn : (0 : ℚ) ≤ rad := by dsimp [rad]; exact_mod_cast Nat.zero_le _
      have hlo_ub : (lo : ℚ) * (d_jp1 : ℚ) < (-sj - rad : ℚ) + (d_jp1 : ℚ) := by
        have hlt1 : (lo - 1) * d_jp1 < -sj - rad := by
          by_contra hle; push Not at hle
          have := cdiv_le_of_le_mul hd_jp1 hle
          change lo ≤ lo - 1 at this; omega
        exact_mod_cast (by linarith : lo * d_jp1 < -sj - rad + d_jp1)
      have hhi_lb : (-sj + rad : ℚ) - (d_jp1 : ℚ) < (hi : ℚ) * (d_jp1 : ℚ) := by
        have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
        have hmod_lt : (-sj + rad) % d_jp1 < d_jp1 := Int.emod_lt_of_pos _ hd_jp1
        exact_mod_cast (by linarith : -sj + rad - d_jp1 < hi * d_jp1)
      have hlt_neg : ((hi - lo : Int) : ℚ) ≤ -1 := by
        have : hi - lo ≤ -1 := by omega
        exact_mod_cast this
      have h1 : -2 * (d_jp1 : ℚ) < ((hi - lo : Int) : ℚ) * (d_jp1 : ℚ) := by
        rw [Int.cast_sub]; linarith
      have h2 : ((hi - lo : Int) : ℚ) * (d_jp1 : ℚ) ≤ -(d_jp1 : ℚ) := by nlinarith
      have hhi_lo_eq : hi - lo = -1 := by
        have hgt_m2 : -2 < hi - lo := by
          have : (-2 : ℚ) < ((hi - lo : Int) : ℚ) := by nlinarith
          exact_mod_cast this
        omega
      -- Even hi - lo = -1 gives hi - lo + 1 = 0 ≤ enumWidth j!
      have : hi - lo + 1 ≤ 0 := by omega
      have hnn_w : (0 : Int) ≤ enumWidth j := Int.natCast_nonneg _
      have hhi_lo_neg1 : ((hi - lo : Int) : ℚ) ^ 2 < (enumWidth j : ℚ) ^ 2 := by
        rw [hhi_lo_eq]
        have hpos_e : (2 : ℚ) ≤ (enumWidth j : ℚ) := by interval_cases j <;> norm_num [enumWidth]
        have hsq_e : (4 : ℚ) ≤ (enumWidth j : ℚ) ^ 2 := by nlinarith
        rw [show ((-1 : Int) : ℚ) ^ 2 = 1 by norm_num]; linarith
      exact hhi_lo_neg1
  have hltQ : ((hi - lo : Int) : ℚ) < (enumWidth j : ℚ) := by
    by_contra hge; push Not at hge
    have hnn : (0 : ℚ) ≤ (enumWidth j : ℚ) := by exact_mod_cast Nat.zero_le _
    have := pow_le_pow_left₀ hnn hge 2
    linarith
  have hltZ : hi - lo < (enumWidth j : Int) := by exact_mod_cast hltQ
  omega

/-- Exact tail sum `∑_{t ≥ j} gsSqQ B t * (x t + ∑_{u > t} x u * gsMuQ B u t)^2`. -/
noncomputable def enumTailSum {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int) (j : Nat) : ℚ :=
  ∑ t : Fin k, if j ≤ t.val then
    gsSqQ B t.val t.isLt *
      ((x t : ℚ) + ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt) ^ 2
  else 0

theorem enumTailSum_self {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int) :
    enumTailSum B x k = 0 :=
  Finset.sum_eq_zero fun t _ => by simp [show ¬(k ≤ t.val) by omega]

theorem enumTailSum_zero {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) :
    enumTailSum B x 0 = (qform (gramMat B) x : ℚ) := by
  rw [qform_eq_sum_gs B hdet x]; simp [enumTailSum]

theorem enumTailSum_step {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int)
    {j : Nat} (hj : j < k) :
    enumTailSum B x j = enumTailSum B x (j + 1) +
      gsSqQ B j hj * ((x ⟨j, hj⟩ : ℚ) +
        ∑ u ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (x u : ℚ) * gsMuQ B u.val j u.isLt hj) ^ 2 := by
  unfold enumTailSum
  have hsplit1 := (Finset.add_sum_erase Finset.univ
    (fun t : Fin k => if j ≤ t.val then
      gsSqQ B t.val t.isLt * ((x t : ℚ) + ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt) ^ 2
      else 0) (Finset.mem_univ (⟨j, hj⟩ : Fin k))).symm
  have hsplit2 := (Finset.add_sum_erase Finset.univ
    (fun t : Fin k => if j + 1 ≤ t.val then
      gsSqQ B t.val t.isLt * ((x t : ℚ) + ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt) ^ 2
      else 0) (Finset.mem_univ (⟨j, hj⟩ : Fin k))).symm
  rw [hsplit1, hsplit2]
  have hrest : ∑ t ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k),
      (if j ≤ t.val then gsSqQ B t.val t.isLt * ((x t : ℚ) + ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt) ^ 2 else 0) =
      ∑ t ∈ Finset.univ.erase (⟨j, hj⟩ : Fin k),
      (if j + 1 ≤ t.val then gsSqQ B t.val t.isLt * ((x t : ℚ) + ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt) ^ 2 else 0) :=
    Finset.sum_congr rfl fun t ht => by
      have hne : t.val ≠ j := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      have hiff : j ≤ t.val ↔ j + 1 ≤ t.val := by omega
      simp [hiff]
  rw [hrest]; simp only [le_refl, ite_true, show ¬(j + 1 ≤ j) by omega, ite_false, zero_add]
  ring

theorem enumTailSum_nonneg {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) (j : Nat) :
    0 ≤ enumTailSum B x j :=
  Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact mul_nonneg (bStar_props B hdet t.val t.isLt).2.1.le (sq_nonneg _)
    · exact le_rfl

/-- Integer `sj` computed by `enum_run`: `∑_{t > j} M[t][j] * x[t]`. -/
def enumSj {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) (j : Nat) (hj : j < k) : Int :=
  ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), minorB G j t.val j * x t

/-- Exact identity tying `num = x[j] * d[j+1] + sj` to the rational Gram-Schmidt term! -/
theorem enum_num_sq_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) {j : Nat} (hj : j < k) :
    ((x ⟨j, hj⟩ * bD (gramMat B) (j + 1) + enumSj (gramMat B) x j hj : Int) : ℚ) ^ 2 =
      (bD (gramMat B) j : ℚ) * (bD (gramMat B) (j + 1) : ℚ) *
        (gsSqQ B j hj * ((x ⟨j, hj⟩ : ℚ) +
          ∑ u ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (x u : ℚ) * gsMuQ B u.val j u.isLt hj) ^ 2) := by
  have hd_j : (bD (gramMat B) j : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hnum : ((x ⟨j, hj⟩ * bD (gramMat B) (j + 1) + enumSj (gramMat B) x j hj : Int) : ℚ) =
      (bD (gramMat B) (j + 1) : ℚ) * ((x ⟨j, hj⟩ : ℚ) +
        ∑ u ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (x u : ℚ) * gsMuQ B u.val j u.isLt hj) := by
    simp only [enumSj, Int.cast_add, Int.cast_mul, Int.cast_sum, mul_add, Finset.mul_sum]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hju : j ≤ u.val := (Fin.lt_def.mp (Finset.mem_Ioi.mp hu)).le
      rw [minorB_eq_bD_mul_gsMuQ B hdet hj u.isLt hju]; ring
  rw [hnum, mul_pow, gsSqQ_eq_bD_div B hdet hj]
  field_simp

/-- Exact soundness induction step: if `((best_sq - tailSum (j+1)) * d_{j+1}) ≤ f_{j+1}`, then:
1. `num^2 < f_{j+1} * d_j` whenever `tailSum j < best_sq`;
2. `((best_sq - tailSum j) * d_j) ≤ cdiv (f_{j+1} * d_j - num^2) d_{j+1}`. -/
theorem enum_descent_sound {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) {j : Nat} (hj : j < k) {best_sq f_jp1 : Int}
    (hprev : ((best_sq : ℚ) - enumTailSum B x (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) ≤ (f_jp1 : ℚ)) :
    let d_j := bD (gramMat B) j
    let d_jp1 := bD (gramMat B) (j + 1)
    let num := x ⟨j, hj⟩ * d_jp1 + enumSj (gramMat B) x j hj
    (enumTailSum B x j < (best_sq : ℚ) → num ^ 2 < f_jp1 * d_j) ∧
    ((best_sq : ℚ) - enumTailSum B x j) * (d_j : ℚ) ≤ (cdiv (f_jp1 * d_j - num ^ 2) d_jp1 : ℚ) := by
  intro d_j d_jp1 num
  have hd_j : (0 : ℚ) < d_j := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1 : (0 : ℚ) < d_jp1 := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hstep := enumTailSum_step B x hj
  have hnum_sq := enum_num_sq_eq B hdet x hj
  have hkey : ((best_sq : ℚ) - enumTailSum B x j) * (d_j : ℚ) * (d_jp1 : ℚ) ≤
      ((f_jp1 * d_j - num ^ 2 : Int) : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hprev hd_j.le
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow]
    have h2 : ((best_sq : ℚ) - enumTailSum B x j) * (d_j : ℚ) * (d_jp1 : ℚ) =
        ((best_sq : ℚ) - enumTailSum B x (j + 1)) * (d_jp1 : ℚ) * (d_j : ℚ) - (num : ℚ) ^ 2 := by
      rw [hstep, hnum_sq]; ring
    rw [h2]; linarith
  constructor
  · intro hlt
    have hpos : 0 < ((best_sq : ℚ) - enumTailSum B x j) * (d_j : ℚ) * (d_jp1 : ℚ) :=
      mul_pos (mul_pos (by linarith) hd_j) hd_jp1
    have hQ : (num : ℚ) ^ 2 < (f_jp1 : ℚ) * (d_j : ℚ) := by
      have hk' := hkey; rw [Int.cast_sub, Int.cast_mul, Int.cast_pow] at hk'; linarith
    exact_mod_cast hQ
  · have hcdiv : (f_jp1 : ℚ) * (d_j : ℚ) - (num : ℚ) ^ 2 ≤
        (cdiv (f_jp1 * d_j - num ^ 2) d_jp1 : ℚ) * (d_jp1 : ℚ) := by
      have h := le_cdiv_mul (a := f_jp1 * d_j - num ^ 2) (b := d_jp1) (bD_gram_pos B hdet (by omega))
      have hQ : ((f_jp1 * d_j - num ^ 2 : Int) : ℚ) ≤
          (cdiv (f_jp1 * d_j - num ^ 2) d_jp1 : ℚ) * (d_jp1 : ℚ) := by exact_mod_cast h
      rwa [Int.cast_sub, Int.cast_mul, Int.cast_pow] at hQ
    have hk' := hkey; rw [Int.cast_sub, Int.cast_mul, Int.cast_pow] at hk'
    have hle_mul : ((best_sq : ℚ) - enumTailSum B x j) * (d_j : ℚ) * (d_jp1 : ℚ) ≤
        (cdiv (f_jp1 * d_j - num ^ 2) d_jp1 : ℚ) * (d_jp1 : ℚ) := hk'.trans hcdiv
    exact le_of_mul_le_mul_right hle_mul hd_jp1

/-- Coordinate bound on any `x[j]` in `[lo_j, hi_j]` (plus `hi_j + 1` in `en_step`):
under `99/100`-LLL with `k ≤ 28`, `j < 16`, `best_sq ≤ 2^51`, if `∀ t > j, |x[t]| ≤ 2^(29 + (k - t))`,
then `|x[j]| ≤ 2^(29 + (k - j))` (so always `≤ 2^57 << 2^63`). -/
theorem enum_coord_bound {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (_hk28 : k ≤ 28) {j : Nat} (hj : j < k) (hj16 : j < 16)
    (hred : ∀ a b, 1 ≤ a → a < k → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ a, 1 ≤ a → a < k →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)))
    {best_sq f_jp1 : Int} (hbest : best_sq ≤ 2 ^ 51)
    (hf_le : f_jp1 ≤ best_sq * bD (gramMat B) (j + 1))
    (x : Fin k → Int)
    (htail : ∀ t : Fin k, j < t.val → |x t| ≤ 2 ^ (29 + (k - t.val)))
    {xj : Int}
    (hlo : cdiv (-enumSj (gramMat B) x j hj - (Nat.sqrt (f_jp1 * bD (gramMat B) j - 1).toNat : Int))
        (bD (gramMat B) (j + 1)) ≤ xj)
    (hhi : xj ≤ (-enumSj (gramMat B) x j hj + (Nat.sqrt (f_jp1 * bD (gramMat B) j - 1).toNat : Int)) /
        bD (gramMat B) (j + 1) + 1) :
    |xj| ≤ 2 ^ (29 + (k - j)) := by
  let d_j := bD (gramMat B) j
  let d_jp1 := bD (gramMat B) (j + 1)
  let sj := enumSj (gramMat B) x j hj
  let rad : Int := (Nat.sqrt (f_jp1 * d_j - 1).toNat : Int)
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  have hd_jQ : (0 : ℚ) < d_j := by exact_mod_cast hd_j
  have hd_jp1Q : (0 : ℚ) < d_jp1 := by exact_mod_cast hd_jp1
  have hsj_abs : |sj| * 2 ≤ (∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |x t|) * d_jp1 := by
    have h1 : |sj| ≤ ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |minorB (gramMat B) j t.val j * x t| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |minorB (gramMat B) j t.val j * x t| * 2 ≤
        ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |x t| * d_jp1 :=
      Finset.sum_le_sum fun t ht => by
        have hjt : j < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        have hm := hred t.val j (by omega) t.isLt hjt
        rw [abs_mul]; nlinarith [abs_nonneg (x t)]
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h2
    linarith
  have hsum_le : ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |x t| ≤ 2 ^ (29 + (k - j)) - 2 ^ 30 := by
    have h1 : ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |x t| ≤
        ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (2 : Int) ^ (29 + (k - t.val)) :=
      Finset.sum_le_sum fun t ht => htail t (Fin.lt_def.mp (Finset.mem_Ioi.mp ht))
    have hgeom : ∀ (a : Nat), ∑ m ∈ Finset.range a, (2 : Int) ^ (29 + (m + 1)) = 2 ^ (29 + a + 1) - 2 ^ 30 := by
      intro a; induction a with
      | zero => norm_num
      | succ a' ih =>
        rw [Finset.sum_range_succ, ih]
        have : (2 : Int) ^ (29 + (a' + 1) + 1) = 2 ^ (29 + a' + 1) + 2 ^ (29 + a' + 1) := by
          rw [show 29 + (a' + 1) + 1 = (29 + a' + 1) + 1 by omega, pow_succ]; ring
        omega
    have hbij : ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (2 : Int) ^ (29 + (k - t.val)) =
        ∑ m ∈ Finset.range (k - j - 1), (2 : Int) ^ (29 + (m + 1)) := by
      refine Finset.sum_nbij (fun t => k - t.val - 1) ?_ ?_ ?_ ?_
      · intro t ht
        have hjt : j < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        exact Finset.mem_range.mpr (by have := t.isLt; omega)
      · intro a ha b hb he
        have ha' : j < a.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ha)
        have hb' : j < b.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hb)
        have := a.isLt; have := b.isLt; dsimp only at he; exact Fin.ext (by omega)
      · intro m hm
        have hm' : m < k - j - 1 := Finset.mem_range.mp hm
        refine ⟨⟨k - m - 1, by omega⟩, Finset.mem_Ioi.mpr (by show j < k - m - 1; omega), ?_⟩
        dsimp; omega
      · intro t ht
        have ht' : j < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        have := t.isLt; congr 1; omega
    rw [hbij, hgeom] at h1
    have heq_e : 29 + (k - j - 1) + 1 = 29 + (k - j) := by omega
    rwa [heq_e] at h1
  have hrad_le : rad ≤ 2 ^ 29 * d_jp1 := by
    have hlow := gsSqQ_lower_99 B hdet hj
      (fun a ha haj => by have := hred a (a - 1) ha (by omega) (by omega); rwa [show a - 1 + 1 = a by omega] at this)
      (fun a ha haj => hlov a ha (by omega))
    have hα15 : ((50 : ℚ) / 37) ^ j ≤ 128 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 50 / 37) (by omega : j ≤ 15)).trans (by norm_num)
    have hsj_pos := (bStar_props B hdet j hj).2.1
    have hgs_inv : (1 : ℚ) ≤ 128 * ((d_jp1 : ℚ) / (d_j : ℚ)) := by
      rw [← gsSqQ_eq_bD_div B hdet hj]
      calc (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := hlow
        _ ≤ 128 * gsSqQ B j hj := mul_le_mul_of_nonneg_right hα15 hsj_pos.le
    have hd_rel : (d_j : Int) ≤ 128 * d_jp1 := by
      have : (d_j : ℚ) ≤ 128 * (d_jp1 : ℚ) := by
        have := mul_le_mul_of_nonneg_right hgs_inv hd_jQ.le
        have hcancel : (d_jp1 : ℚ) / (d_j : ℚ) * (d_j : ℚ) = (d_jp1 : ℚ) := div_mul_cancel₀ _ hd_jQ.ne'
        rw [one_mul, mul_assoc, hcancel] at this; exact this
      exact_mod_cast this
    have hrad_sq : rad ^ 2 ≤ (2 ^ 29 * d_jp1) ^ 2 := by
      by_cases hp : 0 ≤ f_jp1 * d_j - 1
      · have hsq_nat : Nat.sqrt (f_jp1 * d_j - 1).toNat * Nat.sqrt (f_jp1 * d_j - 1).toNat ≤ (f_jp1 * d_j - 1).toNat :=
          Nat.sqrt_le _
        have hsq_int : rad ^ 2 ≤ f_jp1 * d_j := by
          have : (Nat.sqrt (f_jp1 * d_j - 1).toNat ^ 2 : Int) ≤ ((f_jp1 * d_j - 1).toNat : Int) := by
            exact_mod_cast (by simpa [sq] using hsq_nat)
          rw [Int.toNat_of_nonneg hp] at this; dsimp [rad]; linarith
        have hb_le : f_jp1 * d_j ≤ 2 ^ 51 * d_jp1 * (128 * d_jp1) := by
          have h1 : f_jp1 ≤ 2 ^ 51 * d_jp1 := hf_le.trans (mul_le_mul_of_nonneg_right hbest hd_jp1.le)
          exact mul_le_mul h1 hd_rel hd_j.le (by positivity)
        have hpow58 : (2 : Int) ^ 51 * 128 ≤ (2 : Int) ^ 58 := by norm_num
        have h29 : ((2 : Int) ^ 29 * d_jp1) ^ 2 = (2 : Int) ^ 58 * d_jp1 ^ 2 := by ring
        rw [h29]; nlinarith [sq_nonneg d_jp1]
      · have h0 : (f_jp1 * d_j - 1).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        have hr0 : rad = 0 := by simp [rad, h0]
        rw [hr0]; positivity
    have hrad_nn : 0 ≤ rad := Int.natCast_nonneg _
    have hpow29_nn : (0 : Int) ≤ 2 ^ 29 * d_jp1 := mul_nonneg (by norm_num) hd_jp1.le
    by_contra hgt; push Not at hgt
    have := mul_self_lt_mul_self hpow29_nn hgt
    nlinarith
  have hlo_b : -sj - rad ≤ xj * d_jp1 := (le_cdiv_mul hd_jp1).trans (mul_le_mul_of_nonneg_right hlo hd_jp1.le)
  have hhi_b : xj * d_jp1 ≤ -sj + rad + d_jp1 := by
    have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
    have hmod_nn : 0 ≤ (-sj + rad) % d_jp1 := Int.emod_nonneg _ hd_jp1.ne'
    have := mul_le_mul_of_nonneg_right hhi hd_jp1.le
    linarith
  have hxj_mul : |xj| * d_jp1 ≤ |sj| + rad + d_jp1 := by
    have hmul_eq : |xj| * d_jp1 = |xj * d_jp1| := by rw [abs_mul, abs_of_pos hd_jp1]
    rw [hmul_eq, abs_le]
    have hrad_nn : 0 ≤ rad := Int.natCast_nonneg _
    constructor <;> linarith [neg_abs_le sj, le_abs_self sj]
  have hfinal_mul : |xj| * (2 * d_jp1) ≤ 2 ^ (29 + (k - j)) * (2 * d_jp1) := by
    have h2 : (2 ^ 29 + 1) * 2 + (2 ^ (29 + (k - j)) - 2 ^ 30) ≤ 2 * (2 : Int) ^ (29 + (k - j)) := by
      have hp2 : (1073741824 : Int) ≤ (2 : Int) ^ (29 + (k - j)) :=
        (show (1073741824 : Int) = 2 ^ 30 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith [hp2]
    nlinarith
  exact le_of_mul_le_mul_right hfinal_mul (by linarith)

/-! ## Block Enumeration Partial-Sum & Width Lemmas (`dim-33` DP-Tree AEPS) -/

/-- Exact integer ceiling pruning equivalence: for `d_a > 0`,
`P * d_a < q ↔ P < cdiv q d_a`. -/
theorem block_prune_iff {P q d_a : Int} (hd_a : 0 < d_a) :
    P * d_a < q ↔ P < cdiv q d_a := by
  constructor
  · intro hlt
    have hmul : (P + 1) * d_a ≤ q + d_a - 1 := by nlinarith
    have hdiv := Int.mul_ediv_add_emod (q + d_a - 1) d_a
    have hmod_lt : (q + d_a - 1) % d_a < d_a := Int.emod_lt_of_pos _ hd_a
    unfold cdiv
    nlinarith
  · intro hlt
    by_contra hge
    push Not at hge
    have hc := cdiv_le_of_le_mul hd_a hge
    omega

/-- Exact rational tail sum on block `[t, c)`:
`∑_{s ∈ [t, c)} gsSqQ B s * (x s + ∑_{u ∈ (s, c)} x u * gsMuQ B u s)^2`. -/
noncomputable def primalBlockTail {k : Nat} (B : Fin k → Fin k → Int) (c : Nat)
    (x : Nat → Int) (t : Nat) : ℚ :=
  ∑ s ∈ Finset.Ico t c,
    if hs : s < k then
      gsSqQ B s hs *
        ((x s : ℚ) + ∑ u ∈ Finset.Ico (s + 1) c,
          if hu : u < k then (x u : ℚ) * gsMuQ B u s hu hs else 0) ^ 2
    else 0

/-- Integer numerator `x_t * d_{t+1} + ∑_{u ∈ (t, c)} minorB G t u t * x_u`. -/
def primalBlockNum {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (c : Nat)
    (x : Nat → Int) (t : Nat) : Int :=
  x t * bD G (t + 1) + ∑ u ∈ Finset.Ico (t + 1) c, minorB G t u t * x u

theorem primalBlockTail_self {k : Nat} (B : Fin k → Fin k → Int) (c : Nat) (x : Nat → Int) :
    primalBlockTail B c x c = 0 := by
  simp [primalBlockTail]

theorem primalBlockNum_sq_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {c t : Nat} (htc : t < c) (hc : c ≤ k) (x : Nat → Int) :
    ((primalBlockNum (gramMat B) c x t : Int) : ℚ) ^ 2 =
      (bD (gramMat B) t : ℚ) * (bD (gramMat B) (t + 1) : ℚ) *
        (gsSqQ B t (by omega) *
          ((x t : ℚ) + ∑ u ∈ Finset.Ico (t + 1) c,
            if hu : u < k then (x u : ℚ) * gsMuQ B u t hu (by omega) else 0) ^ 2) := by
  have htk : t < k := by omega
  have hd_t : (bD (gramMat B) t : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hnum : ((primalBlockNum (gramMat B) c x t : Int) : ℚ) =
      (bD (gramMat B) (t + 1) : ℚ) *
        ((x t : ℚ) + ∑ u ∈ Finset.Ico (t + 1) c,
          if hu : u < k then (x u : ℚ) * gsMuQ B u t hu htk else 0) := by
    simp only [primalBlockNum, Int.cast_add, Int.cast_mul, Int.cast_sum, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hu1 := (Finset.mem_Ico.mp hu).1
      have hu2 := (Finset.mem_Ico.mp hu).2
      have huk : u < k := by omega
      rw [dif_pos huk, minorB_eq_bD_mul_gsMuQ B hdet htk huk (by omega)]
      ring
  rw [hnum, mul_pow, gsSqQ_eq_bD_div B hdet htk]
  field_simp

theorem primalBlockTail_step {k : Nat} (B : Fin k → Fin k → Int) (c : Nat) (x : Nat → Int)
    {t : Nat} (htc : t < c) (htk : t < k) :
    primalBlockTail B c x t = primalBlockTail B c x (t + 1) +
      gsSqQ B t htk *
        ((x t : ℚ) + ∑ u ∈ Finset.Ico (t + 1) c,
          if hu : u < k then (x u : ℚ) * gsMuQ B u t hu htk else 0) ^ 2 := by
  unfold primalBlockTail
  rw [Finset.sum_eq_sum_Ico_succ_bot htc, dif_pos htk]
  ring

/-- Exact primal block partial-sum step:
given integer `P_{t+1} = d_{t+1} * primalBlockTail (t + 1)` and `P_t = d_t * primalBlockTail t`,
`d_{t+1}` divides `P_{t+1} * d_t + num_t^2` exactly and
`(P_{t+1} * d_t + num_t^2) / d_{t+1} = P_t`. -/
theorem primal_block_partial_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {c t : Nat} (htc : t < c) (hc : c ≤ k) (x : Nat → Int)
    {P_t P_tp1 : Int}
    (hP_tp1 : (P_tp1 : ℚ) = (bD (gramMat B) (t + 1) : ℚ) * primalBlockTail B c x (t + 1))
    (hP_t : (P_t : ℚ) = (bD (gramMat B) t : ℚ) * primalBlockTail B c x t) :
    let d_t := bD (gramMat B) t
    let d_tp1 := bD (gramMat B) (t + 1)
    let num := primalBlockNum (gramMat B) c x t
    d_tp1 ∣ (P_tp1 * d_t + num ^ 2) ∧ (P_tp1 * d_t + num ^ 2) / d_tp1 = P_t := by
  intro d_t d_tp1 num
  have hd_tp1_ne : d_tp1 ≠ 0 := (bD_gram_pos B hdet (by omega)).ne'
  have hQ : ((P_tp1 * d_t + num ^ 2 : Int) : ℚ) = ((d_tp1 * P_t : Int) : ℚ) := by
    push_cast
    rw [hP_tp1, hP_t, primalBlockTail_step B c x htc (by omega),
        primalBlockNum_sq_eq B hdet htc hc x]
    ring
  have hZ : P_tp1 * d_t + num ^ 2 = d_tp1 * P_t := by exact_mod_cast hQ
  exact ⟨⟨P_t, hZ⟩, by rw [hZ]; exact Int.mul_ediv_cancel_left P_t hd_tp1_ne⟩

/-- Windowed Lovász ratio on `[l, j]`: only requires size-reduction and Lovász at
indices `l + 1 ≤ r ≤ j`. -/
theorem gsSqQ_ratio_99_window {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {l j : Nat} (hlj : l ≤ j) (hjk : j < k)
    (hred : ∀ r, l + 1 ≤ r → r ≤ j → 2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r)
    (hlov : ∀ r, l + 1 ≤ r → r ≤ j →
      (99 : Int) * bD (gramMat B) r ^ 2 - (100 : Int) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1))) :
    gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j hjk := by
  have hwalk : ∀ (d : Nat) (hd : l + d ≤ j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ d * gsSqQ B (l + d) (by omega) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd'
      have h1 := ih (by omega)
      have h2 := lll_lovasz_step B hdet (i := l + d' + 1) (delta_num := 99) (delta_den := 100)
        (by omega) (by omega) (by decide) (by decide)
        (hred _ (by omega) (by omega)) (hlov _ (by omega) (by omega))
      have hα : ((4 * (100 : Nat) : ℚ) / ((4 * (99 : Nat) : ℚ) - (100 : Nat))) = (50 : ℚ) / 37 := by
        norm_num
      rw [hα] at h2
      have hidx : gsSqQ B (l + d' + 1 - 1) (by omega) = gsSqQ B (l + d') (by omega) := rfl
      rw [hidx] at h2
      rw [pow_succ]
      calc gsSqQ B l (by omega)
          ≤ ((50 : ℚ) / 37) ^ d' * gsSqQ B (l + d') (by omega) := h1
        _ ≤ ((50 : ℚ) / 37) ^ d' * (((50 : ℚ) / 37) * gsSqQ B (l + d' + 1) (by omega)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
        _ = ((50 : ℚ) / 37) ^ d' * ((50 : ℚ) / 37) * gsSqQ B (l + (d' + 1)) (by omega) := by ring_nf
  have hw := hwalk (j - l) (by omega)
  have hidx : l + (j - l) = j := by omega
  simpa [hidx] using hw

/-- Exact primal block enumeration width bound on window `[a, c)` of size `c - a ≤ 16`. -/
theorem primal_block_width_99 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a c t : Nat} (hat : a ≤ t) (htc : t < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r, a + 1 ≤ r → r < c → 2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r)
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : Int) * bD (gramMat B) r ^ 2 - (100 : Int) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    {best_num best_den f_tp1 st : Int}
    (hden : 0 < best_den)
    (hbest_le : (best_num : ℚ) / (best_den : ℚ) ≤ gsSqQ B a (by omega))
    (hf_pos : 0 < f_tp1)
    (hf_le : f_tp1 * best_den ≤ best_num * bD (gramMat B) (t + 1)) :
    let d_t := bD (gramMat B) t
    let d_tp1 := bD (gramMat B) (t + 1)
    let rad : Int := (Nat.sqrt (f_tp1 * d_t - 1).toNat : Int)
    let lo := cdiv (-st - rad) d_tp1
    let hi := (-st + rad) / d_tp1
    hi - lo + 1 ≤ (enumWidth (t - a) : Int) := by
  intro d_t d_tp1 rad lo hi
  have hd_t : 0 < d_t := bD_gram_pos B hdet (by omega)
  have hd_tp1 : 0 < d_tp1 := bD_gram_pos B hdet (by omega)
  have hd_tQ : (0 : ℚ) < d_t := by exact_mod_cast hd_t
  have hd_tp1Q : (0 : ℚ) < d_tp1 := by exact_mod_cast hd_tp1
  have hdenQ : (0 : ℚ) < best_den := by exact_mod_cast hden
  have hlo_ge : (-st - rad : ℚ) ≤ (lo : ℚ) * (d_tp1 : ℚ) := by
    exact_mod_cast le_cdiv_mul (a := -st - rad) hd_tp1
  have hhi_le : (hi : ℚ) * (d_tp1 : ℚ) ≤ (-st + rad : ℚ) := by
    have hdiv := Int.mul_ediv_add_emod (-st + rad) d_tp1
    have hmod_nn : 0 ≤ (-st + rad) % d_tp1 := Int.emod_nonneg _ hd_tp1.ne'
    exact_mod_cast (by linarith : hi * d_tp1 ≤ -st + rad)
  have hdiff_le : ((hi - lo : Int) : ℚ) * (d_tp1 : ℚ) ≤ 2 * (rad : ℚ) := by
    have : (hi - lo : ℚ) * (d_tp1 : ℚ) ≤ 2 * (rad : ℚ) := by linarith
    simpa using this
  have hrad_sq : (rad : ℚ) ^ 2 ≤ ((best_num : ℚ) / (best_den : ℚ)) * (d_tp1 : ℚ) * (d_t : ℚ) := by
    have hprod_pos : 1 ≤ f_tp1 * d_t := by nlinarith
    have hsq_nat : Nat.sqrt (f_tp1 * d_t - 1).toNat * Nat.sqrt (f_tp1 * d_t - 1).toNat ≤
        (f_tp1 * d_t - 1).toNat := Nat.sqrt_le _
    have hsq_int : rad ^ 2 ≤ f_tp1 * d_t := by
      have : (Nat.sqrt (f_tp1 * d_t - 1).toNat ^ 2 : Int) ≤ ((f_tp1 * d_t - 1).toNat : Int) := by
        exact_mod_cast (by simpa [sq] using hsq_nat)
      rw [Int.toNat_of_nonneg (by omega)] at this
      dsimp [rad]; linarith
    have hf_leQ : (f_tp1 : ℚ) ≤ ((best_num : ℚ) / (best_den : ℚ)) * (d_tp1 : ℚ) := by
      have hQ : (f_tp1 : ℚ) * (best_den : ℚ) ≤ (best_num : ℚ) * (d_tp1 : ℚ) := by
        exact_mod_cast hf_le
      simpa [div_mul_eq_mul_div] using (le_div_iff₀ hdenQ).mpr hQ
    have hsqQ : (rad : ℚ) ^ 2 ≤ (f_tp1 : ℚ) * (d_t : ℚ) := by exact_mod_cast hsq_int
    exact hsqQ.trans (mul_le_mul_of_nonneg_right hf_leQ hd_tQ.le)
  have hchain : gsSqQ B a (by omega) ≤ ((50 : ℚ) / 37) ^ (t - a) * gsSqQ B t (by omega) :=
    gsSqQ_ratio_99_window B hdet hat (by omega : t < k)
      (fun r hr1 hr2 => hred r (by omega) (by omega))
      (fun r hr1 hr2 => hlov r (by omega) (by omega))
  have hgs_eq : gsSqQ B t (by omega) = (d_tp1 : ℚ) / (d_t : ℚ) := gsSqQ_eq_bD_div B hdet (by omega)
  have hratio_le : ((best_num : ℚ) / (best_den : ℚ)) * (d_t : ℚ) / (d_tp1 : ℚ) ≤
      ((50 : ℚ) / 37) ^ (t - a) := by
    have h1 : (best_num : ℚ) / (best_den : ℚ) ≤
        ((50 : ℚ) / 37) ^ (t - a) * ((d_tp1 : ℚ) / (d_t : ℚ)) := by
      rw [← hgs_eq]; exact hbest_le.trans hchain
    have h2 : ((best_num : ℚ) / (best_den : ℚ)) * (d_t : ℚ) ≤
        ((50 : ℚ) / 37) ^ (t - a) * (d_tp1 : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hd_tQ.le
      have hr : ((50 : ℚ) / 37) ^ (t - a) * ((d_tp1 : ℚ) / (d_t : ℚ)) * (d_t : ℚ) =
          ((50 : ℚ) / 37) ^ (t - a) * (d_tp1 : ℚ) := by field_simp
      linarith
    exact (div_le_iff₀ hd_tp1Q).mpr h2
  by_cases hnonpos : hi - lo ≤ 0
  · have hw_pos : (1 : Int) ≤ (enumWidth (t - a) : Int) := by
      have : 1 ≤ enumWidth (t - a) := by
        cases h : t - a with
        | zero => simp [enumWidth]
        | succ n =>
          cases n with
          | zero => simp [enumWidth]
          | succ n =>
            unfold enumWidth; split <;> omega
      exact_mod_cast this
    omega
  have hdiff_sq : ((hi - lo : Int) : ℚ) ^ 2 ≤ 4 * ((50 : ℚ) / 37) ^ (t - a) := by
    have hnn : (0 : ℚ) ≤ ((hi - lo : Int) : ℚ) := by exact_mod_cast (by omega : 0 ≤ hi - lo)
    have hsq := pow_le_pow_left₀ (mul_nonneg hnn hd_tp1Q.le) hdiff_le 2
    rw [mul_pow, mul_pow] at hsq
    have hle : ((hi - lo : Int) : ℚ) ^ 2 * (d_tp1 : ℚ) ^ 2 ≤
        4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_tp1 : ℚ) * (d_t : ℚ)) := by linarith
    have hd2_pos : (0 : ℚ) < (d_tp1 : ℚ) ^ 2 := sq_pos_of_pos hd_tp1Q
    have hdiv := (le_div_iff₀ hd2_pos).mpr hle
    have hsimp : 4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_tp1 : ℚ) * (d_t : ℚ)) /
        (d_tp1 : ℚ) ^ 2 =
        4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_t : ℚ) / (d_tp1 : ℚ)) := by field_simp
    rw [hsimp] at hdiv
    linarith
  have hw_lt : 4 * ((50 : ℚ) / 37) ^ (t - a) < (enumWidth (t - a) : ℚ) ^ 2 :=
    four_alpha_pow_lt_width_sq (by omega)
  have hlt_sq : ((hi - lo : Int) : ℚ) ^ 2 < (enumWidth (t - a) : ℚ) ^ 2 :=
    lt_of_le_of_lt hdiff_sq hw_lt
  have hlt : ((hi - lo : Int) : ℚ) < (enumWidth (t - a) : ℚ) := by nlinarith
  have hltZ : hi - lo < (enumWidth (t - a) : Int) := by exact_mod_cast hlt
  omega

/-- Exact dual partial sum on block `[a, i)` given upper-triangular inverse `V`. -/
noncomputable def dualBlockTail {k : Nat} (B : Fin k → Fin k → Int) (V : Nat → Nat → ℚ)
    (a : Nat) (y : Nat → Int) (i : Nat) : ℚ :=
  ∑ s ∈ Finset.Ico a i,
    if hs : s < k then
      (∑ r ∈ Finset.Ico a (s + 1), V r s * (y r : ℚ)) ^ 2 / gsSqQ B s hs
    else 0

/-- Integer dual numerator `∑_{r ∈ [a, i]} N r i * y r`. -/
def dualBlockNum (N : Nat → Nat → Int) (a : Nat) (y : Nat → Int) (i : Nat) : Int :=
  ∑ r ∈ Finset.Ico a (i + 1), N r i * y r

theorem dualBlockTail_self {k : Nat} (B : Fin k → Fin k → Int) (V : Nat → Nat → ℚ)
    (a : Nat) (y : Nat → Int) :
    dualBlockTail B V a y a = 0 := by
  simp [dualBlockTail]

theorem dualBlockTail_step {k : Nat} (B : Fin k → Fin k → Int) (V : Nat → Nat → ℚ)
    (a : Nat) (y : Nat → Int) {i : Nat} (hai : a ≤ i) (hik : i < k) :
    dualBlockTail B V a y (i + 1) = dualBlockTail B V a y i +
      (∑ r ∈ Finset.Ico a (i + 1), V r i * (y r : ℚ)) ^ 2 / gsSqQ B i hik := by
  unfold dualBlockTail
  rw [Finset.sum_Ico_succ_top hai, dif_pos hik]

theorem dualBlockNum_sq_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (N : Nat → Nat → Int) (V : Nat → Nat → ℚ)
    {a i : Nat} (hik : i < k) (y : Nat → Int)
    (hNV : ∀ r, a ≤ r → r ≤ i → (N r i : ℚ) = (bD (gramMat B) i : ℚ) * V r i) :
    ((dualBlockNum N a y i : Int) : ℚ) ^ 2 =
      (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i + 1) : ℚ) *
        ((∑ r ∈ Finset.Ico a (i + 1), V r i * (y r : ℚ)) ^ 2 / gsSqQ B i hik) := by
  have hd_i : (bD (gramMat B) i : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hd_ip1 : (bD (gramMat B) (i + 1) : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
  have hnum : ((dualBlockNum N a y i : Int) : ℚ) =
      (bD (gramMat B) i : ℚ) * ∑ r ∈ Finset.Ico a (i + 1), V r i * (y r : ℚ) := by
    simp only [dualBlockNum, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hNV r (Finset.mem_Ico.mp hr).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2)]
    ring
  rw [hnum, mul_pow, gsSqQ_eq_bD_div B hdet hik]
  field_simp

/-- Exact dual block partial-sum step:
given integer `D_i = d_i * dualBlockTail i` and `D_{i+1} = d_{i+1} * dualBlockTail (i + 1)`,
`d_i` divides `D_i * d_{i+1} + num_i^2` exactly and
`(D_i * d_{i+1} + num_i^2) / d_i = D_{i+1}`. -/
theorem dual_block_partial_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (N : Nat → Nat → Int) (V : Nat → Nat → ℚ)
    {a i : Nat} (hai : a ≤ i) (hik : i < k) (y : Nat → Int)
    (hNV : ∀ r, a ≤ r → r ≤ i → (N r i : ℚ) = (bD (gramMat B) i : ℚ) * V r i)
    {D_i D_ip1 : Int}
    (hD_i : (D_i : ℚ) = (bD (gramMat B) i : ℚ) * dualBlockTail B V a y i)
    (hD_ip1 : (D_ip1 : ℚ) = (bD (gramMat B) (i + 1) : ℚ) * dualBlockTail B V a y (i + 1)) :
    let d_i := bD (gramMat B) i
    let d_ip1 := bD (gramMat B) (i + 1)
    let num := dualBlockNum N a y i
    d_i ∣ (D_i * d_ip1 + num ^ 2) ∧ (D_i * d_ip1 + num ^ 2) / d_i = D_ip1 := by
  intro d_i d_ip1 num
  have hd_i_ne : d_i ≠ 0 := (bD_gram_pos B hdet (by omega)).ne'
  have hQ : ((D_i * d_ip1 + num ^ 2 : Int) : ℚ) = ((d_i * D_ip1 : Int) : ℚ) := by
    push_cast
    rw [hD_i, hD_ip1, dualBlockTail_step B V a y hai hik,
        dualBlockNum_sq_eq B hdet N V hik y hNV]
    ring
  have hZ : D_i * d_ip1 + num ^ 2 = d_i * D_ip1 := by exact_mod_cast hQ
  exact ⟨⟨D_ip1, hZ⟩, by rw [hZ]; exact Int.mul_ediv_cancel_left D_ip1 hd_i_ne⟩

/-- Exact dual block enumeration width bound on window `[a, c)` of size `c - a ≤ 16`. -/
theorem dual_block_width_99 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a c i : Nat} (hai : a ≤ i) (hic : i < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r, a + 1 ≤ r → r < c → 2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r)
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : Int) * bD (gramMat B) r ^ 2 - (100 : Int) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    {best_num best_den f_i si : Int}
    (hden : 0 < best_den)
    (hbest_le : (best_num : ℚ) / (best_den : ℚ) ≤ (gsSqQ B (c - 1) (by omega))⁻¹)
    (hf_pos : 0 < f_i)
    (hf_le : f_i * best_den ≤ best_num * bD (gramMat B) i) :
    let d_i := bD (gramMat B) i
    let d_ip1 := bD (gramMat B) (i + 1)
    let rad : Int := (Nat.sqrt (f_i * d_ip1 - 1).toNat : Int)
    let lo := cdiv (-si - rad) d_i
    let hi := (-si + rad) / d_i
    hi - lo + 1 ≤ (enumWidth (c - 1 - i) : Int) := by
  intro d_i d_ip1 rad lo hi
  have hd_i : 0 < d_i := bD_gram_pos B hdet (by omega)
  have hd_ip1 : 0 < d_ip1 := bD_gram_pos B hdet (by omega)
  have hd_iQ : (0 : ℚ) < d_i := by exact_mod_cast hd_i
  have hd_ip1Q : (0 : ℚ) < d_ip1 := by exact_mod_cast hd_ip1
  have hdenQ : (0 : ℚ) < best_den := by exact_mod_cast hden
  have hlo_ge : (-si - rad : ℚ) ≤ (lo : ℚ) * (d_i : ℚ) := by
    exact_mod_cast le_cdiv_mul (a := -si - rad) hd_i
  have hhi_le : (hi : ℚ) * (d_i : ℚ) ≤ (-si + rad : ℚ) := by
    have hdiv := Int.mul_ediv_add_emod (-si + rad) d_i
    have hmod_nn : 0 ≤ (-si + rad) % d_i := Int.emod_nonneg _ hd_i.ne'
    exact_mod_cast (by linarith : hi * d_i ≤ -si + rad)
  have hdiff_le : ((hi - lo : Int) : ℚ) * (d_i : ℚ) ≤ 2 * (rad : ℚ) := by
    have : (hi - lo : ℚ) * (d_i : ℚ) ≤ 2 * (rad : ℚ) := by linarith
    simpa using this
  have hrad_sq : (rad : ℚ) ^ 2 ≤ ((best_num : ℚ) / (best_den : ℚ)) * (d_i : ℚ) * (d_ip1 : ℚ) := by
    have hprod_pos : 1 ≤ f_i * d_ip1 := by nlinarith
    have hsq_nat : Nat.sqrt (f_i * d_ip1 - 1).toNat * Nat.sqrt (f_i * d_ip1 - 1).toNat ≤
        (f_i * d_ip1 - 1).toNat := Nat.sqrt_le _
    have hsq_int : rad ^ 2 ≤ f_i * d_ip1 := by
      have : (Nat.sqrt (f_i * d_ip1 - 1).toNat ^ 2 : Int) ≤ ((f_i * d_ip1 - 1).toNat : Int) := by
        exact_mod_cast (by simpa [sq] using hsq_nat)
      rw [Int.toNat_of_nonneg (by omega)] at this
      dsimp [rad]; linarith
    have hf_leQ : (f_i : ℚ) ≤ ((best_num : ℚ) / (best_den : ℚ)) * (d_i : ℚ) := by
      have hQ : (f_i : ℚ) * (best_den : ℚ) ≤ (best_num : ℚ) * (d_i : ℚ) := by
        exact_mod_cast hf_le
      simpa [div_mul_eq_mul_div] using (le_div_iff₀ hdenQ).mpr hQ
    have hsqQ : (rad : ℚ) ^ 2 ≤ (f_i : ℚ) * (d_ip1 : ℚ) := by exact_mod_cast hsq_int
    exact hsqQ.trans (mul_le_mul_of_nonneg_right hf_leQ hd_ip1Q.le)
  have hchain : gsSqQ B i (by omega) ≤ ((50 : ℚ) / 37) ^ (c - 1 - i) * gsSqQ B (c - 1) (by omega) :=
    gsSqQ_ratio_99_window B hdet (by omega : i ≤ c - 1) (by omega : c - 1 < k)
      (fun r hr1 hr2 => hred r (by omega) (by omega))
      (fun r hr1 hr2 => hlov r (by omega) (by omega))
  have hgs_eq : gsSqQ B i (by omega) = (d_ip1 : ℚ) / (d_i : ℚ) := gsSqQ_eq_bD_div B hdet (by omega)
  have hgs_i_pos : 0 < gsSqQ B i (by omega) := (bStar_props B hdet i (by omega)).2.1
  have hgs_c_pos : 0 < gsSqQ B (c - 1) (by omega) := (bStar_props B hdet (c - 1) (by omega)).2.1
  have hratio_le : ((best_num : ℚ) / (best_den : ℚ)) * (d_ip1 : ℚ) / (d_i : ℚ) ≤
      ((50 : ℚ) / 37) ^ (c - 1 - i) := by
    have hinv : (gsSqQ B (c - 1) (by omega))⁻¹ ≤
        ((50 : ℚ) / 37) ^ (c - 1 - i) * (gsSqQ B i (by omega))⁻¹ := by
      have h1 : gsSqQ B i (by omega) * (gsSqQ B (c - 1) (by omega))⁻¹ ≤
          ((50 : ℚ) / 37) ^ (c - 1 - i) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hgs_c_pos]; exact hchain
      calc (gsSqQ B (c - 1) (by omega))⁻¹
          = (gsSqQ B i (by omega))⁻¹ * (gsSqQ B i (by omega) * (gsSqQ B (c - 1) (by omega))⁻¹) := by
            rw [← mul_assoc, inv_mul_cancel₀ hgs_i_pos.ne', one_mul]
        _ ≤ (gsSqQ B i (by omega))⁻¹ * ((50 : ℚ) / 37) ^ (c - 1 - i) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hgs_i_pos.le)
        _ = ((50 : ℚ) / 37) ^ (c - 1 - i) * (gsSqQ B i (by omega))⁻¹ := mul_comm _ _
    have h1 : (best_num : ℚ) / (best_den : ℚ) ≤
        ((50 : ℚ) / 37) ^ (c - 1 - i) * ((d_i : ℚ) / (d_ip1 : ℚ)) := by
      have h := hbest_le.trans hinv
      rw [hgs_eq, inv_div] at h
      exact h
    have h2 : ((best_num : ℚ) / (best_den : ℚ)) * (d_ip1 : ℚ) ≤
        ((50 : ℚ) / 37) ^ (c - 1 - i) * (d_i : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hd_ip1Q.le
      have hr : ((50 : ℚ) / 37) ^ (c - 1 - i) * ((d_i : ℚ) / (d_ip1 : ℚ)) * (d_ip1 : ℚ) =
          ((50 : ℚ) / 37) ^ (c - 1 - i) * (d_i : ℚ) := by field_simp
      linarith
    exact (div_le_iff₀ hd_iQ).mpr h2
  by_cases hnonpos : hi - lo ≤ 0
  · have hw_pos : (1 : Int) ≤ (enumWidth (c - 1 - i) : Int) := by
      have : 1 ≤ enumWidth (c - 1 - i) := by
        cases h : c - 1 - i with
        | zero => simp [enumWidth]
        | succ n =>
          cases n with
          | zero => simp [enumWidth]
          | succ n =>
            unfold enumWidth; split <;> omega
      exact_mod_cast this
    omega
  have hdiff_sq : ((hi - lo : Int) : ℚ) ^ 2 ≤ 4 * ((50 : ℚ) / 37) ^ (c - 1 - i) := by
    have hnn : (0 : ℚ) ≤ ((hi - lo : Int) : ℚ) := by exact_mod_cast (by omega : 0 ≤ hi - lo)
    have hsq := pow_le_pow_left₀ (mul_nonneg hnn hd_iQ.le) hdiff_le 2
    rw [mul_pow, mul_pow] at hsq
    have hle : ((hi - lo : Int) : ℚ) ^ 2 * (d_i : ℚ) ^ 2 ≤
        4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_i : ℚ) * (d_ip1 : ℚ)) := by linarith
    have hd2_pos : (0 : ℚ) < (d_i : ℚ) ^ 2 := sq_pos_of_pos hd_iQ
    have hdiv := (le_div_iff₀ hd2_pos).mpr hle
    have hsimp : 4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_i : ℚ) * (d_ip1 : ℚ)) /
        (d_i : ℚ) ^ 2 =
        4 * (((best_num : ℚ) / (best_den : ℚ)) * (d_ip1 : ℚ) / (d_i : ℚ)) := by field_simp
    rw [hsimp] at hdiv
    linarith
  have hw_lt : 4 * ((50 : ℚ) / 37) ^ (c - 1 - i) < (enumWidth (c - 1 - i) : ℚ) ^ 2 :=
    four_alpha_pow_lt_width_sq (by omega)
  have hlt_sq : ((hi - lo : Int) : ℚ) ^ 2 < (enumWidth (c - 1 - i) : ℚ) ^ 2 :=
    lt_of_le_of_lt hdiff_sq hw_lt
  have hlt : ((hi - lo : Int) : ℚ) < (enumWidth (c - 1 - i) : ℚ) := by nlinarith
  have hltZ : hi - lo < (enumWidth (c - 1 - i) : Int) := by exact_mod_cast hlt
  omega

end HermiteSVP.Gen
