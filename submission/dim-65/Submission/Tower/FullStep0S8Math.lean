import Submission.Tower.FullStep0S8Wedge

/-!
# Step 0 `S8` Telescoping Wedge Bounds & Codim-1 Interlacing (`FullStep0S8Math`)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- =====================================================================
-- Section 3: Exact Telescoping Wedge Bounds & Codimension-1 Interlacing
-- =====================================================================

/-- Exact algebraic telescoping identity:
`(1/d) * (d * x 0 - ∑_{u=1}^d x u) + ∑_{k=1}^{d-1} (1 / ((d-k)(d-k+1))) * ((d-k) * x k - ∑_{u=k+1}^d x u) = x 0 - x d`. -/
private theorem s8m_telescope_id {d : Nat} (hd : 1 ≤ d) (x : Nat → ℝ) :
    (1 / (d : ℝ)) * ((d : ℝ) * x 0 - ∑ u ∈ Finset.Icc 1 d, x u) +
      ∑ k ∈ Finset.Ico 1 d, (1 / (((d - k : Nat) : ℝ) * ((d - k + 1 : Nat) : ℝ))) *
        (((d - k : Nat) : ℝ) * x k - ∑ u ∈ Finset.Icc (k + 1) d, x u) = x 0 - x d := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.reduceAdd, Nat.cast_one, div_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
        Finset.Ico_self, Finset.sum_empty, add_zero]
    · have hd1 : 1 ≤ d := by omega
      have hih := ih hd1 (fun j => x (j + 1))
      have hsplit_Ico : Finset.Ico 1 (d + 1) = insert 1 (Finset.Ico 2 (d + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit_Ico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      have hshift_Ico : ∑ k ∈ Finset.Ico 2 (d + 1),
            (1 / (((d + 1 - k : Nat) : ℝ) * ((d + 1 - k + 1 : Nat) : ℝ))) *
              (((d + 1 - k : Nat) : ℝ) * x k - ∑ u ∈ Finset.Icc (k + 1) (d + 1), x u) =
          ∑ k ∈ Finset.Ico 1 d,
            (1 / (((d - k : Nat) : ℝ) * ((d - k + 1 : Nat) : ℝ))) *
              (((d - k : Nat) : ℝ) * x (k + 1) - ∑ u ∈ Finset.Icc (k + 1) d, x (u + 1)) := by
        refine Finset.sum_bij (fun k _ => k - 1)
          (fun k hk => by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega, by have := Finset.mem_Ico.mp hk; omega⟩, by omega⟩)
          (fun k hk => by
            have := Finset.mem_Ico.mp hk
            have h1 : d + 1 - k = d - (k - 1) := by omega
            have h2 : k - 1 + 1 = k := by omega
            have hsum : ∑ u ∈ Finset.Icc (k + 1) (d + 1), x u = ∑ u ∈ Finset.Icc (k - 1 + 1) d, x (u + 1) :=
              Finset.sum_bij (fun u _ => u - 1)
                (fun u hu => by have := Finset.mem_Icc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
                (fun u hu => ⟨u + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hu; omega, by have := Finset.mem_Icc.mp hu; omega⟩, by omega⟩)
                (fun u hu => by have := Finset.mem_Icc.mp hu; congr 1; omega)
            rw [h1, hsum, h2])
      have hsplit_u : ∑ u ∈ Finset.Icc 1 (d + 1), x u = x 1 + ∑ u ∈ Finset.Icc 2 (d + 1), x u := by
        rw [show Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) by ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hsum_2 : ∑ u ∈ Finset.Icc 2 (d + 1), x u = ∑ u ∈ Finset.Icc 1 d, x (u + 1) :=
        Finset.sum_bij (fun u _ => u - 1)
          (fun u hu => by have := Finset.mem_Icc.mp hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun u hu => ⟨u + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hu; omega, by have := Finset.mem_Icc.mp hu; omega⟩, by omega⟩)
          (fun u hu => by have := Finset.mem_Icc.mp hu; congr 1; omega)
      rw [hshift_Ico, hsplit_u, hsum_2, show d + 1 - 1 = d by omega]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hd1_pos : (0 : ℝ) < ((d + 1 : Nat) : ℝ) := by positivity
      have halg : (1 / ((d + 1 : Nat) : ℝ)) * (((d + 1 : Nat) : ℝ) * x 0 - (x 1 + ∑ u ∈ Finset.Icc 1 d, x (u + 1))) +
          (1 / ((d : ℝ) * ((d + 1 : Nat) : ℝ))) * ((d : ℝ) * x 1 - ∑ u ∈ Finset.Icc 1 d, x (u + 1)) =
          (x 0 - x 1) + (1 / (d : ℝ)) * ((d : ℝ) * x 1 - ∑ u ∈ Finset.Icc 1 d, x (u + 1)) := by
        push_cast; field_simp [hd_pos.ne', (by linarith only [hd_pos] : (d : ℝ) + 1 ≠ 0)]; ring
      linarith only [halg, hih]

private theorem s8m_wedge_sum_le {q l r : Nat} (hlr : l < r) (hrq : r < q) (f : Fin (r - l + 1) ↪o Fin (q - l)) :
    ∑ u : Fin (r - l + 1), (f u).val ≤ ∑ j ∈ Finset.range (r - l + 1), (q - l - 1 - j) := by
  have hle : ∀ u : Fin (r - l + 1), (f u).val ≤ q - l - 1 - ((r - l) - u.val) := fun u => by
    have hinj_tail : r - l - u.val ≤ q - l - 1 - (f u).val := by
      -- For every v ≥ u, f v ≥ f u and strictly increasing, so (f u).val + (v.val - u.val) ≤ (f v).val < q - l
      have hmono : ∀ t (ht : u.val + t < r - l + 1), (f u).val + t ≤ (f ⟨u.val + t, ht⟩).val := by
        intro t; induction t with
        | zero => intro _; exact le_rfl
        | succ t ih =>
          intro ht
          have h1 := ih (by omega)
          have h2 : (f ⟨u.val + t, by omega⟩).val < (f ⟨u.val + (t + 1), ht⟩).val :=
            f.strictMono (Fin.mk_lt_mk.mpr (by omega))
          omega
      have hlast := hmono (r - l - u.val) (by omega)
      have hlt := (f ⟨u.val + (r - l - u.val), by omega⟩).isLt
      omega
    omega
  calc ∑ u : Fin (r - l + 1), (f u).val
      ≤ ∑ u : Fin (r - l + 1), (q - l - 1 - ((r - l) - u.val)) := Finset.sum_le_sum fun u _ => hle u
    _ = ∑ j ∈ Finset.range (r - l + 1), (q - l - 1 - j) := by
        exact Finset.sum_bij (fun u _ => r - l - u.val)
          (fun u _ => Finset.mem_range.mpr (by omega))
          (fun a _ b _ h => Fin.ext (by omega))
          (fun j hj => ⟨⟨r - l - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩)
          (fun _ _ => rfl)

private def s8m_eSum (q l r : Nat) : Nat := ∑ j ∈ Finset.range (r - l + 1), (q - l - 1 - j)

private def s8m_A_rat (q s t : Nat) : ℚ :=
  let d := t - s
  (1 / (d : ℚ)) * (s8m_eSum q s t : ℚ) +
    ∑ k ∈ Finset.Ico 1 d, (1 / (((d - k : Nat) : ℚ) * ((d - k + 1 : Nat) : ℚ))) * (s8m_eSum q (s + k) t : ℚ)

private def s8m_B_rat (d : Nat) : ℚ :=
  (1 / (d : ℚ)) * ((d + 1 : Nat) : ℚ) +
    ∑ k ∈ Finset.Ico 1 d, (1 / (((d - k : Nat) : ℚ) * ((d - k + 1 : Nat) : ℚ))) * ((d - k + 1 : Nat) : ℚ)

private def s8m_A_num (q s t : Nat) : Nat :=
  let d := t - s
  (27720 / d) * s8m_eSum q s t +
    ∑ k ∈ Finset.Ico 1 d, (27720 / ((d - k) * (d - k + 1))) * s8m_eSum q (s + k) t

private def s8m_B_num (d : Nat) : Nat :=
  (27720 / d) * (d + 1) +
    ∑ k ∈ Finset.Ico 1 d, (27720 / ((d - k) * (d - k + 1))) * (d - k + 1)

private theorem check_s8m_div :
    (List.range 13).all (fun d =>
      if 1 ≤ d then decide (d ∣ 27720) &&
        (List.range d).all (fun k => if 1 ≤ k then decide (((d - k) * (d - k + 1)) ∣ 27720) else true)
      else true) = true := by
  decide

private theorem check_s8m_A_num :
    (List.range 13).all (fun s => (List.range 13).all (fun t =>
      if s < t then decide (7 * s8m_A_num 28 s t ≤ 552 * 27720) &&
        decide (s8m_A_num 28 s t ≤ (73 + (t - s)) * 27720) &&
        decide (s8m_B_num (t - s) ≤ 5 * 27720)
      else true)) = true := by
  decide

private theorem s8m_A_rat_eq_div {q s t : Nat} (hst : s < t) (ht12 : t ≤ 12) :
    s8m_A_rat q s t = (s8m_A_num q s t : ℚ) / 27720 := by
  set d := t - s
  have hd1 : 1 ≤ d := by omega
  have hd12 : d ≤ 12 := by omega
  have hdv := List.all_eq_true.mp check_s8m_div d (List.mem_range.mpr (by omega))
  rw [ite_eq_left hd1, Bool.and_eq_true] at hdv
  have hd_dvd : d ∣ 27720 := of_decide_eq_true hdv.1
  have hmul : (27720 : ℚ) * s8m_A_rat q s t = (s8m_A_num q s t : ℚ) := by
    unfold s8m_A_rat s8m_A_num
    rw [mul_add, Finset.mul_sum]; push_cast
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk => ?_)
    · have h1 : ((27720 / d : Nat) : ℚ) * (d : ℚ) = 27720 := by exact_mod_cast Nat.div_mul_cancel hd_dvd
      have hdp : (d : ℚ) ≠ 0 := by positivity
      change (27720 : ℚ) * (1 / (d : ℚ) * (s8m_eSum q s t : ℚ)) = ((27720 / d : Nat) : ℚ) * (s8m_eSum q s t : ℚ)
      rw [← h1]; field_simp [hdp]
    · have ⟨hk1, hkd⟩ := Finset.mem_Ico.mp hk
      have hkdvd_b := List.all_eq_true.mp hdv.2 k (List.mem_range.mpr hkd)
      rw [ite_eq_left hk1] at hkdvd_b
      have hkdvd : ((d - k) * (d - k + 1)) ∣ 27720 := of_decide_eq_true hkdvd_b
      have h1 : ((27720 / ((d - k) * (d - k + 1)) : Nat) : ℚ) * (((d - k : Nat) : ℚ) * (((d - k : Nat) : ℚ) + 1)) = 27720 := by
        have := (Nat.cast_inj (R := ℚ)).mpr (Nat.div_mul_cancel hkdvd)
        push_cast at this; exact this
      have hp1 : ((d - k : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d - k ≠ 0)
      have hp2 : ((d - k : Nat) : ℚ) + 1 ≠ 0 := by positivity
      change (27720 : ℚ) * (1 / (((d - k : Nat) : ℚ) * (((d - k : Nat) : ℚ) + 1)) * (s8m_eSum q (s + k) t : ℚ)) =
        ((27720 / ((d - k) * (d - k + 1)) : Nat) : ℚ) * (s8m_eSum q (s + k) t : ℚ)
      rw [← h1]; field_simp [hp1, hp2]
  exact (eq_div_iff (by norm_num : (27720 : ℚ) ≠ 0)).mpr (by rw [mul_comm]; exact hmul)

private theorem s8m_B_rat_eq_div {d : Nat} (hd1 : 1 ≤ d) (hd12 : d ≤ 12) :
    s8m_B_rat d = (s8m_B_num d : ℚ) / 27720 := by
  have hdv := List.all_eq_true.mp check_s8m_div d (List.mem_range.mpr (by omega))
  rw [ite_eq_left hd1, Bool.and_eq_true] at hdv
  have hd_dvd : d ∣ 27720 := of_decide_eq_true hdv.1
  have hmul : (27720 : ℚ) * s8m_B_rat d = (s8m_B_num d : ℚ) := by
    unfold s8m_B_rat s8m_B_num
    rw [mul_add, Finset.mul_sum]; push_cast
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk => ?_)
    · have h1 : ((27720 / d : Nat) : ℚ) * (d : ℚ) = 27720 := by exact_mod_cast Nat.div_mul_cancel hd_dvd
      have hdp : (d : ℚ) ≠ 0 := by positivity
      rw [← h1]; field_simp [hdp]
    · have ⟨hk1, hkd⟩ := Finset.mem_Ico.mp hk
      have hkdvd_b := List.all_eq_true.mp hdv.2 k (List.mem_range.mpr hkd)
      rw [ite_eq_left hk1] at hkdvd_b
      have hkdvd : ((d - k) * (d - k + 1)) ∣ 27720 := of_decide_eq_true hkdvd_b
      have h1 : ((27720 / ((d - k) * (d - k + 1)) : Nat) : ℚ) * (((d - k : Nat) : ℚ) * (((d - k : Nat) : ℚ) + 1)) = 27720 := by
        have := (Nat.cast_inj (R := ℚ)).mpr (Nat.div_mul_cancel hkdvd)
        push_cast at this; exact this
      have hp1 : ((d - k : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : d - k ≠ 0)
      have hp2 : ((d - k : Nat) : ℚ) + 1 ≠ 0 := by positivity
      rw [← h1]; field_simp [hp1, hp2]
  exact (eq_div_iff (by norm_num : (27720 : ℚ) ≠ 0)).mpr (by rw [mul_comm]; exact hmul)

private theorem s8m_A_rat_bounds {s t : Nat} (hst : s < t) (ht12 : t ≤ 12) :
    s8m_A_rat 28 s t ≤ 552 / 7 ∧ s8m_A_rat 28 s t - ((t - s : Nat) : ℚ) ≤ 73 ∧ s8m_B_rat (t - s) ≤ 5 := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_s8m_A_num s (List.mem_range.mpr (by omega))) t (List.mem_range.mpr (by omega))
  rw [ite_eq_left hst, Bool.and_eq_true, Bool.and_eq_true] at hchk
  have hA := s8m_A_rat_eq_div (q := 28) hst ht12
  have hB := s8m_B_rat_eq_div (d := t - s) (by omega) (by omega)
  have h1 : (7 : ℚ) * (s8m_A_num 28 s t : ℚ) ≤ 552 * 27720 := by exact_mod_cast of_decide_eq_true hchk.1.1
  have h2 : (s8m_A_num 28 s t : ℚ) ≤ (73 + ((t - s : Nat) : ℚ)) * 27720 := by
    have := of_decide_eq_true hchk.1.2
    have hq : (s8m_A_num 28 s t : ℚ) ≤ ((73 + (t - s) : Nat) : ℚ) * 27720 := by exact_mod_cast this
    push_cast at hq; exact hq
  have h3 : (s8m_B_num (t - s) : ℚ) ≤ 5 * 27720 := by exact_mod_cast of_decide_eq_true hchk.2
  rw [hA, hB]
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

private theorem s8m_A_mono_q {q1 q2 s t : Nat} (hq : q1 ≤ q2) (hst : s < t) :
    s8m_A_rat q1 s t ≤ s8m_A_rat q2 s t := by
  have he : ∀ l, s8m_eSum q1 l t ≤ s8m_eSum q2 l t := fun l =>
    Finset.sum_le_sum fun j _ => by omega
  unfold s8m_A_rat
  refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast he s) (by positivity))
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast he (s + k)) (by positivity))

private theorem s8m_pow_136_552_le : (136 / 100 : ℝ) ^ (552 / 7 : ℝ) ≤ (2 : ℝ) ^ 35 := by
  have hnat : 136 ^ 552 ≤ 2 ^ 245 * 100 ^ 552 := by decide
  have hR : ((136 / 100 : ℝ) ^ 552) ≤ ((2 : ℝ) ^ 35) ^ 7 := by
    rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul]
    exact_mod_cast hnat
  have hrt := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ 1 / 7)
  rw [← Real.rpow_natCast (136 / 100 : ℝ) 552, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ 35) 7, ← Real.rpow_mul (by positivity),
      show ((7 : Nat) : ℝ) * (1 / 7 : ℝ) = 1 by push_cast; norm_num, Real.rpow_one] at hrt
  simpa only [show ((552 : Nat) : ℝ) * (1 / 7 : ℝ) = 552 / 7 by push_cast; ring] using hrt

private theorem s8m_pow_136_73_1002_le : (136 / 100 : ℝ) ^ 73 * (1002 / 1000 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 33 := by
  have hnat : 136 ^ 73 * 1002 ^ 5 ≤ 2 ^ 33 * (100 ^ 73 * 1000 ^ 5) := by decide
  have hR : (136 : ℝ) ^ 73 * (1002 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 33 * ((100 : ℝ) ^ 73 * (1000 : ℝ) ^ 5) := by exact_mod_cast hnat
  rw [div_pow, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact hR

/-- **Primal Wedge Telescope (`S8Dual28`, sub-block version):**
If at each step `l ∈ [s, t)` we have a `0.99-LLL` witness `B_lll l` on `[a + l, a + q)` with
`fixLeft` + `spanBlock` and `gsSqQ B (a + l) ≤ (1002/1000) * gsSqQ (B_lll l) (a + l)`,
then `gsSqQ B (a + s) ≤ 2^33 * (136/100)^(t - s) * gsSqQ B (a + t)`! -/
theorem step0_wedge_telescope_primal_sub {k a q s t : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (haq : a + q ≤ k) (hq28 : q ≤ 28)
    (hst : s < t) (ht12 : t ≤ 12) (htq : t < q)
    (hwit : ∀ l (_ : s ≤ l) (_ : l < t), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧
      (∀ i : Fin k, i.val < a + l → B i = B_lll i) ∧
      (∀ i : Fin k, a + l ≤ i.val → i.val < a + q →
        ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
          ∀ col : Fin k, B i col = ∑ j : Fin k, c j * B_lll j col) ∧
      (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
      gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) :
    gsSqQ B (a + s) (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (t - s) * gsSqQ B (a + t) (by omega) := by
  set d := t - s
  have hd1 : 1 ≤ d := by omega
  let x : Nat → ℝ := fun u => if hu : u ≤ d then Real.log (gsSqQ B (a + s + u) (by omega) : ℝ) else 0
  have hgs_pos : ∀ u (hu : u ≤ d), (0 : ℝ) < (gsSqQ B (a + s + u) (by omega) : ℝ) := fun u hu => by
    exact_mod_cast (bStar_props B hdet (a + s + u) (by omega)).2.1
  have hlog136 : 0 ≤ Real.log (136 / 100 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog1002 : 0 ≤ Real.log (1002 / 1000 : ℝ) := Real.log_nonneg (by norm_num)
  -- For each k' < d, derive the (d - k' + 1) × (d - k' + 1) log-wedge inequality
  have hstep : ∀ k' < d,
      ((d - k' : Nat) : ℝ) * x k' - ∑ u ∈ Finset.Icc (k' + 1) d, x u ≤
        (s8m_eSum q (s + k') t : ℝ) * Real.log (136 / 100 : ℝ) + ((d - k' + 1 : Nat) : ℝ) * Real.log (1002 / 1000 : ℝ) := fun k' hk' => by
    obtain ⟨Bl, hdetl, hfixl, hspanl, hlovl, hle_l⟩ := hwit (s + k') (by omega) (by omega)
    set r := d - k' + 1
    obtain ⟨f, hf⟩ := step0_wedge_prod_ge_of_subBlock (r := r) hdetl hdet (by omega : a + (s + k') + (q - (s + k')) ≤ k) (by omega)
      hfixl (fun i hi1 hi2 => by
        obtain ⟨c, hc0, hc⟩ := hspanl i hi1 (by omega)
        exact ⟨c, fun j hj => hc0 j (by omega), hc⟩)
    have hlow_u : ∀ u : Fin r, gsSqQ Bl (a + (s + k')) (by omega) ≤
        (136 / 100 : ℚ) ^ (f u).val * gsSqQ Bl (a + (s + k') + (f u).val) (by omega) := fun u => by
      have h1 := step0_siegel_ratio_le (B := Bl) (a := a + (s + k')) (b := a + q) (by omega) (fun i hi hai => by
        have := hlovl (i - (a + (s + k'))) (by omega)
        simpa only [show a + (s + k') + (i - (a + (s + k'))) = i by omega,
          show i + 1 = a + (s + k') + (i - (a + (s + k'))) + 1 by omega] using this)
        (u := a + (s + k')) (v := a + (s + k') + (f u).val) le_rfl (by omega) (by omega)
      simpa only [Nat.add_sub_cancel_left] using h1
    have hprod_Q : gsSqQ B (a + (s + k')) (by omega) ^ r ≤
        (1002 / 1000 : ℚ) ^ r * (136 / 100 : ℚ) ^ (s8m_eSum q (s + k') t) *
          ∏ u : Fin r, gsSqQ B (a + (s + k') + u.val) (by omega) := by
      have h1 : gsSqQ B (a + (s + k')) (by omega) ^ r ≤ (1002 / 1000 : ℚ) ^ r * gsSqQ Bl (a + (s + k')) (by omega) ^ r := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (bStar_props B hdet _ _).2.1.le hle_l r
      have h2 : gsSqQ Bl (a + (s + k')) (by omega) ^ r ≤
          (136 / 100 : ℚ) ^ (∑ u : Fin r, (f u).val) * ∏ u : Fin r, gsSqQ Bl (a + (s + k') + (f u).val) (by omega) := by
        calc gsSqQ Bl (a + (s + k')) (by omega) ^ r
            = ∏ _u : Fin r, gsSqQ Bl (a + (s + k')) (by omega) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ u : Fin r, ((136 / 100 : ℚ) ^ (f u).val * gsSqQ Bl (a + (s + k') + (f u).val) (by omega)) :=
              Finset.prod_le_prod₀ (fun _ _ => (bStar_props Bl hdetl _ _).2.1.le) fun u _ => hlow_u u
          _ = (136 / 100 : ℚ) ^ (∑ u : Fin r, (f u).val) * ∏ u : Fin r, gsSqQ Bl (a + (s + k') + (f u).val) (by omega) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum_f : ∑ u : Fin r, (f u).val ≤ s8m_eSum q (s + k') t := by
        have hr_eq : r = t - (s + k') + 1 := by omega
        have hws := s8m_wedge_sum_le (q := q) (l := s + k') (r := t) (by omega) htq
          ((Fin.castOrderIso hr_eq.symm).toOrderEmbedding.trans f)
        have hrew : ∑ u : Fin (t - (s + k') + 1), (((Fin.castOrderIso hr_eq.symm).toOrderEmbedding.trans f) u).val =
            ∑ u : Fin r, (f u).val :=
          Finset.sum_bij (fun u _ => Fin.cast hr_eq.symm u) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
            (fun u _ => ⟨Fin.cast hr_eq u, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hrew] at hws; exact hws
      have hpow_le : (136 / 100 : ℚ) ^ (∑ u : Fin r, (f u).val) ≤ (136 / 100 : ℚ) ^ (s8m_eSum q (s + k') t) :=
        pow_le_pow_right₀ (by norm_num) hsum_f
      have h3 := h2.trans (mul_le_mul hpow_le hf (Finset.prod_nonneg fun u _ => (bStar_props Bl hdetl _ _).2.1.le) (by positivity))
      exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))
    have hprod_R : (gsSqQ B (a + (s + k')) (by omega) : ℝ) ^ r ≤
        (1002 / 1000 : ℝ) ^ r * (136 / 100 : ℝ) ^ (s8m_eSum q (s + k') t) *
          ∏ u : Fin r, (gsSqQ B (a + (s + k') + u.val) (by omega) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hprod_Q; push_cast at this; exact this
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast (bStar_props B hdet _ _).2.1) r) hprod_R
    rw [Real.log_pow, Real.log_mul (by positivity) (Finset.prod_pos fun u _ => by exact_mod_cast (bStar_props B hdet _ _).2.1).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_prod (fun u _ => (by exact_mod_cast (bStar_props B hdet _ _).2.1 : (0 : ℝ) < _).ne')] at hlog
    have hsum_x : ∑ u : Fin r, Real.log (gsSqQ B (a + (s + k') + u.val) (by omega) : ℝ) =
        x k' + ∑ u ∈ Finset.Icc (k' + 1) d, x u := by
      have h0 : ∑ u : Fin r, Real.log (gsSqQ B (a + (s + k') + u.val) (by omega) : ℝ) =
          ∑ u ∈ Finset.Icc k' d, x u :=
        Finset.sum_bij (fun u _ => k' + u.val)
          (fun u _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by omega))
          (fun u hu => ⟨⟨u - k', by have := Finset.mem_Icc.mp hu; omega⟩, Finset.mem_univ _, by have := Finset.mem_Icc.mp hu; dsimp only; omega⟩)
          (fun u _ => by dsimp only [x]; rw [dite_eq_left (by omega)]; congr 3; omega)
      rw [h0, show Finset.Icc k' d = insert k' (Finset.Icc (k' + 1) d) by ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hx_k : Real.log (gsSqQ B (a + (s + k')) (by omega) : ℝ) = x k' := by
      dsimp only [x]; rw [dite_eq_left (by omega)]; congr 3; omega
    rw [hsum_x, hx_k] at hlog
    have hr_cast : (r : ℝ) = ((d - k' : Nat) : ℝ) + 1 := by dsimp only [r]; push_cast; ring
    have hr_cast2 : ((d - k' + 1 : Nat) : ℝ) = ((d - k' : Nat) : ℝ) + 1 := by push_cast; ring
    rw [hr_cast] at hlog; rw [hr_cast2]
    linarith only [hlog]
  -- Apply the exact telescoping identity!
  have htel := s8m_telescope_id hd1 x
  have hsum_le : x 0 - x d ≤ (s8m_A_rat q s t : ℝ) * Real.log (136 / 100 : ℝ) + (s8m_B_rat d : ℝ) * Real.log (1002 / 1000 : ℝ) := by
    rw [← htel]
    have h0 := mul_le_mul_of_nonneg_left (hstep 0 (by omega)) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have hk : ∑ k' ∈ Finset.Ico 1 d, (1 / (((d - k' : Nat) : ℝ) * ((d - k' + 1 : Nat) : ℝ))) *
          (((d - k' : Nat) : ℝ) * x k' - ∑ u ∈ Finset.Icc (k' + 1) d, x u) ≤
        ∑ k' ∈ Finset.Ico 1 d, (1 / (((d - k' : Nat) : ℝ) * ((d - k' + 1 : Nat) : ℝ))) *
          ((s8m_eSum q (s + k') t : ℝ) * Real.log (136 / 100 : ℝ) + ((d - k' + 1 : Nat) : ℝ) * Real.log (1002 / 1000 : ℝ)) :=
      Finset.sum_le_sum fun k' hk' => mul_le_mul_of_nonneg_left (hstep k' (Finset.mem_Ico.mp hk').2) (by positivity)
    have hcomb := add_le_add h0 hk
    refine hcomb.trans_eq ?_
    unfold s8m_A_rat s8m_B_rat
    simp only [Nat.sub_zero, Nat.add_zero, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
    simp_rw [← mul_assoc]; ring
  have hAbnd := s8m_A_rat_bounds hst ht12
  have hA_net : (s8m_A_rat q s t : ℝ) ≤ (d : ℝ) + 73 := by
    have hQ : s8m_A_rat q s t - (d : ℚ) ≤ 73 := (sub_le_sub_right (s8m_A_mono_q hq28 hst) _).trans hAbnd.2.1
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ; push_cast at hR; linarith only [hR]
  have hB_5 : (s8m_B_rat d : ℝ) ≤ 5 := by exact_mod_cast hAbnd.2.2
  have hlog_le : x 0 - x d ≤ ((d : ℝ) + 73) * Real.log (136 / 100 : ℝ) + 5 * Real.log (1002 / 1000 : ℝ) :=
    hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_right hA_net hlog136) (mul_le_mul_of_nonneg_right hB_5 hlog1002))
  have hexp := Real.exp_le_exp.mpr hlog_le
  have hL : Real.exp (x 0 - x d) = (gsSqQ B (a + s) (by omega) : ℝ) / (gsSqQ B (a + t) (by omega) : ℝ) := by
    dsimp only [x]; rw [dite_eq_left (Nat.zero_le d), dite_eq_left le_rfl,
      Real.exp_sub, Real.exp_log (hgs_pos 0 (by omega)), Real.exp_log (hgs_pos d le_rfl)]
    have h0 : gsSqQ B (a + s + 0) (by omega) = gsSqQ B (a + s) (by omega) := by congr 1
    have hd' : gsSqQ B (a + s + d) (by omega) = gsSqQ B (a + t) (by omega) := by congr 1; omega
    rw [h0, hd']
  have hR : Real.exp (((d : ℝ) + 73) * Real.log (136 / 100 : ℝ) + 5 * Real.log (1002 / 1000 : ℝ)) =
      (136 / 100 : ℝ) ^ d * ((136 / 100 : ℝ) ^ 73 * (1002 / 1000 : ℝ) ^ 5) := by
    rw [Real.exp_add, add_mul, Real.exp_add,
        ← Real.log_pow (136 / 100 : ℝ) d, Real.exp_log (by positivity),
        show (73 : ℝ) * Real.log (136 / 100 : ℝ) = Real.log ((136 / 100 : ℝ) ^ 73) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity),
        show (5 : ℝ) * Real.log (1002 / 1000 : ℝ) = Real.log ((1002 / 1000 : ℝ) ^ 5) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    ring
  rw [hL, hR] at hexp
  have hdiv : (gsSqQ B (a + s) (by omega) : ℝ) / (gsSqQ B (a + t) (by omega) : ℝ) ≤ (2 : ℝ) ^ 33 * (136 / 100 : ℝ) ^ d :=
    hexp.trans ((mul_le_mul_of_nonneg_left s8m_pow_136_73_1002_le (by positivity)).trans_eq (by ring))
  have hgt : (0 : ℝ) < (gsSqQ B (a + t) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet (a + t) (by omega)).2.1
  have hfinalR : (gsSqQ B (a + s) (by omega) : ℝ) ≤ (2 : ℝ) ^ 33 * (136 / 100 : ℝ) ^ d * (gsSqQ B (a + t) (by omega) : ℝ) :=
    (div_le_iff₀ hgt).mp hdiv
  exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hfinalR)

/-- **General Dual Wedge Telescope (`S8Primal28`):**
If for each `l ∈ (m, m_hi]` (`16 ≤ m < m_hi ≤ q ≤ 28`) we have a `0.99-LLL` witness `B_lll l` on `[a, a + l)`
with `SameRowBlock a l (B_lll l) B` and `gsSqQ B (a + l - 1) = gsSqQ (B_lll l) (a + l - 1)`,
then BOTH:
1. `gsSqQ B (a + m - 1) ≤ 2^35 * gsSqQ B (a + m_hi - 1)` (uniform upper bound), AND
2. `gsSqQ B (a + m - 1) ≤ 2^33 * (136/100)^(m_hi - m) * gsSqQ B (a + m_hi - 1)` (for `G_sr ≤ 2^33 * G_orig`)! -/
theorem step0_wedge_telescope_dual_gen {k a q m m_hi : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (haq : a + q ≤ k) (hq28 : q ≤ 28)
    (hm16 : 16 ≤ m) (hm_lt : m < m_hi) (hm_hi_le : m_hi ≤ q)
    (hwit : ∀ l (_ : m < l) (_ : l ≤ m_hi), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a l B_lll B ∧
      (∀ r (hr : r + 1 < l), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ B (a + l - 1) (by omega) = gsSqQ B_lll (a + l - 1) (by omega)) :
    gsSqQ B (a + m - 1) (by omega) ≤ (2 : ℚ) ^ 35 * gsSqQ B (a + m_hi - 1) (by omega) ∧
    gsSqQ B (a + m - 1) (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (m_hi - m) * gsSqQ B (a + m_hi - 1) (by omega) := by
  set s := q - m_hi
  set t := q - m
  set d := m_hi - m
  have hd1 : 1 ≤ d := by omega
  have hst : s < t := by omega
  have ht12 : t ≤ 12 := by omega
  have hts_eq : t - s = d := by omega
  -- Reverse index: x u = -log(gsSqQ B (a + (m_hi - 1 - u))) for u = 0 .. d!
  let x : Nat → ℝ := fun u => if hu : u ≤ d then -Real.log (gsSqQ B (a + (m_hi - 1 - u)) (by omega) : ℝ) else 0
  have hlog136 : 0 ≤ Real.log (136 / 100 : ℝ) := Real.log_nonneg (by norm_num)
  have hstep : ∀ k' < d,
      ((d - k' : Nat) : ℝ) * x k' - ∑ u ∈ Finset.Icc (k' + 1) d, x u ≤
        (s8m_eSum q (s + k') t : ℝ) * Real.log (136 / 100 : ℝ) := fun k' hk' => by
    set l := m_hi - k'
    obtain ⟨Bl, hdetl, hblkl, hlovl, heq_l⟩ := hwit l (by omega) (by omega)
    set r := d - k' + 1
    obtain ⟨g, hg⟩ := step0_wedge_prod_le_of_sameRowBlock (r := r) hdetl hdet (by omega : a + l ≤ k) (by omega : r ≤ l) hblkl
    have hhi_u : ∀ u : Fin r, gsSqQ Bl (a + (g u).val) (by omega) ≤
        (136 / 100 : ℚ) ^ (l - 1 - (g u).val) * gsSqQ Bl (a + l - 1) (by omega) := fun u => by
      have h1 := step0_siegel_ratio_le (B := Bl) (a := a) (b := a + l) (by omega) (fun i hi hai => by
        have := hlovl (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a + (g u).val) (v := a + l - 1) (by omega) (by omega) (by omega)
      simpa only [show a + l - 1 - (a + (g u).val) = l - 1 - (g u).val by omega] using h1
    let f : Fin r ↪o Fin l :=
      ⟨⟨fun u => ⟨l - 1 - (g ⟨r - 1 - u.val, by omega⟩).val, by omega⟩,
        fun u1 u2 h => by
          have h1 := congrArg Fin.val h; dsimp at h1
          have h2 : (g ⟨r - 1 - u1.val, by omega⟩).val = (g ⟨r - 1 - u2.val, by omega⟩).val := by omega
          have h3 := g.injective (Fin.ext h2)
          have h4 := congrArg Fin.val h3; dsimp at h4; exact Fin.ext (by omega)⟩,
       by intro u1 u2; constructor
          · intro h; change (l - 1 - (g ⟨r - 1 - u1.val, by omega⟩).val) ≤ l - 1 - (g ⟨r - 1 - u2.val, by omega⟩).val at h
            have h1 : (g ⟨r - 1 - u2.val, by omega⟩).val ≤ (g ⟨r - 1 - u1.val, by omega⟩).val := by omega
            have h2 : (⟨r - 1 - u2.val, by omega⟩ : Fin r) ≤ ⟨r - 1 - u1.val, by omega⟩ := g.le_iff_le.mp h1
            exact Fin.mk_le_mk.mpr (by have := Fin.mk_le_mk.mp h2; omega)
          · intro h; change l - 1 - (g ⟨r - 1 - u1.val, by omega⟩).val ≤ l - 1 - (g ⟨r - 1 - u2.val, by omega⟩).val
            have h1 : (⟨r - 1 - u2.val, by omega⟩ : Fin r) ≤ ⟨r - 1 - u1.val, by omega⟩ := Fin.mk_le_mk.mpr (by have := Fin.mk_le_mk.mp h; omega)
            have h2 := g.le_iff_le.mpr h1; omega⟩
    have hsum_f : ∑ u : Fin r, (l - 1 - (g u).val) ≤ s8m_eSum q (s + k') t := by
      have h1 : ∑ u : Fin r, (l - 1 - (g u).val) = ∑ u : Fin r, (f u).val :=
        Finset.sum_bij (fun u _ => (⟨r - 1 - u.val, by omega⟩ : Fin r))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun u _ => ⟨⟨r - 1 - u.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun u _ => by dsimp only [f, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]; congr 3; exact Fin.ext (by dsimp; omega))
      rw [h1]
      have hl_eq : l = q - (s + k') := by omega
      have hr_eq : r = t - (s + k') + 1 := by omega
      have hws := s8m_wedge_sum_le (q := q) (l := s + k') (r := t) (by omega) (by omega)
        ((Fin.castOrderIso hr_eq.symm).toOrderEmbedding.trans
          (f.trans (Fin.castOrderIso hl_eq).toOrderEmbedding))
      have hrew : ∑ u : Fin (t - (s + k') + 1),
          (((Fin.castOrderIso hr_eq.symm).toOrderEmbedding.trans
            (f.trans (Fin.castOrderIso hl_eq).toOrderEmbedding)) u).val = ∑ u : Fin r, (f u).val :=
        Finset.sum_bij (fun u _ => Fin.cast hr_eq.symm u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
          (fun u _ => ⟨Fin.cast hr_eq u, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hrew] at hws; exact hws
    have hprod_Q : ∏ u : Fin r, gsSqQ B (a + (l - r) + u.val) (by omega) ≤
        (136 / 100 : ℚ) ^ (s8m_eSum q (s + k') t) * gsSqQ B (a + l - 1) (by omega) ^ r := by
      have h1 : ∏ u : Fin r, gsSqQ Bl (a + (g u).val) (by omega) ≤
          (136 / 100 : ℚ) ^ (∑ u : Fin r, (l - 1 - (g u).val)) * gsSqQ Bl (a + l - 1) (by omega) ^ r := by
        calc ∏ u : Fin r, gsSqQ Bl (a + (g u).val) (by omega)
            ≤ ∏ u : Fin r, ((136 / 100 : ℚ) ^ (l - 1 - (g u).val) * gsSqQ Bl (a + l - 1) (by omega)) :=
              Finset.prod_le_prod₀ (fun u _ => (bStar_props Bl hdetl _ _).2.1.le) fun u _ => hhi_u u
          _ = (136 / 100 : ℚ) ^ (∑ u : Fin r, (l - 1 - (g u).val)) * gsSqQ Bl (a + l - 1) (by omega) ^ r := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← heq_l] at h1
      exact hg.trans (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsum_f)
        (pow_nonneg (bStar_props B hdet _ _).2.1.le r)))
    have hprod_R : ∏ u : Fin r, (gsSqQ B (a + (l - r) + u.val) (by omega) : ℝ) ≤
        (136 / 100 : ℝ) ^ (s8m_eSum q (s + k') t) * (gsSqQ B (a + l - 1) (by omega) : ℝ) ^ r := by
      have := (Rat.cast_le (K := ℝ)).mpr hprod_Q; push_cast at this; exact this
    have hlog := Real.log_le_log (Finset.prod_pos fun u _ => by exact_mod_cast (bStar_props B hdet _ _).2.1) hprod_R
    rw [Real.log_prod (fun u _ => (by exact_mod_cast (bStar_props B hdet _ _).2.1 : (0 : ℝ) < _).ne'),
        Real.log_mul (by positivity) (pow_pos (by exact_mod_cast (bStar_props B hdet _ _).2.1) r).ne',
        Real.log_pow, Real.log_pow] at hlog
    have hsum_x : -(∑ u : Fin r, Real.log (gsSqQ B (a + (l - r) + u.val) (by omega) : ℝ)) =
        x k' + ∑ u ∈ Finset.Icc (k' + 1) d, x u := by
      have h0 : ∑ u : Fin r, (-Real.log (gsSqQ B (a + (l - r) + u.val) (by omega) : ℝ)) = ∑ u ∈ Finset.Icc k' d, x u :=
        Finset.sum_bij (fun u _ => d - u.val)
          (fun u _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a _ b _ h => Fin.ext (by omega))
          (fun u hu => ⟨⟨d - u, by have := Finset.mem_Icc.mp hu; omega⟩, Finset.mem_univ _, by have := Finset.mem_Icc.mp hu; dsimp only; omega⟩)
          (fun u _ => by dsimp only [x]; rw [dite_eq_left (by omega)]; congr 4; omega)
      rw [← Finset.sum_neg_distrib, h0,
          show Finset.Icc k' d = insert k' (Finset.Icc (k' + 1) d) by ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hx_k : Real.log (gsSqQ B (a + l - 1) (by omega) : ℝ) = -x k' := by
      dsimp only [x]; rw [dite_eq_left (by omega), neg_neg]; congr 3; omega
    have hr_cast : (r : ℝ) = ((d - k' : Nat) : ℝ) + 1 := by dsimp only [r]; push_cast; ring
    rw [hr_cast, hx_k] at hlog
    linarith only [hlog, hsum_x]
  have htel := s8m_telescope_id hd1 x
  have hsum_le : x 0 - x d ≤ (s8m_A_rat q s t : ℝ) * Real.log (136 / 100 : ℝ) := by
    rw [← htel]
    have h0 := mul_le_mul_of_nonneg_left (hstep 0 (by omega)) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have hk : ∑ k' ∈ Finset.Ico 1 d, (1 / (((d - k' : Nat) : ℝ) * ((d - k' + 1 : Nat) : ℝ))) *
          (((d - k' : Nat) : ℝ) * x k' - ∑ u ∈ Finset.Icc (k' + 1) d, x u) ≤
        ∑ k' ∈ Finset.Ico 1 d, (1 / (((d - k' : Nat) : ℝ) * ((d - k' + 1 : Nat) : ℝ))) *
          ((s8m_eSum q (s + k') t : ℝ) * Real.log (136 / 100 : ℝ)) :=
      Finset.sum_le_sum fun k' hk' => mul_le_mul_of_nonneg_left (hstep k' (Finset.mem_Ico.mp hk').2) (by positivity)
    refine (add_le_add h0 hk).trans_eq ?_
    unfold s8m_A_rat; rw [hts_eq]
    simp only [Nat.add_zero, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_sum, Finset.sum_mul, add_mul]
    simp_rw [← mul_assoc]
  have hAbnd := s8m_A_rat_bounds hst ht12
  have hL : Real.exp (x 0 - x d) = (gsSqQ B (a + m - 1) (by omega) : ℝ) / (gsSqQ B (a + m_hi - 1) (by omega) : ℝ) := by
    dsimp only [x]; rw [dite_eq_left (Nat.zero_le d), dite_eq_left le_rfl]
    have h1 : gsSqQ B (a + (m_hi - 1 - 0)) (by omega) = gsSqQ B (a + m_hi - 1) (by omega) := by congr 1; omega
    have h2 : gsSqQ B (a + (m_hi - 1 - d)) (by omega) = gsSqQ B (a + m - 1) (by omega) := by congr 1; omega
    rw [h1, h2, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Real.exp_sub,
        Real.exp_log (by exact_mod_cast (bStar_props B hdet (a + m - 1) (by omega)).2.1),
        Real.exp_log (by exact_mod_cast (bStar_props B hdet (a + m_hi - 1) (by omega)).2.1)]
  have hgsq : (0 : ℝ) < (gsSqQ B (a + m_hi - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet (a + m_hi - 1) (by omega)).2.1
  constructor
  · have hA_le : (s8m_A_rat q s t : ℝ) ≤ 552 / 7 := by
      have hQ : s8m_A_rat q s t ≤ 552 / 7 := (s8m_A_mono_q hq28 hst).trans hAbnd.1
      have hR := (Rat.cast_le (K := ℝ)).mpr hQ; push_cast at hR; exact hR
    have hexp := Real.exp_le_exp.mpr (hsum_le.trans (mul_le_mul_of_nonneg_right hA_le hlog136))
    have hR : Real.exp ((552 / 7 : ℝ) * Real.log (136 / 100 : ℝ)) = (136 / 100 : ℝ) ^ (552 / 7 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hL, hR] at hexp
    have hfinalR : (gsSqQ B (a + m - 1) (by omega) : ℝ) ≤ (2 : ℝ) ^ 35 * (gsSqQ B (a + m_hi - 1) (by omega) : ℝ) :=
      (div_le_iff₀ hgsq).mp (hexp.trans s8m_pow_136_552_le)
    exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hfinalR)
  · have hA_net : (s8m_A_rat q s t : ℝ) ≤ (d : ℝ) + 73 := by
      have hQ : s8m_A_rat q s t - (d : ℚ) ≤ 73 := by
        rw [← hts_eq]; exact (sub_le_sub_right (s8m_A_mono_q hq28 hst) _).trans hAbnd.2.1
      have hR := (Rat.cast_le (K := ℝ)).mpr hQ; push_cast at hR; linarith only [hR]
    have hexp := Real.exp_le_exp.mpr (hsum_le.trans (mul_le_mul_of_nonneg_right hA_net hlog136))
    have hR : Real.exp (((d : ℝ) + 73) * Real.log (136 / 100 : ℝ)) = (136 / 100 : ℝ) ^ d * (136 / 100 : ℝ) ^ 73 := by
      rw [add_mul, Real.exp_add, ← Real.log_pow (136 / 100 : ℝ) d, Real.exp_log (by positivity),
          show (73 : ℝ) * Real.log (136 / 100 : ℝ) = Real.log ((136 / 100 : ℝ) ^ 73) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    have h73 : (136 / 100 : ℝ) ^ 73 ≤ (2 : ℝ) ^ 33 := by
      have h1 : (1 : ℝ) ≤ (1002 / 1000 : ℝ) ^ 5 := one_le_pow₀ (by norm_num)
      calc (136 / 100 : ℝ) ^ 73 = (136 / 100 : ℝ) ^ 73 * 1 := (mul_one _).symm
        _ ≤ (136 / 100 : ℝ) ^ 73 * (1002 / 1000 : ℝ) ^ 5 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 : ℝ) ^ 33 := s8m_pow_136_73_1002_le
    rw [hL, hR] at hexp
    have hdiv : (gsSqQ B (a + m - 1) (by omega) : ℝ) / (gsSqQ B (a + m_hi - 1) (by omega) : ℝ) ≤ (2 : ℝ) ^ 33 * (136 / 100 : ℝ) ^ d :=
      hexp.trans ((mul_le_mul_of_nonneg_left h73 (by positivity)).trans_eq (by ring))
    have hfinalR : (gsSqQ B (a + m - 1) (by omega) : ℝ) ≤ (2 : ℝ) ^ 33 * (136 / 100 : ℝ) ^ d * (gsSqQ B (a + m_hi - 1) (by omega) : ℝ) :=
      (div_le_iff₀ hgsq).mp hdiv
    exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hfinalR)

/-- **Dual Wedge Telescope (`S8Primal28`):**
Specialized corollary at `m_hi = q`: `gsSqQ B (a + m - 1) ≤ 2^35 * gsSqQ B (a + q - 1)`. -/
theorem step0_wedge_telescope_dual {k a q m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (haq : a + q ≤ k) (hq28 : q ≤ 28)
    (hm16 : 16 ≤ m) (hmq : m < q)
    (hwit : ∀ l (_ : m < l) (_ : l ≤ q), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a l B_lll B ∧
      (∀ r (hr : r + 1 < l), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ B (a + l - 1) (by omega) = gsSqQ B_lll (a + l - 1) (by omega)) :
    gsSqQ B (a + m - 1) (by omega) ≤ (2 : ℚ) ^ 35 * gsSqQ B (a + q - 1) (by omega) :=
  (step0_wedge_telescope_dual_gen hdet haq hq28 hm16 hmq le_rfl hwit).1

/-- **Codimension-1 Primal Interlacing (`S8Dual28` Loop 2, sub-block version):**
If `gsSq (rowToCol B) a ≤ (1002/1000) * fpProjQForm B0 a q y` for ALL nonzero `y`,
and `SameRowBlock a q B0 B`, then for EVERY `B'` fixing `< a + 1` with `B'[a + 1]` in `span_ℤ(B[0..a+q))`:
`gsSqQ B a ≤ (136 / 100) * gsSqQ B' (a + 1)`! -/
theorem step0_codim1_primal_interlace_sub {k a q : Nat} {B0 B B' : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hq2 : 2 ≤ q) (haq : a + q ≤ k)
    (hblk0 : SameRowBlock a q B0 B)
    (hfix' : ∀ i : Fin k, i.val < a + 1 → B' i = B i)
    (hspan1 : ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
      ∀ col : Fin k, B' ⟨a + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col)
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      gsSq (rowToCol B) a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B0 a q haq y : ℝ)) :
    gsSqQ B a (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B' (a + 1) (by omega) := by
  have hfixL : ∀ l (hl : l < a), bStar B' l (by omega) = bStar B0 l (by omega) := by
    intro l; induction l using Nat.strong_induction_on with
    | ind l ihl =>
      intro hl; funext col; rw [bStar, bStar]; dsimp only
      have hB'0 : B' ⟨l, by omega⟩ = B0 ⟨l, by omega⟩ :=
        (hfix' ⟨l, by omega⟩ (by dsimp only; omega)).trans (hblk0.fixLeft ⟨l, by omega⟩ hl)
      rw [congrFun hB'0 col]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrt : (fun t => (B' ⟨l, by omega⟩ t : ℚ)) = fun t => (B0 ⟨l, by omega⟩ t : ℚ) := funext fun t => by
        rw [congrFun hB'0 t]
      rw [ihl u.val u.isLt (by omega), hrt]
  have hfix_a : bStar B' a (by omega) = bStar B a (by omega) := by
    have hpre : ∀ l (hl : l ≤ a), bStar B' l (by omega) = bStar B l (by omega) := by
      intro l; induction l using Nat.strong_induction_on with
      | ind l ihl =>
        intro hl; funext col; rw [bStar, bStar]; dsimp only
        rw [congrFun (hfix' ⟨l, by omega⟩ (by dsimp only; omega)) col]; congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hrt : (fun t => (B' ⟨l, by omega⟩ t : ℚ)) = fun t => (B ⟨l, by omega⟩ t : ℚ) := funext fun t => by
          rw [congrFun (hfix' ⟨l, by omega⟩ (by dsimp only; omega)) t]
        rw [ihl u.val u.isLt (by omega), hrt]
    exact hpre a le_rfl
  set mu : ℚ := gsMuQ B' (a + 1) a (by omega) (by omega)
  set c : Int := -round mu
  -- Form integer combination v = B'[a + 1] + c * B'[a], write in B0[0..a+q)
  have hspan_B1_B0 : ∃ c1 : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c1 j = 0) ∧
      ∀ col : Fin k, B' ⟨a + 1, by omega⟩ col = ∑ j : Fin k, c1 j * B0 j col := by
    obtain ⟨d, hd0, hd⟩ := hspan1
    have hrow : ∀ j : Fin k, ∃ e : Fin k → Int, (j.val < a + q → ∀ u : Fin k, a + q ≤ u.val → e u = 0) ∧
        ∀ col : Fin k, B j col = ∑ u : Fin k, e u * B0 u col := fun j => by
      by_cases hja : j.val < a
      · exact ⟨fun u => if u = j then 1 else 0, fun _ u hu => ite_eq_right (fun h => by subst h; omega), fun col => by
          rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [ite_eq_right hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, one_mul]; exact congrFun (hblk0.fixLeft j hja) col⟩
      · by_cases hjq : j.val < a + q
        · obtain ⟨e, he0, he⟩ := hblk0.spanBlock j (by omega) hjq; exact ⟨e, fun _ => he0, he⟩
        · exact ⟨fun u => if u = j then 1 else 0, fun h => absurd h hjq, fun col => by
            rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [ite_eq_right hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, one_mul]; exact congrFun (hblk0.fixRight j (by omega)) col⟩
    choose E hE0 hE using hrow
    refine ⟨fun u => ∑ j : Fin k, d j * E j u, fun u hu => Finset.sum_eq_zero fun j _ => ?_, fun col => ?_⟩
    · by_cases hjq : a + q ≤ j.val
      · rw [hd0 j hjq, zero_mul]
      · rw [hE0 j (by omega) u hu, mul_zero]
    · rw [hd col]; simp_rw [hE _ col, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  obtain ⟨c1, hc1_0, hc1⟩ := hspan_B1_B0
  obtain ⟨c0, hc0_0, hc0_B⟩ := hblk0.spanBlock ⟨a, by omega⟩ le_rfl (by dsimp only; omega)
  have hc0 : ∀ col : Fin k, B' ⟨a, by omega⟩ col = ∑ j : Fin k, c0 j * B0 j col := fun col => by
    rw [congrFun (hfix' ⟨a, by omega⟩ (by dsimp only; omega)) col]; exact hc0_B col
  let y : Nat → Int := fun t => if ht : t < q then c1 ⟨a + t, by omega⟩ + c * c0 ⟨a + t, by omega⟩ else 0
  -- Projection of v = B'[a+1] + c * B'[a] orthogonal to B0[0..a-1] equals bStar B' (a+1) + (mu + c) * bStar B' a!
  let pv : Fin k → ℚ := fun col => bStar B' (a + 1) (by omega) col + (mu + (c : ℚ)) * bStar B' a (by omega) col
  have hpv_norm : gsDot pv pv = gsSqQ B' (a + 1) (by omega) + (mu + (c : ℚ)) ^ 2 * gsSqQ B a (by omega) := by
    have horth : gsDot (bStar B' (a + 1) (by omega)) (bStar B' a (by omega)) = 0 :=
      (bStar_props B' hdet' (a + 1) (by omega)).1 a (by omega)
    have horth' : gsDot (bStar B' a (by omega)) (bStar B' (a + 1) (by omega)) = 0 := by
      unfold gsDot; rw [Finset.sum_congr rfl fun t _ => mul_comm _ _]; exact horth
    unfold gsDot at horth horth' ⊢; unfold gsSqQ gsDot
    dsimp only [pv]; rw [hfix_a]
    have hsum : ∀ col : Fin k,
        (bStar B' (a + 1) (by omega) col + (mu + (c : ℚ)) * bStar B a (by omega) col) *
        (bStar B' (a + 1) (by omega) col + (mu + (c : ℚ)) * bStar B a (by omega) col) =
        bStar B' (a + 1) (by omega) col * bStar B' (a + 1) (by omega) col +
        (mu + (c : ℚ)) * (bStar B' (a + 1) (by omega) col * bStar B a (by omega) col) +
        (mu + (c : ℚ)) * (bStar B a (by omega) col * bStar B' (a + 1) (by omega) col) +
        (mu + (c : ℚ)) ^ 2 * (bStar B a (by omega) col * bStar B a (by omega) col) := fun _ => by ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfix_a] at horth horth'
    rw [horth, horth']; ring
  -- Also gsDot pv pv = fpProjQForm B0 a q haq y!
  have hpv_eq_qform : gsDot pv pv = fpProjQForm B0 a q haq y := by
    -- Compute coefficient of bStar B0 (a + r) in pv via gsDot pv (bStar B0 (a + r))
    have hcoeff : ∀ r (hr : r < q), gsDot pv (bStar B0 (a + r) (by omega)) =
        ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B0 (a + t) (a + r) (by omega) (by omega) else 0) *
          gsSqQ B0 (a + r) (by omega) := fun r hr => by
      have hpv_sub : ∀ col, pv col = ((B' ⟨a + 1, by omega⟩ col : ℚ) + (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ)) -
          ∑ u : Fin a, (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) *
            bStar B0 u.val (by omega) col := fun col => by
        have h1 := row_eq_bStar_add_sum B' (by omega : a + 1 < k) col
        have h0 := row_eq_bStar_add_sum B' (by omega : a < k) col
        rw [Fin.sum_univ_castSucc] at h1
        have hs1 : ∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B' u.val (by omega) col =
            ∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col :=
          Finset.sum_congr rfl fun u _ => by rw [hfixL u.val u.isLt]
        have hs0 : ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B' u.val (by omega) col =
            ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B0 u.val (by omega) col :=
          Finset.sum_congr rfl fun u _ => by rw [hfixL u.val u.isLt]
        have hcomb : ∑ u : Fin a, (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) * bStar B0 u.val (by omega) col =
            (∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col) +
            (c : ℚ) * (∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B0 u.val (by omega) col) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        have h0c : (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ) = (c : ℚ) * bStar B' a (by omega) col +
            (c : ℚ) * ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B' u.val (by omega) col := by
          rw [h0, mul_add]
        dsimp only [pv, mu]; simp only [Fin.val_castSucc, Fin.val_last] at h1
        rw [hs1] at h1; rw [hs0] at h0c; rw [hcomb]; linarith only [h1, h0c]
      unfold gsDot; simp_rw [hpv_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
      have hz : ∑ u : Fin a, ∑ col : Fin k,
          (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) *
            bStar B0 u.val (by omega) col * bStar B0 (a + r) (by omega) col = 0 :=
        Finset.sum_eq_zero fun u _ => by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          have h := (bStar_props B0 hdet0 (a + r) (by omega)).1 u.val (by omega); unfold gsDot at h
          rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
      rw [hz, sub_zero]
      have hv_exp : ∀ col, (B' ⟨a + 1, by omega⟩ col : ℚ) + (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ) =
          ∑ j : Fin k, ((c1 j + c * c0 j : Int) : ℚ) * (B0 j col : ℚ) := fun col => by
        rw [hc1 col, hc0 col]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hv_exp, Finset.sum_mul]; rw [Finset.sum_comm]
      calc ∑ j : Fin k, ∑ col : Fin k, ((c1 j + c * c0 j : Int) : ℚ) * (B0 j col : ℚ) * bStar B0 (a + r) (by omega) col
          = ∑ t ∈ Finset.Ico r q, (if ht : t < q then (y t : ℚ) * gsDot (fun col => (B0 ⟨a + t, by omega⟩ col : ℚ)) (bStar B0 (a + r) (by omega)) else 0) := by
            symm
            calc ∑ t ∈ Finset.Ico r q, (if ht : t < q then (y t : ℚ) * gsDot (fun col => (B0 ⟨a + t, by omega⟩ col : ℚ)) (bStar B0 (a + r) (by omega)) else 0)
                = ∑ j ∈ Finset.univ.filter (fun j : Fin k => a + r ≤ j.val ∧ j.val < a + q),
                    ((c1 j + c * c0 j : Int) : ℚ) * gsDot (fun col => (B0 j col : ℚ)) (bStar B0 (a + r) (by omega)) :=
                  Finset.sum_bij (fun t ht => (⟨a + t, by have := (Finset.mem_Ico.mp ht).2; omega⟩ : Fin k))
                    (fun t ht => by have := Finset.mem_Ico.mp ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
                    (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
                    (fun j hj => ⟨j.val - a, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, by have := (Finset.mem_filter.mp hj).2; omega⟩,
                      Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
                    (fun t ht => by have ht2 := (Finset.mem_Ico.mp ht).2; rw [dite_eq_left ht2]; dsimp only [y]; rw [dite_eq_left ht2])
              _ = ∑ j : Fin k, ((c1 j + c * c0 j : Int) : ℚ) * gsDot (fun col => (B0 j col : ℚ)) (bStar B0 (a + r) (by omega)) := by
                  rw [← Finset.sum_subset (Finset.subset_univ _)]
                  intro j _ hj
                  have hout : j.val < a + r ∨ a + q ≤ j.val := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj; exact hj
                  rcases hout with hlt | hge
                  · change _ * gsDot (fun col => (B0 ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B0 (a + r) (by omega)) = 0
                    rw [gsDot_row_bStar_of_lt hdet0 hlt (by omega), mul_zero]
                  · rw [hc1_0 j hge, hc0_0 j hge, mul_zero, add_zero, Int.cast_zero, zero_mul]
              _ = _ := Finset.sum_congr rfl fun j _ => by simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
        _ = _ := by
            rw [show Finset.Ico r q = insert r (Finset.Ico (r + 1) q) by ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), dite_eq_left hr, gsDot_row_bStar_self hdet0 (by omega),
                add_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
            rw [dite_eq_left ht2, dite_eq_left ht2, mul_assoc]; congr 1
            unfold gsDot; have hrow := row_eq_bStar_add_sum B0 (by omega : a + t < k)
            simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
            have h0 : ∑ col : Fin k, bStar B0 (a + t) (by omega) col * bStar B0 (a + r) (by omega) col = 0 :=
              (bStar_props B0 hdet0 (a + t) (by omega)).1 (a + r) (by omega)
            rw [h0, zero_add, Finset.sum_eq_single (⟨a + r, by omega⟩ : Fin (a + t))]
            · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
            · intro u _ hne; simp_rw [mul_assoc, ← Finset.mul_sum]
              have hne' : u.val ≠ a + r := fun h => hne (Fin.ext h)
              have horth : ∑ col : Fin k, bStar B0 u.val (by omega) col * bStar B0 (a + r) (by omega) col = 0 := by
                rcases (by omega : u.val < a + r ∨ a + r < u.val) with h1' | h1'
                · have h := (bStar_props B0 hdet0 (a + r) (by omega)).1 u.val h1'; unfold gsDot at h
                  rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
                · exact (bStar_props B0 hdet0 u.val (by omega)).1 (a + r) h1'
              rw [horth, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
    -- Express pv as ∑_{r < q} α_r bStar B0 (a + r) and take its squared norm!
    let α : Nat → ℚ := fun r => if hr : r < q then (y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B0 (a + t) (a + r) (by omega) (by omega) else 0 else 0
    have hpv_exp : pv = fun col => ∑ r : Fin q, α r.val * bStar B0 (a + r.val) (by omega) col := by
      let diff : Fin k → ℚ := fun col => pv col - ∑ r : Fin q, α r.val * bStar B0 (a + r.val) (by omega) col
      have hdo : ∀ l (hl : l < k), gsDot diff (bStar B0 l hl) = 0 := fun l hl => by
        by_cases hin : a ≤ l ∧ l < a + q
        · set r := l - a
          have hr : r < q := by omega
          have h1 := hcoeff r hr
          have h2 : gsDot (fun col => ∑ r' : Fin q, α r'.val * bStar B0 (a + r'.val) (by omega) col) (bStar B0 (a + r) (by omega)) =
              α r * gsSqQ B0 (a + r) (by omega) := by
            unfold gsDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_eq_single ⟨r, hr⟩]
            · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
            · intro r' _ hne; simp_rw [mul_assoc, ← Finset.mul_sum]
              have hne' : r'.val ≠ r := fun h => hne (Fin.ext h)
              have horth : ∑ col : Fin k, bStar B0 (a + r'.val) (by omega) col * bStar B0 (a + r) (by omega) col = 0 := by
                rcases (by omega : r'.val < r ∨ r < r'.val) with h1' | h1'
                · have h := (bStar_props B0 hdet0 (a + r) (by omega)).1 (a + r'.val) (by omega); unfold gsDot at h
                  rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
                · exact (bStar_props B0 hdet0 (a + r'.val) (by omega)).1 (a + r) (by omega)
              rw [horth, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have heq : a + r = l := by omega
          unfold gsDot at h1 h2 ⊢; dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
          have hα : α r = (y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B0 (a + t) (a + r) (by omega) (by omega) else 0 := by
            dsimp only [α]; rw [dite_eq_left hr]
          rw [← hα] at h1
          have h1' : ∑ col : Fin k, pv col * bStar B0 l hl col = α r * gsSqQ B0 (a + r) (by omega) := by
            simpa only [heq] using h1
          have h2' : ∑ col : Fin k, (∑ r' : Fin q, α r'.val * bStar B0 (a + r'.val) (by omega) col) * bStar B0 l hl col = α r * gsSqQ B0 (a + r) (by omega) := by
            simpa only [heq] using h2
          linarith only [h1', h2']
        · unfold gsDot; dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
          have h2 : ∑ col : Fin k, (∑ r' : Fin q, α r'.val * bStar B0 (a + r'.val) (by omega) col) * bStar B0 l hl col = 0 := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun r' _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
            have horth : ∑ col : Fin k, bStar B0 (a + r'.val) (by omega) col * bStar B0 l hl col = 0 := by
              rcases (by omega : l < a + r'.val ∨ a + r'.val < l) with h1' | h1'
              · exact (bStar_props B0 hdet0 (a + r'.val) (by omega)).1 l h1'
              · have h := (bStar_props B0 hdet0 l hl).1 (a + r'.val) h1'; unfold gsDot at h
                rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
            rw [horth, mul_zero]
          have h1 : ∑ col : Fin k, pv col * bStar B0 l hl col = 0 := by
            rcases (by omega : l < a ∨ a + q ≤ l) with hlt | hge
            · dsimp only [pv]; rw [← hfixL l hlt]
              simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              have h1a : ∑ x : Fin k, bStar B' (a + 1) (by omega) x * bStar B' l (by omega) x = 0 :=
                (bStar_props B' hdet' (a + 1) (by omega)).1 l (by omega)
              have h1b : ∑ i : Fin k, bStar B' a (by omega) i * bStar B' l (by omega) i = 0 :=
                (bStar_props B' hdet' a (by omega)).1 l hlt
              rw [h1a, h1b]; ring
            · -- pv is in span(B0[0..a+q)), orthogonal to bStar B0 l (l ≥ a+q)
              have h1' : ∀ col, pv col = ((B' ⟨a + 1, by omega⟩ col : ℚ) + (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ)) -
                  ∑ u : Fin a, (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) *
                    bStar B0 u.val (by omega) col := fun col => by
                have ha1 := row_eq_bStar_add_sum B' (by omega : a + 1 < k) col
                have ha0 := row_eq_bStar_add_sum B' (by omega : a < k) col
                rw [Fin.sum_univ_castSucc] at ha1
                have hs1 : ∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B' u.val (by omega) col =
                    ∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col :=
                  Finset.sum_congr rfl fun u _ => by rw [hfixL u.val u.isLt]
                have hs0 : ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B' u.val (by omega) col =
                    ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B0 u.val (by omega) col :=
                  Finset.sum_congr rfl fun u _ => by rw [hfixL u.val u.isLt]
                have hcomb : ∑ u : Fin a, (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) * bStar B0 u.val (by omega) col =
                    (∑ u : Fin a, gsMuQ B' (a + 1) u.val (by omega) (by omega) * bStar B0 u.val (by omega) col) +
                    (c : ℚ) * (∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B0 u.val (by omega) col) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
                have ha0c : (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ) = (c : ℚ) * bStar B' a (by omega) col +
                    (c : ℚ) * ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B' u.val (by omega) col := by
                  rw [ha0, mul_add]
                dsimp only [pv, mu]; simp only [Fin.val_castSucc, Fin.val_last] at ha1
                rw [hs1] at ha1; rw [hs0] at ha0c; rw [hcomb]; linarith only [ha1, ha0c]
              simp_rw [h1', sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
              rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
              have hz2 : ∑ u : Fin a, ∑ col : Fin k,
                  (gsMuQ B' (a + 1) u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B' a u.val (by omega) (by omega)) *
                    bStar B0 u.val (by omega) col * bStar B0 l hl col = 0 :=
                Finset.sum_eq_zero fun u _ => by
                  simp_rw [mul_assoc, ← Finset.mul_sum]
                  have h := (bStar_props B0 hdet0 l hl).1 u.val (by omega); unfold gsDot at h
                  rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
              have hz1 : ∑ col : Fin k, ((B' ⟨a + 1, by omega⟩ col : ℚ) + (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ)) * bStar B0 l hl col = 0 := by
                have hv_exp : ∀ col, (B' ⟨a + 1, by omega⟩ col : ℚ) + (c : ℚ) * (B' ⟨a, by omega⟩ col : ℚ) =
                    ∑ j : Fin k, ((c1 j + c * c0 j : Int) : ℚ) * (B0 j col : ℚ) := fun col => by
                  rw [hc1 col, hc0 col]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun j _ => by ring
                simp_rw [hv_exp, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_eq_zero fun j _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
                by_cases hj : a + q ≤ j.val
                · rw [hc1_0 j hj, hc0_0 j hj, mul_zero, add_zero, Int.cast_zero, zero_mul]
                · change _ * gsDot (fun col => (B0 ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B0 l hl) = 0
                  rw [gsDot_row_bStar_of_lt hdet0 (by omega) hl, mul_zero]
              rw [hz1, hz2, sub_zero]
          rw [h1, h2, sub_zero]
      have hdz : diff = 0 := by
        have hmul0 : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).mulVec diff = 0 := by
          funext j; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
          have hrow := row_eq_bStar_add_sum B0 j.isLt
          simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
          have h1 : ∑ col : Fin k, bStar B0 j.val j.isLt col * diff col = 0 := by
            have := hdo j.val j.isLt; unfold gsDot at this; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact this
          have h2 : ∑ u : Fin j.val, ∑ col : Fin k, gsMuQ B0 j.val u.val j.isLt (by omega) * bStar B0 u.val (by omega) col * diff col = 0 :=
            Finset.sum_eq_zero fun u _ => by
              simp_rw [mul_assoc, ← Finset.mul_sum]
              have := hdo u.val (by omega); unfold gsDot at this; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, this, mul_zero]
          rw [h1, h2, add_zero]
        have hdetQ : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).det ≠ 0 := by
          have hcast : (Matrix.of (fun r c : Fin k => (B0 r c : ℚ))).det = ((Matrix.of B0).det : ℚ) :=
            (RingHom.map_det (Int.castRingHom ℚ) (Matrix.of B0)).symm
          rw [hcast]; exact_mod_cast hdet0
        have hinv := congrArg ((Matrix.of (fun r c : Fin k => (B0 r c : ℚ)))⁻¹.mulVec) hmul0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ), Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
        exact hinv
      funext col; have h0 := congrFun hdz col; dsimp only [diff, Pi.zero_apply] at h0; linarith only [h0]
    rw [hpv_exp]; unfold gsDot fpProjQForm
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ r : Fin q, ∑ col : Fin k, ∑ r' : Fin q, (α r.val * bStar B0 (a + r.val) (by omega) col) * (α r'.val * bStar B0 (a + r'.val) (by omega) col)
        = ∑ r : Fin q, α r.val ^ 2 * gsSqQ B0 (a + r.val) (by omega) := by
          refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm, Finset.sum_eq_single r]
          · calc ∑ col : Fin k, α r.val * bStar B0 (a + r.val) (by omega) col * (α r.val * bStar B0 (a + r.val) (by omega) col)
                = α r.val ^ 2 * ∑ col : Fin k, bStar B0 (a + r.val) (by omega) col * bStar B0 (a + r.val) (by omega) col := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
              _ = α r.val ^ 2 * gsSqQ B0 (a + r.val) (by omega) := rfl
          · intro r' _ hne
            have horth : ∑ col : Fin k, bStar B0 (a + r.val) (by omega) col * bStar B0 (a + r'.val) (by omega) col = 0 := by
              have hne' : r.val ≠ r'.val := fun h => hne (Fin.ext h.symm)
              rcases (by omega : r.val < r'.val ∨ r'.val < r.val) with h1' | h1'
              · have h := (bStar_props B0 hdet0 (a + r'.val) (by omega)).1 (a + r.val) (by omega); unfold gsDot at h
                rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
              · exact (bStar_props B0 hdet0 (a + r.val) (by omega)).1 (a + r'.val) (by omega)
            calc ∑ col : Fin k, α r.val * bStar B0 (a + r.val) (by omega) col * (α r'.val * bStar B0 (a + r'.val) (by omega) col)
                = α r.val * α r'.val * ∑ col : Fin k, bStar B0 (a + r.val) (by omega) col * bStar B0 (a + r'.val) (by omega) col := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
              _ = 0 := by rw [horth, mul_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
      _ = ∑ r ∈ Finset.range q, if hr : r < q then gsSqQ B0 (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (y t : ℚ) * gsMuQ B0 (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0 := by
          exact Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.mpr r.isLt)
            (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun r _ => by dsimp only [α]; rw [dite_eq_left r.isLt, dite_eq_left r.isLt, mul_comm])
  have hy_nz : ∃ t < q, y t ≠ 0 := by
    by_contra hall; push Not at hall
    have hq0 : fpProjQForm B0 a q haq y = 0 := by
      unfold fpProjQForm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr' := Finset.mem_range.mp hr; rw [dite_eq_left hr', hall r hr', Int.cast_zero, zero_add]
      rw [Finset.sum_eq_zero (fun t ht => by
        have ht' := (Finset.mem_Ico.mp ht).2; rw [dite_eq_left ht', hall t ht', Int.cast_zero, zero_mul])]
      ring
    have hpos : 0 < gsSqQ B' (a + 1) (by omega) := (bStar_props B' hdet' (a + 1) (by omega)).2.1
    have hnn : 0 ≤ (mu + (c : ℚ)) ^ 2 * gsSqQ B a (by omega) := mul_nonneg (sq_nonneg _) (bStar_props B hdet a (by omega)).2.1.le
    linarith only [hpv_norm, hpv_eq_qform, hq0, hpos, hnn]
  have hminQ : gsSqQ B a (by omega) ≤ (1002 / 1000 : ℚ) * (gsSqQ B' (a + 1) (by omega) + (mu + (c : ℚ)) ^ 2 * gsSqQ B a (by omega)) := by
    have hR := hmin y hy_nz
    rw [gsSq_rowToCol_eq_gsSqQ B hdet (by omega), ← hpv_eq_qform, hpv_norm] at hR
    exact Rat.cast_le (K := ℝ).mp (by simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hR)
  have hmu_sq : (mu + (c : ℚ)) ^ 2 ≤ 1 / 4 := by
    have hr := abs_sub_round mu
    have hfrac : |mu + (c : ℚ)| ≤ 1 / 2 := by dsimp only [c]; push_cast; rwa [show mu + -(round mu : ℚ) = mu - (round mu : ℚ) by ring]
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hfrac 2).trans_eq (by norm_num)
  have hmul : (mu + (c : ℚ)) ^ 2 * gsSqQ B a (by omega) ≤ (1 / 4 : ℚ) * gsSqQ B a (by omega) :=
    mul_le_mul_of_nonneg_right hmu_sq (bStar_props B hdet a (by omega)).2.1.le
  linarith only [hminQ, hmul, (bStar_props B' hdet' (a + 1) (by omega)).2.1]

/-- Corollary of `step0_codim1_primal_interlace_sub` for `SameRowBlock`. -/
theorem step0_codim1_primal_interlace {k a q : Nat} {B0 B B' : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hq2 : 2 ≤ q) (haq : a + q ≤ k)
    (hblk0 : SameRowBlock a q B0 B) (hblk' : SameRowBlock (a + 1) (q - 1) B B')
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      gsSq (rowToCol B) a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B0 a q haq y : ℝ)) :
    gsSqQ B a (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B' (a + 1) (by omega) :=
  step0_codim1_primal_interlace_sub hdet0 hdet hdet' hq2 haq hblk0 hblk'.fixLeft
    (by
      obtain ⟨c, hc0, hc⟩ := hblk'.spanBlock ⟨a + 1, by omega⟩ le_rfl (by dsimp only; omega)
      exact ⟨c, fun j hj => hc0 j (by omega), hc⟩)
    hmin

/-- **Codimension-1 Dual Interlacing (`S8Primal28` Loop 2, `m ≤ 16`):**
If `1 ≤ (1002/1000) * ‖dualVecOfU B0 a q z‖^2 * gsSq (rowToCol B) (a + q - 1)` for ALL nonzero `z`
(from `step0_dualSvpRaw_tight`), and `SameRowBlock a q B0 B`, then for EVERY `B'` with
`SameRowBlock a (q - 1) B B'`:
`gsSqQ B' (a + q - 2) ≤ (4008 / 2998) * gsSqQ B (a + q - 1)`! -/
theorem step0_codim1_dual_interlace {k a q : Nat} {B0 B B' : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hq2 : 2 ≤ q) (haq : a + q ≤ k)
    (hblk0 : SameRowBlock a q B0 B) (hblk' : SameRowBlock a (q - 1) B B')
    (hmin : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (1 : ℝ) ≤ (1002 / 1000 : ℝ) * (∑ c : Fin k, dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2) *
        gsSq (rowToCol B) (a + (q - 1))) :
    gsSqQ B' (a + q - 2) (by omega) ≤ (4008 / 2998 : ℚ) * gsSqQ B (a + q - 1) (by omega) := by
  -- Use the dual vector of B' at index (a + q - 2) plus c * (dual vector of B' at index (a + q - 1))!
  have hblk_all : SameRowBlock a q B0 B' :=
    step0_sameRowBlock_trans hblk0 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk')
  have hgs_last_eq : gsSqQ B' (a + q - 1) (by omega) = gsSqQ B (a + q - 1) (by omega) :=
    step0_gsSq_eq_outside_block hdet hdet' hblk' (by omega) (by omega) (Or.inr (by omega))
  -- Write B0[a + r] as integer combo of B'[0..a+q) via step0_sameRowBlock_symm
  have hsym := step0_sameRowBlock_symm hdet0 haq hblk_all
  have hspan0 : ∀ r : Fin q, ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
      ∀ col : Fin k, B0 ⟨a + r.val, by omega⟩ col = ∑ j : Fin k, c j * B' j col :=
    fun r => hsym.spanBlock ⟨a + r.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  choose cInv hcInv0 hcInv using hspan0
  -- Choose integer shift c = -round(-gsMuQ B' (a+q-1) (a+q-2)) so the dual vector has |coord| ≤ 1/2
  set mu : ℚ := gsMuQ B' (a + q - 1) (a + q - 2) (by omega) (by omega)
  set c : Int := round mu
  -- Define dual coordinates u_r = ⟨B0[a + r], w⟩ ∈ ℤ where w = b^*_{B', q-2}/‖b^*_{B', q-2}‖^2 + (c - mu) * b^*_{B', q-1}/‖b^*_{B', q-1}‖^2
  -- Actually: ⟨B'[a + s], w⟩ = 0 for s < q - 2, = 1 for s = q - 2, = mu + (c - mu) = c for s = q - 1!!
  let uZ : Fin q → Int := fun r => cInv r ⟨a + q - 2, by omega⟩ + c * cInv r ⟨a + q - 1, by omega⟩
  let z : Nat → Int := fun t => if ht : t < q then uZ ⟨q - 1 - t, by omega⟩ else 0
  let w : Fin k → ℝ := fun col =>
    (bStar B' (a + q - 2) (by omega) col : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
    ((c : ℝ) - (mu : ℝ)) * ((bStar B' (a + q - 1) (by omega) col : ℝ) / (gsSqQ B' (a + q - 1) (by omega) : ℝ))
  -- Verify dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ)) = w!
  -- Wait: dualVecOfU B0 a q haq u is the unique vector in span(bStar B0 (a..a+q-1)) with ⟨B0[a+r], v⟩ = u r!
  have hfixL : ∀ l (hl : l < a), bStar B' l (by omega) = bStar B0 l (by omega) := by
    intro l; induction l using Nat.strong_induction_on with
    | ind l ihl =>
      intro hl; funext col; rw [bStar, bStar]; dsimp only
      rw [congrFun (hblk_all.fixLeft ⟨l, by omega⟩ hl) col]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrt : (fun t => (B' ⟨l, by omega⟩ t : ℚ)) = fun t => (B0 ⟨l, by omega⟩ t : ℚ) := funext fun t => by
        rw [congrFun (hblk_all.fixLeft ⟨l, by omega⟩ hl) t]
      rw [ihl u.val u.isLt (by omega), hrt]
  have hdot_B' : ∀ j : Fin k, j.val < a + q →
      ∑ col : Fin k, (B' j col : ℝ) * w col =
        if j.val = a + q - 2 then 1 else if j.val = a + q - 1 then (c : ℝ) else 0 := fun j hj => by
    have hq2_pos : (0 : ℝ) < (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 2) (by omega)).2.1
    have hq1_pos : (0 : ℝ) < (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 1) (by omega)).2.1
    dsimp only [w]
    have hsplit_w : ∑ col : Fin k, (B' j col : ℝ) *
        ((bStar B' (a + q - 2) (by omega) col : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
          ((c : ℝ) - (mu : ℝ)) * ((bStar B' (a + q - 1) (by omega) col : ℝ) / (gsSqQ B' (a + q - 1) (by omega) : ℝ))) =
        (∑ col : Fin k, (B' j col : ℝ) * (bStar B' (a + q - 2) (by omega) col : ℝ)) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
        (∑ col : Fin k, (B' j col : ℝ) * ((c : ℝ) - (mu : ℝ)) * (bStar B' (a + q - 1) (by omega) col : ℝ)) / (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun col _ => by ring
    rw [hsplit_w]
    have hsum1 : ∑ col : Fin k, (B' j col : ℝ) * (bStar B' (a + q - 2) (by omega) col : ℝ) =
        (gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 2) (by omega)) : ℝ) := by unfold gsDot; push_cast; rfl
    have hsum2 : ∑ col : Fin k, (B' j col : ℝ) * ((c : ℝ) - (mu : ℝ)) * (bStar B' (a + q - 1) (by omega) col : ℝ) =
        ((c : ℝ) - (mu : ℝ)) * (gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 1) (by omega)) : ℝ) := by
      unfold gsDot; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
    rw [hsum1, hsum2]
    by_cases h1 : j.val = a + q - 2
    · rw [ite_eq_left h1]
      have hself : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 2) (by omega)) = gsSqQ B' (a + q - 2) (by omega) := by
        simpa only [show j = ⟨a + q - 2, by omega⟩ from Fin.ext h1] using gsDot_row_bStar_self hdet' (by omega : a + q - 2 < k)
      have hlt : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 1) (by omega)) = 0 := by
        simpa only [show j = ⟨a + q - 2, by omega⟩ from Fin.ext h1] using gsDot_row_bStar_of_lt hdet' (by omega : a + q - 2 < a + q - 1) (by omega)
      rw [hself, hlt, Rat.cast_zero, mul_zero, zero_div, add_zero, div_self hq2_pos.ne']
    · rw [ite_eq_right h1]
      by_cases h2 : j.val = a + q - 1
      · rw [ite_eq_left h2]
        have hself : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 1) (by omega)) = gsSqQ B' (a + q - 1) (by omega) := by
          simpa only [show j = ⟨a + q - 1, by omega⟩ from Fin.ext h2] using gsDot_row_bStar_self hdet' (by omega : a + q - 1 < k)
        have hmu_dot : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 2) (by omega)) = mu * gsSqQ B' (a + q - 2) (by omega) := by
          have hj_eq : (fun col => (B' j col : ℚ)) = fun col => (B' ⟨a + q - 1, by omega⟩ col : ℚ) :=
            funext fun col => by congr 2; exact Fin.ext h2
          rw [hj_eq]; unfold gsDot; have hrow := row_eq_bStar_add_sum B' (by omega : a + q - 1 < k)
          simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
          have h0 : ∑ col : Fin k, bStar B' (a + q - 1) (by omega) col * bStar B' (a + q - 2) (by omega) col = 0 :=
            (bStar_props B' hdet' (a + q - 1) (by omega)).1 (a + q - 2) (by omega)
          rw [h0, zero_add, Finset.sum_eq_single (⟨a + q - 2, by omega⟩ : Fin (a + q - 1))]
          · simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
          · intro u _ hne; simp_rw [mul_assoc, ← Finset.mul_sum]
            have hne' : u.val ≠ a + q - 2 := fun h => hne (Fin.ext h)
            have horth : ∑ col : Fin k, bStar B' u.val (by omega) col * bStar B' (a + q - 2) (by omega) col = 0 := by
              have h := (bStar_props B' hdet' (a + q - 2) (by omega)).1 u.val (by omega); unfold gsDot at h
              rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
            rw [horth, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hself, hmu_dot, Rat.cast_mul, mul_div_cancel_right₀ _ hq2_pos.ne', mul_div_cancel_right₀ _ hq1_pos.ne']; ring
      · rw [ite_eq_right h2]
        have hlt1 : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 2) (by omega)) = 0 :=
          gsDot_row_bStar_of_lt hdet' (by omega) (by omega)
        have hlt2 : gsDot (fun col => (B' j col : ℚ)) (bStar B' (a + q - 1) (by omega)) = 0 :=
          gsDot_row_bStar_of_lt hdet' (by omega) (by omega)
        rw [hlt1, hlt2, Rat.cast_zero, mul_zero, zero_div, zero_div, add_zero]
  have hdot_B0 : ∀ r : Fin q, ∑ col : Fin k, (B0 ⟨a + r.val, by omega⟩ col : ℝ) * w col = (uZ r : ℝ) := fun r => by
    have hexp : ∀ col, (B0 ⟨a + r.val, by omega⟩ col : ℝ) = ∑ j : Fin k, (cInv r j : ℝ) * (B' j col : ℝ) := fun col => by
      rw [hcInv r col]; simp only [Int.cast_sum, Int.cast_mul]
    simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_comm]
    have hsplit : ∑ j : Fin k, ∑ col : Fin k, (cInv r j : ℝ) * (B' j col : ℝ) * w col =
        (cInv r ⟨a + q - 2, by omega⟩ : ℝ) * 1 + (cInv r ⟨a + q - 1, by omega⟩ : ℝ) * (c : ℝ) := by
      have hterm : ∀ j : Fin k, ∑ col : Fin k, (cInv r j : ℝ) * (B' j col : ℝ) * w col =
          if j = ⟨a + q - 2, by omega⟩ then (cInv r ⟨a + q - 2, by omega⟩ : ℝ) * 1
          else if j = ⟨a + q - 1, by omega⟩ then (cInv r ⟨a + q - 1, by omega⟩ : ℝ) * (c : ℝ) else 0 := fun j => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        by_cases hj : j.val < a + q
        · rw [hdot_B' j hj]
          by_cases h1 : j.val = a + q - 2
          · have hjeq : j = ⟨a + q - 2, by omega⟩ := Fin.ext h1; rw [ite_eq_left h1, ite_eq_left hjeq, hjeq]
          · by_cases h2 : j.val = a + q - 1
            · have hjeq : j = ⟨a + q - 1, by omega⟩ := Fin.ext h2
              have hne2 : j ≠ ⟨a + q - 2, by omega⟩ := fun h => h1 (congrArg Fin.val h)
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hne2, ite_eq_left hjeq, hjeq]
            · simp only [h1, h2, ↓reduceIte, mul_zero,
                show ¬j = ⟨a + q - 2, by omega⟩ from fun h => h1 (congrArg Fin.val h),
                show ¬j = ⟨a + q - 1, by omega⟩ from fun h => h2 (congrArg Fin.val h)]
        · rw [hcInv0 r j (by omega), Int.cast_zero, zero_mul]
          simp only [show ¬j = ⟨a + q - 2, by omega⟩ from fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega),
            show ¬j = ⟨a + q - 1, by omega⟩ from fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega), ↓reduceIte]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a + q - 2, by omega⟩ : Fin k)), ite_eq_left rfl,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ (⟨a + q - 1, by omega⟩ : Fin k)⟩)]
      simp only [show ¬(⟨a + q - 1, by omega⟩ : Fin k) = ⟨a + q - 2, by omega⟩ by intro h; have := congrArg Fin.val h; dsimp at this; omega, ↓reduceIte]
      have hz : ∑ x ∈ (Finset.univ.erase (⟨a + q - 2, by omega⟩ : Fin k)).erase ⟨a + q - 1, by omega⟩,
          (if x = ⟨a + q - 2, by omega⟩ then (cInv r ⟨a + q - 2, by omega⟩ : ℝ) * 1
           else if x = ⟨a + q - 1, by omega⟩ then (cInv r ⟨a + q - 1, by omega⟩ : ℝ) * (c : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have ⟨h2, h1'⟩ := Finset.mem_erase.mp hx
          have h1 := (Finset.mem_erase.mp h1').1
          simp only [h1, h2, ↓reduceIte]
      rw [hz, add_zero]
    rw [hsplit]; dsimp only [uZ]; push_cast; ring
  -- Show dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ)) = w via uniqueness in span(bStar B0 (a..a+q-1))!
  have hdual_eq : dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ)) = w := by
    let v0 := dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ))
    let diff : Fin k → ℝ := fun col => v0 col - w col
    have hdo : ∀ l (hl : l < k), ∑ col : Fin k, diff col * (bStar B0 l hl col : ℝ) = 0 := fun l hl => by
      -- First check orthogonality against B0[l] for l < a + q, and against bStar B0 l for l ≥ a + q!
      by_cases hge : a + q ≤ l
      · dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hv : ∑ col : Fin k, v0 col * (bStar B0 l hl col : ℝ) = 0 := by
          dsimp only [v0, dualVecOfU]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          simp_rw [dite_eq_left hi', mul_assoc, ← Finset.mul_sum]
          have h := (bStar_props B0 hdet0 l hl).1 (a + i) (by omega); unfold gsDot at h
          have hR : ∑ col : Fin k, (bStar B0 (a + i) (by omega) col : ℝ) * (bStar B0 l hl col : ℝ) = 0 := by
            have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact this
          rw [hR, mul_zero]
        have hw : ∑ col : Fin k, w col * (bStar B0 l hl col : ℝ) = 0 := by
          -- bStar B' (a+q-2) and (a+q-1) lie in span(B'[0..a+q)) = span(B0[0..a+q)), orthogonal to bStar B0 l!
          have hsp : ∀ s (hs : s < a + q), ∑ col : Fin k, (bStar B' s (by omega) col : ℝ) * (bStar B0 l hl col : ℝ) = 0 := by
            intro s; induction s using Nat.strong_induction_on with
            | ind s ihs =>
              intro hs
              have hrow := row_eq_bStar_add_sum B' (by omega : s < k)
              have hBs : ∑ col : Fin k, (B' ⟨s, by omega⟩ col : ℝ) * (bStar B0 l hl col : ℝ) = 0 := by
                by_cases hsa : s < a
                · rw [show B' ⟨s, by omega⟩ = B0 ⟨s, by omega⟩ from hblk_all.fixLeft ⟨s, by omega⟩ hsa]
                  have h := gsDot_row_bStar_of_lt hdet0 (by omega : s < l) hl; unfold gsDot at h
                  have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this; exact this
                · obtain ⟨cs, hcs0, hcs⟩ := hblk_all.spanBlock ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                  have hexp : ∀ col, (B' ⟨s, by omega⟩ col : ℝ) = ∑ j : Fin k, (cs j : ℝ) * (B0 j col : ℝ) := fun col => by
                    rw [hcs col]; simp only [Int.cast_sum, Int.cast_mul]
                  simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_eq_zero fun j _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
                  by_cases hj : a + q ≤ j.val
                  · rw [hcs0 j hj, Int.cast_zero, zero_mul]
                  · have h := gsDot_row_bStar_of_lt hdet0 (by omega : j.val < l) hl; unfold gsDot at h
                    have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this; rw [this, mul_zero]
              have hsub : ∀ col, (bStar B' s (by omega) col : ℝ) = (B' ⟨s, by omega⟩ col : ℝ) -
                  ∑ u : Fin s, (gsMuQ B' s u.val (by omega) (by omega) : ℝ) * (bStar B' u.val (by omega) col : ℝ) := fun col => by
                have := congrArg (Rat.cast (K := ℝ)) (hrow col); push_cast at this; linarith only [this]
              simp_rw [hsub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
              rw [Finset.sum_comm (s := Finset.univ (α := Fin k)), hBs,
                  Finset.sum_eq_zero fun u _ => by simp_rw [mul_assoc, ← Finset.mul_sum, ihs u.val u.isLt (by omega), mul_zero],
                  sub_zero]
          dsimp only [w]
          have hsplit_wl : ∑ col : Fin k,
              ((bStar B' (a + q - 2) (by omega) col : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
                ((c : ℝ) - (mu : ℝ)) * ((bStar B' (a + q - 1) (by omega) col : ℝ) / (gsSqQ B' (a + q - 1) (by omega) : ℝ))) *
                (bStar B0 l hl col : ℝ) =
              (∑ col : Fin k, (bStar B' (a + q - 2) (by omega) col : ℝ) * (bStar B0 l hl col : ℝ)) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
              (((c : ℝ) - (mu : ℝ)) / (gsSqQ B' (a + q - 1) (by omega) : ℝ)) *
                (∑ col : Fin k, (bStar B' (a + q - 1) (by omega) col : ℝ) * (bStar B0 l hl col : ℝ)) := by
            rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun col _ => by ring
          rw [hsplit_wl, hsp (a + q - 2) (by omega), hsp (a + q - 1) (by omega), zero_div, mul_zero, add_zero]
        rw [hv, hw, sub_zero]
      · -- l < a + q: show ∑ col, diff col * B0[l] col = 0 for all l < a + q, then strong induction on l!
        -- Prove for all l < a + q simultaneously by strong induction!
        have hlt_all : ∀ l' (hl' : l' < a + q), ∑ col : Fin k, diff col * (bStar B0 l' (by omega) col : ℝ) = 0 := by
          intro l'; induction l' using Nat.strong_induction_on with
          | ind l' ihl' =>
            intro hl'
            have hrow := row_eq_bStar_add_sum B0 (by omega : l' < k)
            have hsub : ∀ col, (bStar B0 l' (by omega) col : ℝ) = (B0 ⟨l', by omega⟩ col : ℝ) -
                ∑ u : Fin l', (gsMuQ B0 l' u.val (by omega) (by omega) : ℝ) * (bStar B0 u.val (by omega) col : ℝ) := fun col => by
              have := congrArg (Rat.cast (K := ℝ)) (hrow col); push_cast at this; linarith only [this]
            simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
            have hsum0 : ∑ u : Fin l', ∑ col : Fin k,
                diff col * ((gsMuQ B0 l' u.val (by omega) (by omega) : ℝ) * (bStar B0 u.val (by omega) col : ℝ)) = 0 :=
              Finset.sum_eq_zero fun u _ => by
                calc ∑ col : Fin k, diff col * ((gsMuQ B0 l' u.val (by omega) (by omega) : ℝ) * (bStar B0 u.val (by omega) col : ℝ))
                    = (gsMuQ B0 l' u.val (by omega) (by omega) : ℝ) * ∑ col : Fin k, diff col * (bStar B0 u.val (by omega) col : ℝ) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
                  _ = 0 := by rw [ihl' u.val u.isLt (by omega), mul_zero]
            rw [hsum0, sub_zero]
            dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
            by_cases hla : l' < a
            · have hv : ∑ col : Fin k, v0 col * (B0 ⟨l', by omega⟩ col : ℝ) = 0 :=
                (dualVecOfU_dot_row haq hdet0 (fun r => (z (q - 1 - r) : ℝ))).1 ⟨l', by omega⟩ hla
              have hw : ∑ col : Fin k, w col * (B0 ⟨l', by omega⟩ col : ℝ) = 0 := by
                rw [Finset.sum_congr rfl fun col _ => mul_comm _ _,
                    show B0 ⟨l', by omega⟩ = B' ⟨l', by omega⟩ from (hblk_all.fixLeft ⟨l', by omega⟩ hla).symm,
                    hdot_B' ⟨l', by omega⟩ hl']
                simp only [show l' ≠ a + q - 2 by omega, show l' ≠ a + q - 1 by omega, ↓reduceIte]
              rw [hv, hw, sub_zero]
            · set r := l' - a
              have hv : ∑ col : Fin k, v0 col * (B0 ⟨l', by omega⟩ col : ℝ) = (uZ ⟨r, by omega⟩ : ℝ) := by
                have h1 := (dualVecOfU_dot_row haq hdet0 (fun r' => (z (q - 1 - r') : ℝ))).2 r (by omega)
                rw [show (⟨l', by omega⟩ : Fin k) = ⟨a + r, by omega⟩ from Fin.ext (by dsimp; omega), h1]
                dsimp only [z]; rw [dite_eq_left (by omega)]
                congr 2; exact Fin.ext (by dsimp; omega)
              have hw : ∑ col : Fin k, w col * (B0 ⟨l', by omega⟩ col : ℝ) = (uZ ⟨r, by omega⟩ : ℝ) := by
                rw [Finset.sum_congr rfl fun col _ => mul_comm _ _,
                    show (⟨l', by omega⟩ : Fin k) = ⟨a + r, by omega⟩ from Fin.ext (by dsimp; omega)]
                exact hdot_B0 ⟨r, by omega⟩
              rw [hv, hw, sub_self]
        exact hlt_all l (by omega)
    have hdz : diff = 0 := by
      have hmul0 : (Matrix.of (fun r c : Fin k => (B0 r c : ℝ))).mulVec diff = 0 := by
        funext j; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        have hrow := row_eq_bStar_add_sum B0 j.isLt
        have hrowR : ∀ col, (B0 j col : ℝ) = (bStar B0 j.val j.isLt col : ℝ) +
            ∑ u : Fin j.val, (gsMuQ B0 j.val u.val j.isLt (by omega) : ℝ) * (bStar B0 u.val (by omega) col : ℝ) := fun col => by
          have := congrArg (Rat.cast (K := ℝ)) (hrow col); push_cast at this; exact this
        simp_rw [hrowR, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have h1 : ∑ col : Fin k, (bStar B0 j.val j.isLt col : ℝ) * diff col = 0 := by
          rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact hdo j.val j.isLt
        have h2 : ∑ u : Fin j.val, ∑ col : Fin k, (gsMuQ B0 j.val u.val j.isLt (by omega) : ℝ) * (bStar B0 u.val (by omega) col : ℝ) * diff col = 0 :=
          Finset.sum_eq_zero fun u _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum, show ∑ col : Fin k, (bStar B0 u.val (by omega) col : ℝ) * diff col =
              ∑ col : Fin k, diff col * (bStar B0 u.val (by omega) col : ℝ) from Finset.sum_congr rfl fun col _ => mul_comm _ _,
              hdo u.val (by omega), mul_zero]
        rw [h1, h2, add_zero]
      have hdetR : (Matrix.of (fun r c : Fin k => (B0 r c : ℝ))).det ≠ 0 := by
        have hcast : (Matrix.of (fun r c : Fin k => (B0 r c : ℝ))).det = ((Matrix.of B0).det : ℝ) :=
          (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of B0)).symm
        rw [hcast]; exact_mod_cast hdet0
      have hinv := congrArg ((Matrix.of (fun r c : Fin k => (B0 r c : ℝ)))⁻¹.mulVec) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetR), Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    funext col; have h0 := congrFun hdz col; dsimp only [diff, Pi.zero_apply] at h0; linarith only [h0]
  -- Compute ‖w‖^2 = 1/gsSqQ B' (a+q-2) + (c - mu)^2 / gsSqQ B' (a+q-1)
  have hw_sq : ∑ col : Fin k, w col ^ 2 =
      1 / (gsSqQ B' (a + q - 2) (by omega) : ℝ) + ((c : ℝ) - (mu : ℝ)) ^ 2 / (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by
    have horth : ∑ col : Fin k, (bStar B' (a + q - 2) (by omega) col : ℝ) * (bStar B' (a + q - 1) (by omega) col : ℝ) = 0 := by
      have h := (bStar_props B' hdet' (a + q - 1) (by omega)).1 (a + q - 2) (by omega); unfold gsDot at h
      have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this
      rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact this
    have hsq2 : ∑ col : Fin k, (bStar B' (a + q - 2) (by omega) col : ℝ) ^ 2 = (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by
      have h : ∑ col : Fin k, bStar B' (a + q - 2) (by omega) col ^ 2 = gsSqQ B' (a + q - 2) (by omega) := by
        unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
      have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this; exact this
    have hsq1 : ∑ col : Fin k, (bStar B' (a + q - 1) (by omega) col : ℝ) ^ 2 = (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by
      have h : ∑ col : Fin k, bStar B' (a + q - 1) (by omega) col ^ 2 = gsSqQ B' (a + q - 1) (by omega) := by
        unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
      have := congrArg (Rat.cast (K := ℝ)) h; push_cast at this; exact this
    have hp2 : (0 : ℝ) < (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 2) (by omega)).2.1
    have hp1 : (0 : ℝ) < (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 1) (by omega)).2.1
    dsimp only [w]
    have hexp : ∀ col : Fin k,
        ((bStar B' (a + q - 2) (by omega) col : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) +
         ((c : ℝ) - (mu : ℝ)) * ((bStar B' (a + q - 1) (by omega) col : ℝ) / (gsSqQ B' (a + q - 1) (by omega) : ℝ))) ^ 2 =
        (1 / (gsSqQ B' (a + q - 2) (by omega) : ℝ) ^ 2) * (bStar B' (a + q - 2) (by omega) col : ℝ) ^ 2 +
        (2 * ((c : ℝ) - (mu : ℝ)) / ((gsSqQ B' (a + q - 2) (by omega) : ℝ) * (gsSqQ B' (a + q - 1) (by omega) : ℝ))) *
          ((bStar B' (a + q - 2) (by omega) col : ℝ) * (bStar B' (a + q - 1) (by omega) col : ℝ)) +
        (((c : ℝ) - (mu : ℝ)) ^ 2 / (gsSqQ B' (a + q - 1) (by omega) : ℝ) ^ 2) * (bStar B' (a + q - 1) (by omega) col : ℝ) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq2, horth, hsq1]; field_simp [hp2.ne', hp1.ne']; ring
  have hz_nz : ∃ t < q, z t ≠ 0 := by
    by_contra hall; push Not at hall
    have hw0 : ∑ col : Fin k, w col ^ 2 = 0 := by
      rw [← hdual_eq]
      refine Finset.sum_eq_zero fun col _ => ?_
      have h0 : dualVecOfU B0 a q haq (fun r => (z (q - 1 - r) : ℝ)) col = 0 := by
        -- All inputs z (q - 1 - r) = 0 for r < q -> dualVecOfU = 0!
        have heq : (fun r => if hr : r < q then (z (q - 1 - r) : ℝ) else 0) = fun _ => (0 : ℝ) := funext fun r => by
          split_ifs with hr
          · rw [hall (q - 1 - r) (by omega), Int.cast_zero]
          · rfl
        have hdot0 : ∀ r (hr : r < q), ∑ c' : Fin k, (B0 ⟨a + r, by omega⟩ c' : ℝ) * w c' = 0 := fun r hr => by
          rw [hdot_B0 ⟨r, hr⟩]
          have h := hall (q - 1 - r) (by omega)
          dsimp only [z] at h; rw [dite_eq_left (by omega)] at h
          have hidx : (⟨q - 1 - (q - 1 - r), by omega⟩ : Fin q) = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at h; rw [h, Int.cast_zero]
        -- Since w = dualVecOfU and ⟨B0[a+r], w⟩ = 0, w is orthogonal to B'[a+q-2], contradicting ⟨B'[a+q-2], w⟩ = 1!
        exfalso
        have h1 := hdot_B' ⟨a + q - 2, by omega⟩ (by dsimp only; omega)
        simp only [↓reduceIte] at h1
        obtain ⟨cb, hcb0, hcb⟩ := hblk_all.spanBlock ⟨a + q - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hsum0 : ∑ col' : Fin k, (B' ⟨a + q - 2, by omega⟩ col' : ℝ) * w col' = 0 := by
          have hex : ∀ col', (B' ⟨a + q - 2, by omega⟩ col' : ℝ) = ∑ j : Fin k, (cb j : ℝ) * (B0 j col' : ℝ) := fun col' => by
            rw [hcb col']; simp only [Int.cast_sum, Int.cast_mul]
          simp_rw [hex, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
          by_cases hja : j.val < a
          · rw [show B0 j = B' j from (hblk_all.fixLeft j hja).symm, hdot_B' j (by omega)]
            simp only [show j.val ≠ a + q - 2 by omega, show j.val ≠ a + q - 1 by omega, ↓reduceIte, mul_zero]
          · by_cases hjq : a + q ≤ j.val
            · rw [hcb0 j hjq, Int.cast_zero, zero_mul]
            · have := hdot0 (j.val - a) (by omega)
              rw [show (⟨a + (j.val - a), by omega⟩ : Fin k) = j from Fin.ext (by dsimp; omega)] at this
              rw [this, mul_zero]
        linarith only [h1, hsum0]
      rw [h0, zero_pow (by decide)]
    have hp2 : (0 : ℝ) < (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 2) (by omega)).2.1
    have hp1 : (0 : ℝ) < (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 1) (by omega)).2.1
    have hpos : 0 < 1 / (gsSqQ B' (a + q - 2) (by omega) : ℝ) + ((c : ℝ) - (mu : ℝ)) ^ 2 / (gsSqQ B' (a + q - 1) (by omega) : ℝ) :=
      add_pos_of_pos_of_nonneg (one_div_pos.mpr hp2) (div_nonneg (sq_nonneg _) hp1.le)
    linarith only [hw0, hw_sq, hpos]
  have hminR := hmin z hz_nz
  have hgs_eq : gsSqQ B (a + (q - 1)) (by omega) = gsSqQ B' (a + q - 1) (by omega) :=
    (show gsSqQ B (a + (q - 1)) (by omega) = gsSqQ B (a + q - 1) (by omega) by congr 1; omega).trans hgs_last_eq.symm
  rw [hdual_eq, hw_sq, gsSq_rowToCol_eq_gsSqQ B hdet (by omega), hgs_eq] at hminR
  have hcm : ((c : ℝ) - (mu : ℝ)) ^ 2 ≤ 1 / 4 := by
    have hr := abs_sub_round mu
    have hR : |(c : ℝ) - (mu : ℝ)| ≤ 1 / 2 := by
      have h1 := (Rat.cast_le (K := ℝ)).mpr hr; push_cast at h1
      rwa [abs_sub_comm] at h1
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hR 2).trans_eq (by norm_num)
  have hp2 : (0 : ℝ) < (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 2) (by omega)).2.1
  have hp1 : (0 : ℝ) < (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B' hdet' (a + q - 1) (by omega)).2.1
  have hmul : (1 : ℝ) ≤ (1002 / 1000 : ℝ) * ((gsSqQ B' (a + q - 1) (by omega) : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) + 1 / 4) := by
    have hrew : (1 / (gsSqQ B' (a + q - 2) (by omega) : ℝ) + ((c : ℝ) - (mu : ℝ)) ^ 2 / (gsSqQ B' (a + q - 1) (by omega) : ℝ)) *
        (gsSqQ B' (a + q - 1) (by omega) : ℝ) =
        (gsSqQ B' (a + q - 1) (by omega) : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) + ((c : ℝ) - (mu : ℝ)) ^ 2 := by
      field_simp [hp2.ne', hp1.ne']
    rw [mul_assoc, hrew] at hminR
    exact hminR.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcm) (by norm_num : (0 : ℝ) ≤ 1002 / 1000))
  have hdiv : (2998 / 4008 : ℝ) ≤ (gsSqQ B' (a + q - 1) (by omega) : ℝ) / (gsSqQ B' (a + q - 2) (by omega) : ℝ) := by linarith only [hmul]
  have hR : (gsSqQ B' (a + q - 2) (by omega) : ℝ) ≤ (4008 / 2998 : ℝ) * (gsSqQ B' (a + q - 1) (by omega) : ℝ) := by
    have h1 := (le_div_iff₀ hp2).mp hdiv; linarith only [h1]
  rw [hgs_last_eq] at hR
  exact Rat.cast_le (K := ℝ).mp (by simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hR)

-- =====================================================================
-- Section 4: Non-Monotonic `G`-Envelope (`step0GEnv`) for `S8Primal28` & `S8Dual28`
-- =====================================================================

/-- Exact per-index `G`-envelope on `[a, a + len)`:
- `< a`: equals `G_orig r`
- `a ≤ r < a + len`: `sup'_{s ∈ [a, r]} (G_orig a * gsSqQ B s / ((136/100)^(r - s) * gsSqQ B r))`
- `≥ a + len`: equals `2^33 * G_orig a` (so `step0GEnv k = 2^33 * G_orig a`!). -/
noncomputable def step0GEnv {k : Nat} (B : Fin k → Fin k → Int) (a len : Nat) (halen : a + len ≤ k)
    (G_orig : Nat → ℚ) (r : Nat) : ℚ :=
  if hlt : r < a then G_orig r
  else if hq : r < a + len then
    (Finset.Icc a r).sup' ⟨r, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ fun s =>
      if hs : s < k then G_orig a * gsSqQ B s hs / ((136 / 100 : ℚ) ^ (r - s) * gsSqQ B r (by omega)) else 0
  else (2 : ℚ) ^ 33 * G_orig a

theorem step0GEnv_lt {k a len r : Nat} {B : Fin k → Fin k → Int} (halen : a + len ≤ k)
    {G_orig : Nat → ℚ} (hr : r < a) :
    step0GEnv B a len halen G_orig r = G_orig r := by
  unfold step0GEnv; rw [dite_eq_left hr]

theorem step0GEnv_ge_end {k a len r : Nat} {B : Fin k → Fin k → Int} (halen : a + len ≤ k)
    {G_orig : Nat → ℚ} (hr : a + len ≤ r) :
    step0GEnv B a len halen G_orig r = (2 : ℚ) ^ 33 * G_orig a := by
  unfold step0GEnv; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem step0GEnv_ge_Ga {k a len r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (halen : a + len ≤ k) {G_orig : Nat → ℚ}
    (hGa_nn : 0 ≤ G_orig a) (hr : a ≤ r) :
    G_orig a ≤ step0GEnv B a len halen G_orig r := by
  unfold step0GEnv; rw [dite_eq_right (by omega)]
  split_ifs with hq
  · have hmem : r ∈ Finset.Icc a r := Finset.mem_Icc.mpr ⟨hr, le_rfl⟩
    have hle := Finset.le_sup' (f := fun s => if hs : s < k then G_orig a * gsSqQ B s hs / ((136 / 100 : ℚ) ^ (r - s) * gsSqQ B r (by omega)) else 0) hmem
    rw [dite_eq_left (by omega : r < k), Nat.sub_self, pow_zero, one_mul,
        mul_div_cancel_right₀ _ (bStar_props B hdet r (by omega)).2.1.ne'] at hle
    exact hle
  · have : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
    nlinarith only [hGa_nn, this]

theorem step0GEnv_le_top {k a len r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (halen : a + len ≤ k) {G_orig : Nat → ℚ}
    (hGa_nn : 0 ≤ G_orig a) (hG_le : ∀ u ≤ k, G_orig u ≤ G_orig k) (hG_const : ∀ u, a ≤ u → G_orig u = G_orig a)
    (hrk : r ≤ k)
    (hrel : ∀ s u (_ : a ≤ s) (_ : s ≤ u) (_ : u < a + len),
      gsSqQ B s (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B u (by omega)) :
    step0GEnv B a len halen G_orig r ≤ (2 : ℚ) ^ 33 * G_orig a := by
  unfold step0GEnv
  split_ifs with hlt hq
  · have h1 : G_orig r ≤ G_orig a := by rw [← hG_const k (by omega)]; exact hG_le r hrk
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hGa_nn, h2]
  · refine Finset.sup'_le _ _ fun s hs => ?_
    have ⟨hsa, hsr⟩ := Finset.mem_Icc.mp hs
    rw [dite_eq_left (by omega : s < k)]
    have hden_pos : (0 : ℚ) < (136 / 100 : ℚ) ^ (r - s) * gsSqQ B r (by omega) :=
      mul_pos (by positivity) (bStar_props B hdet r (by omega)).2.1
    rw [div_le_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left (hrel s r hsa hsr hq) hGa_nn
    linarith only [h1]
  · exact le_rfl

theorem step0GEnv_lov {k a len r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (halen : a + len ≤ k) {G_orig : Nat → ℚ}
    (hr_a : a ≤ r) (hr1 : r + 1 < a + len) :
    gsSqQ B r (by omega) * step0GEnv B a len halen G_orig r ≤
      (136 / 100 : ℚ) * gsSqQ B (r + 1) (by omega) * step0GEnv B a len halen G_orig (r + 1) := by
  unfold step0GEnv
  rw [dite_eq_right (by omega), dite_eq_left (by omega : r < a + len),
      dite_eq_right (by omega), dite_eq_left hr1]
  have hr_pos := (bStar_props B hdet r (by omega)).2.1
  have hr1_pos := (bStar_props B hdet (r + 1) (by omega)).2.1
  rw [mul_comm (gsSqQ B r _), ← le_div_iff₀ hr_pos]
  refine Finset.sup'_le _ _ fun s hs => ?_
  have ⟨hsa, hsr⟩ := Finset.mem_Icc.mp hs
  rw [dite_eq_left (by omega : s < k)]
  have hmem : s ∈ Finset.Icc a (r + 1) := Finset.mem_Icc.mpr ⟨hsa, by omega⟩
  have hle := Finset.le_sup' (f := fun s' => if hs' : s' < k then G_orig a * gsSqQ B s' hs' / ((136 / 100 : ℚ) ^ (r + 1 - s') * gsSqQ B (r + 1) (by omega)) else 0) hmem
  rw [dite_eq_left (by omega : s < k)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℚ) ≤ (136 / 100 : ℚ) * gsSqQ B (r + 1) (by omega))
  have hsub : r + 1 - s = (r - s) + 1 := by omega
  have hsimp : (136 / 100 : ℚ) * gsSqQ B (r + 1) (by omega) *
      (G_orig a * gsSqQ B s (by omega) / ((136 / 100 : ℚ) ^ (r + 1 - s) * gsSqQ B (r + 1) (by omega))) =
      G_orig a * gsSqQ B s (by omega) / (136 / 100 : ℚ) ^ (r - s) := by
    rw [hsub, pow_succ]; field_simp [hr1_pos.ne']
  rw [hsimp] at hmul
  rw [le_div_iff₀ hr_pos]
  calc G_orig a * gsSqQ B s (by omega) / ((136 / 100 : ℚ) ^ (r - s) * gsSqQ B r (by omega)) * gsSqQ B r (by omega)
      = G_orig a * gsSqQ B s (by omega) / (136 / 100 : ℚ) ^ (r - s) := by field_simp [hr_pos.ne']
    _ ≤ _ := hmul

theorem step0GEnv_congr_prefix {k a len1 len2 r : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hl1 : a + len1 ≤ k) (hl2 : a + len2 ≤ k) {G_orig : Nat → ℚ}
    (hr1 : r < a + len1) (hr2 : r < a + len2)
    (hfix : ∀ i (hi : i < k), i ≤ r → B2 ⟨i, hi⟩ = B1 ⟨i, hi⟩) :
    step0GEnv B2 a len2 hl2 G_orig r = step0GEnv B1 a len1 hl1 G_orig r := by
  unfold step0GEnv
  by_cases hra : r < a
  · rw [dite_eq_left hra, dite_eq_left hra]
  · rw [dite_eq_right hra, dite_eq_right hra, dite_eq_left hr2, dite_eq_left hr1]
    refine Finset.sup'_congr _ rfl fun s hs => ?_
    have ⟨_, hsr⟩ := Finset.mem_Icc.mp hs
    rw [dite_eq_left (by omega : s < k), dite_eq_left (by omega : s < k),
        step0_gsSq_congr_prefix hdet1 hdet2 (by omega : s < k) (fun i hi his => hfix i hi (by omega)),
        step0_gsSq_congr_prefix hdet1 hdet2 (by omega : r < k) hfix]

/-- Given `InBlockSpan B lo hi v` (`lo < hi ≤ k`), builds a full-rank matrix `B_v` agreeing with `B`
on `< lo` with `B_v lo = v` and every row in `[lo, hi)` an integer combination of `B[0..hi-1]`! -/
theorem step0_insert_vec_subBlock {k lo hi : Nat} {B : Fin k → Fin k → Int} {v : Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hhi : hi ≤ k) (hv : InBlockSpan B lo hi v) :
    ∃ B_v : Fin k → Fin k → Int,
      (Matrix.of B_v).det ≠ 0 ∧
      (∀ i : Fin k, i.val < lo → B_v i = B i) ∧
      (∀ i : Fin k, lo ≤ i.val → i.val < hi →
        ∃ c : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → c j = 0) ∧
          ∀ col : Fin k, B_v i col = ∑ j : Fin k, c j * B j col) ∧
      (∀ (hlo : lo < k), gsSqQ B_v lo hlo = gsSqProjQ B lo hlo.le v) := by
  obtain ⟨c, hc0, ⟨j0, hj0_lo, hj0_hi, hcj0⟩, hv_sum⟩ := hv
  have hlo_lt : lo < k := by omega
  let I : Matrix (Fin k) (Fin k) Int := 1
  let M : Matrix (Fin k) (Fin k) Int := I.updateRow j0 c
  have hM_det : M.det = c j0 := by
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
          show M j0 j0 = c j0 from by simp only [M, Matrix.updateRow_self],
          Finset.prod_eq_one fun j hj => by simp only [M, I, Matrix.updateRow_ne (Finset.mem_erase.mp hj).1, Matrix.one_apply_eq],
          mul_one]
    · intro σ _ hσ
      have hex : ∃ i : Fin k, σ i ≠ j0 ∧ σ i ≠ i := by
        by_contra hall; push Not at hall
        apply hσ; refine Equiv.ext fun i => ?_
        simp only [Equiv.Perm.one_apply]
        by_cases hσi : σ i = j0
        · by_contra hne
          have h1 : σ (σ i) = σ i := hall (σ i) (fun h => hne (σ.injective (h.trans hσi.symm)))
          exact hne (σ.injective h1)
        · exact hall i hσi
      obtain ⟨i, hσj, hσi⟩ := hex
      have h0 : M (σ i) i = 0 := by
        dsimp only [M, I]; rw [Matrix.updateRow_ne hσj, Matrix.one_apply_ne hσi]
      have hprod0 : ∏ j : Fin k, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hprod0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨lo, hlo_lt⟩ j0
  let B1 : Matrix (Fin k) (Fin k) Int := M * Matrix.of B
  let B_v : Fin k → Fin k → Int := fun r c' => B1 (σ r) c'
  have hB1_row : ∀ r : Fin k, ∀ col : Fin k, B1 r col = if r = j0 then v col else B r col := fun r col => by
    dsimp only [B1, M, I]; simp only [Matrix.mul_apply, Matrix.of_apply]
    rcases eq_or_ne r j0 with rfl | hr
    · simp only [Matrix.updateRow_self, ↓reduceIte]; exact (hv_sum col).symm
    · rw [ite_eq_right hr]
      simp only [Matrix.updateRow_ne hr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdet_v : (Matrix.of B_v).det ≠ 0 := by
    have hmat : Matrix.of B_v = B1.submatrix σ id := by ext r col; rfl
    rw [hmat, Matrix.det_permute, Matrix.det_mul, hM_det]
    have hsign_nz : ((Equiv.Perm.sign σ : Int)) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
    exact mul_ne_zero hsign_nz (mul_ne_zero hcj0 hdet)
  have hfixL : ∀ i : Fin k, i.val < lo → B_v i = B i := fun i hi' => funext fun col => by
    dsimp only [B_v]
    have hne1 : i ≠ ⟨lo, hlo_lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : i ≠ j0 := fun h => by have := congrArg Fin.val h; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hB1_row i col, if_neg hne2]
  have hspan : ∀ i : Fin k, lo ≤ i.val → i.val < hi →
      ∃ cr : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → cr j = 0) ∧
        ∀ col : Fin k, B_v i col = ∑ j : Fin k, cr j * B j col := fun i hi1 hi2 => by
    dsimp only [B_v]
    by_cases hσ : σ i = j0
    · refine ⟨c, hc0, fun col => ?_⟩
      rw [hσ, hB1_row j0 col, if_pos rfl, hv_sum col]
    · have hσ_lt : (σ i).val < hi := by
        dsimp only [σ]
        by_cases h1 : i = ⟨lo, hlo_lt⟩
        · rw [h1, Equiv.swap_apply_left]; exact hj0_hi
        · by_cases h2 : i = j0
          · rw [h2, Equiv.swap_apply_right]; dsimp only; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi2
      refine ⟨fun j => if j = σ i then 1 else 0, fun j hj => ite_eq_right (fun h => by subst h; omega), fun col => ?_⟩
      rw [hB1_row (σ i) col, ite_eq_right hσ,
          Finset.sum_eq_single (σ i) (fun j _ hj => by dsimp only; rw [ite_eq_right hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul]
  have hgs_lo : ∀ (hlo : lo < k), gsSqQ B_v lo hlo = gsSqProjQ B lo hlo.le v := fun hlo => by
    rw [gsSqProjQ_eq_gsSqQ_of_prefix hlo (fun i hi' hil => hfixL ⟨i, hi'⟩ hil)]
    have hBv_lo : B_v ⟨lo, hlo⟩ = v := funext fun col => by
      dsimp only [B_v, σ]; rw [Equiv.swap_apply_left, hB1_row j0 col, if_pos rfl]
    rw [hBv_lo]
  exact ⟨B_v, hdet_v, hfixL, hspan, hgs_lo⟩

/-- Transitivity composing a `SameRowBlock` with a sub-block relation on a suffix `[a + l, a + q)`. -/
theorem step0_subBlock_comp {k a q l t : Nat} {Bl B B' : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (hlt : l ≤ t) (htq : t ≤ q)
    (hblk : SameRowBlock (a + l) (q - l) Bl B)
    (hfix' : ∀ i : Fin k, i.val < a + t → B' i = B i)
    (hspan' : ∀ i : Fin k, a + t ≤ i.val → i.val < a + q →
      ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B' i col = ∑ j : Fin k, c j * B j col) :
    (∀ i : Fin k, i.val < a + l → B' i = Bl i) ∧
    (∀ i : Fin k, a + l ≤ i.val → i.val < a + q →
      ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B' i col = ∑ j : Fin k, c j * Bl j col) := by
  refine ⟨fun i hi => (hfix' i (by omega)).trans (hblk.fixLeft i hi), fun i hi1 hi2 => ?_⟩
  by_cases hit : i.val < a + t
  · obtain ⟨c, hc0, hc⟩ := hblk.spanBlock i hi1 (by omega)
    exact ⟨c, fun j hj => hc0 j (by omega), fun col => by rw [congrFun (hfix' i hit) col]; exact hc col⟩
  · obtain ⟨d, hd0, hd⟩ := hspan' i (by omega) hi2
    have hrow : ∀ j : Fin k, ∃ e : Fin k → Int, (j.val < a + q → ∀ u : Fin k, a + q ≤ u.val → e u = 0) ∧
        ∀ col : Fin k, B j col = ∑ u : Fin k, e u * Bl u col := fun j => by
      by_cases hjl : j.val < a + l
      · exact ⟨fun u => if u = j then 1 else 0, fun _ u hu => ite_eq_right (fun h => by subst h; omega), fun col => by
          rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [ite_eq_right hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, one_mul]; exact congrFun (hblk.fixLeft j hjl) col⟩
      · by_cases hjq : j.val < a + q
        · obtain ⟨e, he0, he⟩ := hblk.spanBlock j (by omega) (by omega)
          exact ⟨e, fun _ u hu => he0 u (by omega), he⟩
        · exact ⟨fun u => if u = j then 1 else 0, fun h => absurd h hjq, fun col => by
            rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [ite_eq_right hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, one_mul]; exact congrFun (hblk.fixRight j (by omega)) col⟩
    choose E hE0 hE using hrow
    refine ⟨fun u => ∑ j : Fin k, d j * E j u, fun u hu => Finset.sum_eq_zero fun j _ => ?_, fun col => ?_⟩
    · by_cases hjq : a + q ≤ j.val
      · rw [hd0 j hjq, zero_mul]
      · rw [hE0 j (by omega) u hu, mul_zero]
    · rw [hd col]; simp_rw [hE _ col, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end Submission.Tower
