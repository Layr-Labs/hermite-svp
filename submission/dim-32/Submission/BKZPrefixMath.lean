import Submission.FPEnumArith32
/-! Prefix variants of the public Apache-2.0 FPEnumMath lemmas:
only the actually reduced prefix is required in the Cholesky invariant. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem prefix_rho_approx_of_bounds {k l : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha M_sq : ℚ}
    (inv : FPCholeskyInv B MU D l P alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ M_sq)
    {a q : Nat} (hpre : a + q ≤ l) (haq : a + q ≤ k) {x : Nat → Int} {U X_sum : ℚ}
    (hU : 0 ≤ U) (hX : 0 ≤ X_sum) (hM : 0 ≤ M_sq)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum)
    (hu_fp : ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U) :
    let eps8 : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ P
    let du : ℚ := 4 * X_sum * eps8
    |(fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x| ≤
      (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
  intro eps8 du
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have heps_nn : 0 ≤ eps8 := by dsimp only [eps8]; positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    dsimp only [eps8]
    rw [div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith [inv.hP_big]
  have hdu_nn : 0 ≤ du := by dsimp only [du]; positivity
  have hrho_eq : (fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x =
      ∑ r ∈ Finset.range q,
        ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0) := by
    unfold fpRho fpTailRho fpProjQForm
    rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hrho_eq]
  have hterm_err : ∀ r ∈ Finset.range q,
      |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        if hr : r < q then
          gsSqQ B (a + r) (by omega) *
            ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
        else 0| ≤
      ((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    simp only [hr, dite_true]
    let u_fp : ℚ := (x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P
    let u_ex : ℚ := (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
    have hufp_le : |u_fp| ≤ U := hu_fp r hr
    -- 1. |u_fp - u_ex| <= du
    have hdu_bound : |u_fp - u_ex| ≤ du := by
      have hdiff : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) := by
        dsimp only [u_fp, u_ex, fpSj]
        rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq : t < q := (Finset.mem_Ico.mp ht).2
        simp only [htq, dite_true, Int.cast_mul]; ring
      rw [hdiff]
      have h1 : |∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤
          ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (4 * eps8) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [Finset.mem_Ico] at ht
        simp only [ht.2, dite_true, abs_mul]
        have hmu_e := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
        have h8 : (8 : ℚ) ^ (a + r) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have he_le : 4 * ((8 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 4 * eps8 := by
          dsimp only [eps8]
          have : (8 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (8 : ℚ) ^ k / (2 : ℚ) ^ P :=
            div_le_div_of_nonneg_right h8 h2P_pos.le
          linarith
        exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
          (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (4 * eps8) := h1
        _ ≤ X_sum * (4 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hsumX) (by positivity)
        _ = du := by dsimp only [du]; ring
    -- 2. |u_fp^2 - u_ex^2| <= (2*U + du) * du
    have husq_bound : |u_fp ^ 2 - u_ex ^ 2| ≤ (2 * U + du) * du := by
      have hfac : u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |u_fp + u_ex| ≤ 2 * U + du := by
        have h1 : u_fp + u_ex = 2 * u_fp - (u_fp - u_ex) := by ring
        rw [h1]
        calc |2 * u_fp - (u_fp - u_ex)| ≤ |2 * u_fp| + |u_fp - u_ex| := abs_sub _ _
          _ = 2 * |u_fp| + |u_fp - u_ex| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * U + du := by linarith
      calc |u_fp - u_ex| * |u_fp + u_ex| ≤ du * (2 * U + du) :=
            mul_le_mul hdu_bound hsum_le (abs_nonneg _) hdu_nn
        _ = (2 * U + du) * du := by ring
    -- 3. Combine the 3 error terms via triangle inequality
    have hDr_pos := (fp_D_pos inv (by omega : a + r < l)).2
    have htb := fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos
    have hgs_pos : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1
    have hgs_M : gsSqQ B (a + r) (by omega) ≤ M_sq := hgs_le (a + r) (by omega)
    have hD_err : |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)| ≤
        eps8 * gsSqQ B (a + r) (by omega) := by
      have h1 := inv.hD_err (a + r) (by omega)
      have h8 : (8 : ℚ) ^ (a + r) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : (8 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ eps8 := div_le_div_of_nonneg_right h8 h2P_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv hgs_pos.le)
    have hD_le_2M : (D (a + r) : ℚ) / (2 : ℚ) ^ P ≤ 2 * M_sq := by
      have := (abs_le.mp hD_err).2
      nlinarith
    have h1_abs : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P := by
      rw [abs_le]
      have hdiv : ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      constructor <;> linarith [htb.1, htb.2]
    have h2_abs : |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| ≤
        U ^ 2 * eps8 * M_sq := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_fp)]
      have hufp_sq : u_fp ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs u_fp]; exact pow_le_pow_left₀ (abs_nonneg _) hufp_le 2
      calc u_fp ^ 2 * |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)|
          ≤ U ^ 2 * (eps8 * gsSqQ B (a + r) (by omega)) :=
            mul_le_mul hufp_sq hD_err (abs_nonneg _) (sq_nonneg U)
        _ ≤ U ^ 2 * (eps8 * M_sq) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_M heps_nn) (sq_nonneg U)
        _ = U ^ 2 * eps8 * M_sq := by ring
    have h3_abs : |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        (2 * U + du) * du * M_sq := by
      rw [show u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2 =
          (u_fp ^ 2 - u_ex ^ 2) * gsSqQ B (a + r) (by omega) by ring,
          abs_mul, abs_of_nonneg hgs_pos.le]
      exact mul_le_mul husq_bound hgs_M hgs_pos.le (by positivity)
    have htri : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| +
        |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| +
        |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| := by
      have t1 := abs_sub_le ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P)
        (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      have t2 := abs_sub_le (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P))
        (u_fp ^ 2 * gsSqQ B (a + r) (by omega)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      linarith
    have hrhs_eq : (2 * M_sq + 1) / (2 : ℚ) ^ P + U ^ 2 * eps8 * M_sq + (2 * U + du) * du * M_sq =
        ((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by ring
    linarith
  calc _ ≤ ∑ r ∈ Finset.range q,
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range q,
        (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) :=
        Finset.sum_le_sum hterm_err
    _ = (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


theorem prefix_mu_abs_le {k l : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D l P alpha)
    {i j : Nat} (hi : i < l) (hj : j < i) :
    |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
  have hik : i < k := lt_of_lt_of_le hi inv.hi
  have hmu := inv.hmu i j hi hj
  have herr := inv.hMU_err i j hi hj
  have h8 : (8 : ℚ) ^ j ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h4 : 4 * ((8 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ 4 / 10000 := by
    have hdiv : (8 : ℚ) ^ j / (2 : ℚ) ^ P ≤ (8 : ℚ) ^ k / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right h8 h2P_pos.le
    have hbig : (8 : ℚ) ^ k / (2 : ℚ) ^ P ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith [inv.hP_big]
    linarith
  have htri : |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤
      |(MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hik (by omega)| + |gsMuQ B i j hik (by omega)| := by
    have := abs_add_le ((MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hik (by omega))
      (gsMuQ B i j hik (by omega))
    simpa only [sub_add_cancel] using this
  linarith


theorem prefix_u_abs_of_in_tree {k l : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D l P alpha)
    {a q : Nat} (haq : a + q ≤ l) {x : Nat → Int} {U : ℚ} (hU : 0 ≤ U)
    (htree : fpRho P MU D a q x < fpRem0 (D a))
    (hU_sq : ∀ r, r < q → ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (D (a + r) : ℚ) ≤ U ^ 2) :
    ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U := by
  intro r hr
  have hDr_pos := (fp_D_pos inv (by omega : a + r < l)).2
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  -- fpTerm r <= fpRho < fpRem0
  have hterm_le : fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRho P MU D a q x := by
    unfold fpRho fpTailRho
    exact Finset.single_le_sum (fun j hj => fpTerm_nonneg (fp_D_pos inv (by rw [Finset.mem_Ico] at hj; omega)).2)
      (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)
  have hterm_lt : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) < (fpRem0 (D a) : ℚ) := by
    exact_mod_cast lt_of_le_of_lt hterm_le htree
  have htb := (fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos).1
  have hsq_lt : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 ≤ U ^ 2 := by
    have h1 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) <
        ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by
      have : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P < (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P :=
        div_lt_div_of_pos_right hterm_lt h2P_Q
      have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P + ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by ring
      linarith
    have h2 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) <
        (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 h2P_Q
      have hL : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
          ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) := by field_simp
      have hR : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P * (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by field_simp
      linarith
    have h3 := (le_div_iff₀ hDr_Q).mpr h2.le
    exact h3.trans (hU_sq r hr)
  have habs_sq : |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ^ 2 ≤ U ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P)]


#print axioms prefix_rho_approx_of_bounds
#print axioms prefix_mu_abs_le
#print axioms prefix_u_abs_of_in_tree
end HermiteSVP.Gen
