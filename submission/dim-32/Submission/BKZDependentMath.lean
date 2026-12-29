import Submission.FPCholeskyMath
/-! Mathematical Cholesky correctness with an independent prefix and a possibly
dependent current row. Adapted from the baseline's Apache-2.0 FPCholeskyMath.
No machine trace or dependent-loop termination claimed here. -/
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem gsR_eq_mu_mul_of_pos {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) (hpos : 0 < gsSqQ B j hj) :
    gsR B i j hi hj = gsMuQ B i j hi hj * gsSqQ B j hj := by
  unfold gsMuQ gsR
  exact (div_mul_cancel₀ _ hpos.ne').symm

/-- Orthogonality to prior positive GSO pivots, even if the current pivot is zero. -/
theorem dep_orth {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (hp : ∀ j (hj : j < i), 0 < gsSqQ B j (by omega)) :
    ∀ j (hj : j < i), gsDot (bStar B i hi) (bStar B j (by omega)) = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l hl
    rw [show bStar B i hi = fun r => (B ⟨i, hi⟩ r : ℚ) -
          ∑ t : Fin i, gsMuQ B i t.val hi (by omega) * bStar B t.val (by omega) r from by
            funext r; rw [bStar]; rfl]
    rw [gsDot_sub_left, gsDot_sum_left]
    have hsum : ∑ t : Fin i,
          gsDot (fun r => gsMuQ B i t.val hi (by omega) * bStar B t.val (by omega) r)
            (bStar B l (by omega)) =
          gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B l (by omega)) := by
        rw [Finset.sum_eq_single ⟨l, hl⟩]
        · rw [gsDot_smul_left, gsMuQ]
          have hpos_l : gsDot (bStar B l (by omega)) (bStar B l (by omega)) ≠ 0 :=
            (hp l hl).ne'
          field_simp
        · intro t _ hne
          rw [gsDot_smul_left]
          have htv : t.val ≠ l := fun h => hne (Fin.ext h)
          by_cases hlt : t.val < l
          · rw [gsDot_comm, ih l hl (by omega) (fun j hj => hp j (by omega)) t.val hlt, mul_zero]
          · rw [ih t.val t.isLt (by omega) (fun j hj => hp j (by omega)) l (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, sub_self]

theorem dep_gsR_self {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : i < k) (hp : ∀ j (hj : j < i), 0 < gsSqQ B j (by omega)) : gsR B i i hi hi = gsSqQ B i hi := by
  have hb := dep_orth B i hi hp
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
    rw [gsDot_comm, hb l.val l.isLt, mul_zero]
  rw [hzero, add_zero]

structure DepCholeskyInv {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (i P : Nat) (alpha : ℚ) : Prop where
  hi : i ≤ k
  hpos : ∀ a (ha : a < i), 0 < gsSqQ B a (by omega)
  hlo : ∀ {a : Nat} (ha : a < i), (1 : ℚ) ≤ alpha^a * gsSqQ B a (by omega)
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 7 / 5
  hP_big : (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤ ((8 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤ 4 * ((8 : ℚ) ^ b / (2 : ℚ) ^ P)


theorem dep_gsSqQ_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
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


theorem dep_D_pos {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    {a : Nat} (ha : a < i) :
    (3 / 4 : ℚ) * gsSqQ B a (lt_of_lt_of_le ha inv.hi) ≤ (D a : ℚ) / (2 : ℚ) ^ P ∧ 0 < D a := by
  have hik : i ≤ k := inv.hi
  have hgs_pos : 0 < gsSqQ B a (by omega) := (inv.hpos a (by omega))
  have h8 : (8 : ℚ) ^ a ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : (8 : ℚ) ^ a / (2 : ℚ) ^ P ≤ 1 / 4 := by
    rw [div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have herr := (abs_le.mp (inv.hD_err a ha)).1
  have hlow : (3 / 4 : ℚ) * gsSqQ B a (by omega) ≤ (D a : ℚ) / (2 : ℚ) ^ P := by
    nlinarith
  have hD_posQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_pos : (0 : ℚ) < (D a : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  exact ⟨hlow, by exact_mod_cast hD_pos⟩


theorem dep_gsR_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (inv.hpos l (by omega))
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := DepCholeskyInv.hlo inv hl
  have halp_sq : alpha ≤ (6 / 5 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((6 / 5 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((6 / 5 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((6 / 5 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1_le : (1 : ℚ) ≤ ((6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) :=
    hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ (S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * ((((6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = (S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs


theorem dep_cholesky_unreduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        4 * ((10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (inv.hpos j (by omega))
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
            ∑ l : Fin j, ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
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
                have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hsm : 4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                  rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                    |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                    |gsMuQ B j l.val (by omega) (by omega)| := by
                  have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                    (gsMuQ B j l.val (by omega) (by omega))
                  rwa [sub_add_cancel] at h
                linarith
              have hr_abs := (dep_gsR_abs_le inv hi hS1 hrow (by omega : l.val < i)).1
              have hRl := (ih l.val hlj (by omega)).1
              have hrat := dep_gsSqQ_ratio inv hlj.le hj
              have hlow := DepCholeskyInv.hlo inv hj
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsR B i l.val hi (by omega)| ≤
                  (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (502 / 1000 : ℚ) * (((10 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
              have h86 : (8 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val = (48 / 5 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have ht12 : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (502 / 1000 : ℚ) * (((10 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                have heq : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (((10 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      gsSqQ B l.val (by omega) := by
                  rw [← h86]; ring
                rw [heq]
                calc _ ≤ ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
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
              have hcomb : ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                  ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
            ((∑ l ∈ Finset.range j, (4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          rw [Fin.sum_univ_eq_sum_range (fun l => ((4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, (4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := hsum_le
          _ ≤ ((10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1_pos.le
              exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hmul) hgs_j.le
    refine ⟨hR_err, ?_⟩
    have hD_pos := (dep_D_pos inv hj).1
    have hmu_le := (dep_gsR_abs_le inv hi hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), mul_div_cancel_right₀ _ hgs_j.ne']
      exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    rw [hMU_def j hj]
    have h86 : (6 / 5 : ℚ) ^ j * (8 : ℚ) ^ j ≤ (10 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hprod_le : S1 * (6 / 5 : ℚ) ^ j * ((8 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have heq : S1 * (6 / 5 : ℚ) ^ j * ((8 : ℚ) ^ j / (2 : ℚ) ^ P) =
          ((6 / 5 : ℚ) ^ j * (8 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P := by ring
      rw [heq]
      exact (div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right h86 hS1_pos.le)
    have h1P : 1 / (2 : ℚ) ^ P ≤ (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have h10ge1 : (1 : ℚ) ≤ (10 : ℚ) ^ j * S1 := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ (10 : ℚ) ^ j * S1 := mul_le_mul (one_le_pow₀ (by norm_num)) hS1 (by norm_num) (by positivity)
      exact (div_le_div_iff_of_pos_right hP_pos).mpr h10ge1
    have hbase_nn : (0 : ℚ) ≤ (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hq, hprod_le, h1P]

-- =====================================================================
-- 4. Row-update Gram-Schmidt identities & 1-pass backward size-reduction
-- =====================================================================


theorem dep_cholesky_reduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    (hi : i < k)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 4 * ((8 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 4 * ((8 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (inv.hpos j (by omega))
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          ((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
              ∑ l : Fin j, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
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
                  have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hsm : 4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
                  rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), abs_mul,
                    abs_of_pos (inv.hpos l.val (by omega))]
                  exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (inv.hpos l.val (by omega)).le
                have hRl := (ih l.val hlj (by omega)).1
                have hrat := dep_gsSqQ_ratio inv hlj.le hj
                have hlow := DepCholeskyInv.hlo inv hj
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsR B i l.val hi (by omega)| ≤
                    (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                  have : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
                  rw [this]
                  calc _ ≤ ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                    ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              ((∑ l ∈ Finset.range j, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            rw [Fin.sum_univ_eq_sum_range (fun l => ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hfinal : ((∑ l ∈ Finset.range j, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              ((71 / 100 : ℚ) * (8 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le
          have h71 : ((71 / 100 : ℚ) * (8 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              ((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
            have heq : ((71 / 100 : ℚ) * (8 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
                (71 / 100 : ℚ) * (((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega)) := by ring
            rw [heq]
            have : (0 : ℚ) ≤ ((8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by positivity
            linarith
          exact hsum_le.trans (hfinal.trans h71)
      refine ⟨hR_err, ?_⟩
      -- Deduce MU_row j error via fp_quot_err
      have hD_pos := (dep_D_pos inv hj).1
      have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ 501 / 1000 := by
        rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), mul_div_cancel_right₀ _ hgs_j.ne']
        exact hmu_i j hj
      have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
      rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), mul_div_cancel_right₀ _ hgs_j.ne'] at hq
      rw [hMU_def j hj]
      have h8ge1 : (1 : ℚ) ≤ (8 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hstep : (4 / 3 : ℚ) * ((8 : ℚ) ^ j / (2 : ℚ) ^ P + 501 / 1000 * ((8 : ℚ) ^ j / (2 : ℚ) ^ P)) +
          1 / (2 : ℚ) ^ P ≤ 4 * ((8 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        have h1P : 1 / (2 : ℚ) ^ P ≤ (8 : ℚ) ^ j / (2 : ℚ) ^ P := (div_le_div_iff_of_pos_right hP_pos).mpr h8ge1
        have h8P : 0 ≤ (8 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
        linarith
      exact hq.trans hstep
  refine ⟨hpref, ?_⟩
  intro hi1
  -- Diagonal entry j = i: bound error relative to gsSqQ B (i - 1)
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (inv.hpos (i - 1) (by omega))
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl]
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; refine Finset.sum_congr rfl fun l _ => by simp
  have hch : gsSqQ B i hi = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) := by
    rw [← dep_gsR_self B hi inv.hpos]
    exact gsR_eq_cholesky B hi hi
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ∑ l : Fin i, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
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
          have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsm : 4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith
        have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
          rw [gsR_eq_mu_mul_of_pos B hi (by omega) (inv.hpos _ (by omega)), abs_mul,
            abs_of_pos (inv.hpos l.val (by omega))]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (inv.hpos l.val (by omega)).le
        have hRl := (hpref l.val hli).1
        have hrat0 := dep_gsSqQ_ratio inv (show l.val ≤ i - 1 by omega) (by omega : i - 1 < i)
        have hrat : gsSqQ B l.val (by omega) ≤ alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega) := by
          have ha_pow : alpha ^ (i - 1 - l.val) ≤ alpha ^ (i - l.val) := pow_le_pow_right₀ inv.halpha_ge (by omega)
          exact hrat0.trans (mul_le_mul_of_nonneg_right ha_pow hgs_im1.le)
        have hlow0 := DepCholeskyInv.hlo inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ alpha ^ i * gsSqQ B (i - 1) (by omega) := by
          have ha_pow : alpha ^ (i - 1) ≤ alpha ^ i := pow_le_pow_right₀ inv.halpha_ge (by omega)
          exact hlow0.trans (mul_le_mul_of_nonneg_right ha_pow hgs_im1.le)
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsR B i l.val hi (by omega)| ≤
            (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
          have : (4 * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
          rw [this]
          calc _ ≤ ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) +
            (alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) =
            ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) =
      ((∑ l ∈ Finset.range i, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ ((∑ l ∈ Finset.range i, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := hsum_le
    _ ≤ ((71 / 100 : ℚ) * (8 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le
    _ = (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring


theorem dep_lovasz_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega))
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      4 * ((8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000 - (501 / 1000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (inv.hpos (i - 1) (by omega))
  have hD_err := inv.hD_err (i - 1) (by omega)
  have h8i : (8 : ℚ) ^ i ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8im1 : (8 : ℚ) ^ (i - 1) ≤ (8 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : (8 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    have : (1 : ℚ) ≤ (8 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    exact ((div_le_div_iff_of_pos_right hP_pos).mpr this).trans heps
  have hlow_im1 := DepCholeskyInv.hlo inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (8 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 8) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr ha_pow) hgs_im1.le
      _ ≤ (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := mul_le_mul_of_nonneg_right heps hgs_im1.le
  -- Bound |mu2_d / 2^P - mu^2 * d_{i-1}| <= (8/10000) * d_{i-1}
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 10000 := by
    have : (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 10000 := by
    have hp := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hp
    rw [← ht1_def, ← sq] at hp
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| *
        |gsMuQ B i (i - 1) hi (by omega)| ≤ (4 / 10000 : ℚ) * (501 / 1000) :=
      mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by positivity)
    have h2 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| *
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ (502 / 1000 : ℚ) * (4 / 10000) :=
      mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 3 / 10 := by
    have hsq : |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| +
        |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| := by
      have h := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2)
        ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      rwa [sub_add_cancel] at h
    linarith
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)| ≤
      (8 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hp := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2) (gsSqQ B (i - 1) (by omega)) P
    dsimp only at hp
    rw [← hmu2d_def, abs_of_pos hgs_im1] at hp
    have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
        (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have : (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
        ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
      exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
    have h1 := mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have h2 := mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ (71 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 71 / 1000000 := by linarith [heps]
    exact hRi_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
      (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 :=
    (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hpos_del : (0 : ℚ) ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
    have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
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
        (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have hm := mul_le_mul_of_nonneg_left (show (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤
        gsSqQ B (i - 1) (by omega) + (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) by linarith [h3.2]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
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
        (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hm := mul_le_mul_of_nonneg_left (show gsSqQ B (i - 1) (by omega) -
        (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P by linarith [h3.1]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 10000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    have hlov_exact : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      linarith
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hmu_sq_d := mul_le_mul_of_nonneg_right hmu_sq hgs_im1.le
    have halp_d := mul_le_mul_of_nonneg_right halpha_def hgs_im1.le
    have hratio : (1 / alpha) * gsSqQ B (i - 1) (by omega) ≤ gsSqQ B i hi := by linarith
    have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
    have hlov_out : gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi := by
      have h := mul_le_mul_of_nonneg_left hratio halpha_pos.le
      rw [← mul_assoc, mul_one_div_cancel halpha_pos.ne', one_mul] at h
      exact h
    refine ⟨hlov_out, ?_⟩
    have h71a : (71 / 100 : ℚ) * alpha ≤ 1 := by linarith [inv.halpha_le]
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (by positivity)
      _ = ((71 / 100 : ℚ) * alpha) * (((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by ring
      _ ≤ 1 * (((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_right h71a (mul_nonneg (by positivity) (show 0 ≤ gsSqQ B i hi by unfold gsSqQ gsDot; exact Finset.sum_nonneg fun r _ => mul_self_nonneg _))
      _ = ((8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := one_mul _

-- =====================================================================
-- 3. Unreduced Cholesky pass error bound (pure ℚ, zero Real.sqrt)
-- =====================================================================


/-- A dependent current row cannot pass the fixed-point Lovasz comparison. -/
theorem dep_zero_must_swap {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha : ℚ}
    (inv : DepCholeskyInv B MU D i P alpha) (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu : |gsMuQ B i (i-1) hi (by omega)| ≤ 501/1000)
    (hR : |(R_i : ℚ)/(2 : ℚ)^P-gsSqQ B i hi| ≤
      (71/100 : ℚ)*((8 : ℚ)^i/(2 : ℚ)^P)*gsSqQ B (i-1) (by omega))
    (hM : |(MU_im1 : ℚ)/(2 : ℚ)^P-gsMuQ B i (i-1) hi (by omega)| ≤
      4*((8 : ℚ)^(i-1)/(2 : ℚ)^P))
    {dn dd : Int} (hdd : 0 < dd) (hdn : dn ≤ dd)
    (halpha : (dn : ℚ)/(dd : ℚ)-1/1000-(501/1000 : ℚ)^2 ≥ 1/alpha)
    (hz : gsSqQ B i hi = 0) :
    dd*(R_i+((MU_im1*MU_im1)/(2 : Int)^P*D (i-1))/(2 : Int)^P) < dn*D (i-1) := by
  by_contra hn
  have hp := (dep_lovasz_sound inv hi1 hi hmu hR hM hdd hdn halpha).2 (le_of_not_gt hn)
  have h := hp.1
  rw [hz,mul_zero] at h
  exact (not_le_of_gt (inv.hpos (i-1) (by omega))) h

/-- On a successful pass the independent-prefix invariant extends to one more
row, without assuming the whole generator matrix has full rank. -/
theorem dep_pass_extend {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : DepCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k) {R : Int} {M : Nat → Int}
    (hmu : ∀ j (hj : j < i), |gsMuQ B i j hi (by omega)| ≤ 501/1000)
    (hlov : gsSqQ B (i-1) (by omega) ≤ alpha*gsSqQ B i hi)
    (hR : |(R : ℚ)/(2 : ℚ)^P-gsSqQ B i hi| ≤ ((8 : ℚ)^i/(2 : ℚ)^P)*gsSqQ B i hi)
    (hM : ∀ j (hj : j < i), |(M j : ℚ)/(2 : ℚ)^P-gsMuQ B i j hi (by omega)| ≤ 4*((8 : ℚ)^j/(2 : ℚ)^P)) :
    DepCholeskyInv B (fun r j => if r=i then M j else MU r j) (fun r => if r=i then R else D r)
      (i+1) P alpha := by
  have halpha : 0 < alpha := by linarith [inv.halpha_ge]
  have hprev := inv.hpos (i-1) (by omega)
  have hpos : 0 < gsSqQ B i hi := pos_of_mul_pos_right (hprev.trans_le hlov) halpha.le
  have hlow : (1 : ℚ) ≤ alpha^i*gsSqQ B i hi := by
    have hh := inv.hlo (by omega : i-1 < i)
    calc _ ≤ alpha^(i-1)*gsSqQ B (i-1) (by omega) := hh
      _ ≤ alpha^(i-1)*(alpha*gsSqQ B i hi) := mul_le_mul_of_nonneg_left hlov (by positivity)
      _ = _ := by rw [← mul_assoc,← pow_succ,show i-1+1=i by omega]
  refine ⟨by omega,?_,?_,inv.halpha_ge,inv.halpha_le,inv.hP_big,?_,?_,?_,?_⟩
  · intro j hj
    by_cases h : j=i
    · subst j; exact hpos
    · exact inv.hpos j (by omega)
  · intro j hj
    by_cases h : j=i
    · subst j; exact hlow
    · exact inv.hlo (by omega)
  · intro a b ha hb
    by_cases h : a=i
    · subst a; exact hmu b hb
    · exact inv.hmu a b (by omega) hb
  · intro a ha
    by_cases h : a+1=i
    · have he : a=i-1 := by omega
      subst a
      simpa only [show i-1+1=i by omega] using hlov
    · exact inv.hlov a (by omega)
  · intro a ha
    by_cases h : a=i
    · subst a; simpa using hR
    · simpa only [h,ite_false] using inv.hD_err a (by omega)
  · intro a b ha hb
    by_cases h : a=i
    · subst a; simpa using hM b hb
    · simpa only [h,ite_false] using inv.hMU_err a b (by omega) hb

#print axioms dep_zero_must_swap
#print axioms dep_pass_extend
#print axioms dep_cholesky_unreduced_err
#print axioms dep_cholesky_reduced_err
#print axioms dep_lovasz_sound
end HermiteSVP.FP
