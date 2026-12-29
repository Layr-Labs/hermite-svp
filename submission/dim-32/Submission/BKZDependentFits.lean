import Submission.BKZDependentSize
import Submission.GenFPLLLSteps
/-! Width preconditions for the dependent Cholesky recurrence, adapted
from the baseline GenFPLLLSteps (Apache-2.0). -/
namespace HermiteSVP.Gen
open scoped BigOperators
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem int_abs_lt_pow2_of_rat {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ)^n) :
    |x| < (2 : Int)^n := by exact_mod_cast h
namespace FPParams

theorem dep_mu_abs_le_powP (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha) {a b : Nat} (ha : a < i) (hb : b < a) :
    |(MU a b : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hmu := inv.hmu a b ha hb
  have herr := inv.hMU_err a b ha hb
  have h8 : (8 : ℚ) ^ b ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by have := inv.hi; omega)
  have hsmall : 4 * ((8 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have habs : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by
    have htri := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
      (gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
    rw [sub_add_cancel] at htri
    linarith
  rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
  exact habs

/-- Helper: `|gsR B i j| ≤ S1 ^ 2` when all rows satisfy `rowSqQ ≤ S1 ^ 2`. -/
theorem dep_gsR_abs_le_S1_sq (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    {i j : Nat} (hi : i < k) (hj : j < k)
    (hp : ∀ l (hl : l < j), 0 < gsSqQ B l (by omega)) :
    |gsR B i j hi hj| ≤ p.S1 ^ 2 := by
  have hsq := gsR_sq_le_rowSqQ_mul_gsSqQ B hi hj
  have hgs_le : gsSqQ B j hj ≤ rowSqQ B j hj := by
    rw [dep_rowSqQ_eq_gsSqQ_add_sum B hj hp]
    have hsum_nn : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val hj (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hp l.val l.isLt).le
    linarith
  have hprod : rowSqQ B i hi * gsSqQ B j hj ≤ p.S1 ^ 2 * p.S1 ^ 2 := by
    have hri_nn : 0 ≤ rowSqQ B i hi := by
      rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgj_nn : 0 ≤ gsSqQ B j hj := gsDot_self_nonneg _
    exact mul_le_mul (hrows i hi) (hgs_le.trans (hrows j hj)) hgj_nn (sq_nonneg _)
  have hsq2 : (gsR B i j hi hj) ^ 2 ≤ (p.S1 ^ 2) ^ 2 := by nlinarith
  have h := sq_le_sq.mp hsq2
  rwa [abs_of_nonneg (sq_nonneg p.S1)] at h

theorem dep_chol_unred_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        ((10 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤
        4 * ((10 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (dep_D_pos inv hj).2
  have herr := dep_cholesky_unreduced_err inv hi hS1_ge (hrows i hi) R_row MU_row
    (fun j hj => by
      have h := fpCholR_eq B MU D i FP_P hi (j := j) (by omega)
      simp only [hj, ite_true] at h; exact h)
    (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr j hj).1
    have h2 := p.dep_gsR_abs_le_S1_sq hrows hi (by omega : j < k) (fun l hl => inv.hpos l (by omega))
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [dep_rowSqQ_eq_gsSqQ_add_sum B (by omega) (fun l hl => inv.hpos l (by omega))]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (inv.hpos l.val (by omega)).le
        linarith
      exact hsub.trans (hrows j (by omega))
    have h10 : (10 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P ≤ 1 := by
      rw [div_le_one hP_pos]
      have h10j : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
      have h10nn : (0 : ℚ) ≤ (10 : ℚ) ^ j := by positivity
      have : (10 : ℚ) ^ j * p.S1 ≤ 7000 * (10 : ℚ) ^ FP_N * p.S1 := by
        calc (10 : ℚ) ^ j * p.S1 ≤ (7000 * (10 : ℚ) ^ FP_N) * p.S1 :=
              mul_le_mul_of_nonneg_right (by linarith) hS1_nn
          _ = 7000 * (10 : ℚ) ^ FP_N * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (inv.hpos j hj).le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i, ∀ t < j,
      |(((MU j t * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (MU j t) (R_row t) FP_P
    have hmu := p.dep_mu_abs_le_powP hk inv hj ht
    have hr := hR_abs t (by omega)
    have hprod : |(MU j t : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht => by
          simp only [hj, ite_true]
          exact hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
      dsimp only [q]; simp only [hj, ite_true]; exact hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN1 : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j hj j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have hmu_err := (herr j hj).2
    have hmu_mag : |gsMuQ B i j hi (by omega)| ≤ p.S1 * (6 / 5 : ℚ) ^ j :=
      (dep_gsR_abs_le inv hi p.hS1_ge (hrows i hi) hj).2
    have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
    have h10 : 4 * ((10 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have h10j : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      have h10nn : (0 : ℚ) ≤ (10 : ℚ) ^ j := by positivity
      have : 4 * ((10 : ℚ) ^ j * p.S1) ≤ 7000 * (10 : ℚ) ^ FP_N * p.S1 := by
        calc 4 * ((10 : ℚ) ^ j * p.S1) = (4 * (10 : ℚ) ^ j) * p.S1 := by ring
          _ ≤ (7000 * (10 : ℚ) ^ FP_N) * p.S1 := mul_le_mul_of_nonneg_right (by linarith) hS1_nn
          _ = 7000 * (10 : ℚ) ^ FP_N * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)) (gsMuQ B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hpow48 : (6 / 5 : ℚ) ^ j ≤ (48 / 25 : ℚ) ^ FP_N :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h48_ge : (1 : ℚ) ≤ (48 / 25 : ℚ) ^ FP_N := one_le_pow₀ (by norm_num)
    have habsQ : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1 : |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 3 * (48 / 25 : ℚ) ^ FP_N * p.S1 := by
        have hps1 : p.S1 * (6 / 5 : ℚ) ^ j ≤ p.S1 * (48 / 25 : ℚ) ^ FP_N :=
          mul_le_mul_of_nonneg_left hpow48 hS1_nn
        have h1_le : (1 : ℚ) ≤ (48 / 25 : ℚ) ^ FP_N * p.S1 := by
          calc (1 : ℚ) = 1 * 1 := by ring
            _ ≤ (48 / 25 : ℚ) ^ FP_N * p.S1 := mul_le_mul h48_ge p.hS1_ge (by norm_num) (by positivity)
        linarith
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
      exact lt_of_le_of_lt h1 p.hSR_MU_fit
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat habsQ
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hMU_fit, herr⟩

/-- Bridge for `run_fp_chol_row` in REDUCED mode (`mode = 1`): proves ALL overflow bounds + accuracy! -/
theorem dep_chol_red_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        ((8 : ℚ) ^ j / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤ 4 * ((8 : ℚ) ^ j / (2 : ℚ) ^ FP_P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (dep_D_pos inv hj).2
  have herr := dep_cholesky_reduced_err inv hi hmu_i R_row MU_row
    (fun j hj => fpCholR_eq B MU D i FP_P hi hj) (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr.1 j hj).1
    have h2 := p.dep_gsR_abs_le_S1_sq hrows hi (by omega : j < k) (fun l hl => inv.hpos l (by omega))
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [dep_rowSqQ_eq_gsSqQ_add_sum B (by omega) (fun l hl => inv.hpos l (by omega))]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (inv.hpos l.val (by omega)).le
        linarith
      exact hsub.trans (hrows j (by omega))
    have h8 : (8 : ℚ) ^ j / (2 : ℚ) ^ FP_P ≤ 1 := by
      rw [div_le_one hP_pos]
      have h8j : (8 : ℚ) ^ j ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (inv.hpos j hj).le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hMUr_abs : ∀ t < i, |(MU_row t : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    intro t ht
    have h1 := (herr.1 t ht).2
    have h2 := hmu_i t ht
    have h8 : 4 * ((8 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h8t : (8 : ℚ) ^ t ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)) (gsMuQ B i t hi (by omega))
    rw [sub_add_cancel] at htri
    have habs : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i + 1, ∀ t < j,
      |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (if j < i then MU j t else MU_row t) (R_row t) FP_P
    have hmu : |((if j < i then MU j t else MU_row t : Int) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      split_ifs with hji
      · exact p.dep_mu_abs_le_powP hk inv hji ht
      · exact hMUr_abs t (by omega)
    have hr := hR_abs t (by omega)
    have hprod : |((if j < i then MU j t else MU_row t : Int) : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht =>
          hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j (by omega) j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have h1 := hMUr_abs j hj
    have hlt : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h2 : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
        have h1' : (2 : ℚ) ^ FP_P < 2 * (2 : ℚ) ^ FP_P := by linarith
        have h2' : 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_MU - 1) := p.hMU_store_fit
        have h3' : (2 : ℚ) ^ (64 * FP_L_MU - 1) ≤ (2 : ℚ) ^ (64 * FP_L_W - 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := p.hLMU_le_W; have := p.hP_lt_LMU; omega)
        linarith
      linarith
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hMU_fit, herr.1, herr.2⟩


#print axioms dep_chol_unred_fits
#print axioms dep_chol_red_fits
end FPParams
end HermiteSVP.Gen
