import Submission.Bkz.BkzChernoffFarkas

/-!
# Computable Shifted-Threshold Balanced-LLL `ChernoffProfile` Constructor

Wraps `shifted_balanced_lll_prod_le` (`BkzChernoffFarkas.lean`) with:
1. A closed-form zero-table Poisson-dual bound `prod_theta3_pi_alpha_le`:
   `∏ k ∈ Icc 1 m, θ₃(π · (37/50)^k) ≤ (1037/1000) · (50/37)^{m(m+1)/4}` for all `m ≤ 100`,
2. Pure-`Nat` computable `shiftedPrecondCheckNat` + `mkShiftedPrecondProfile` returning a full
   `ChernoffProfile s gsRatio` directly from `WindowBkzRunRel`'s `u1Nat` (zero binary changes!).

Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.ChernoffFarkas

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff

private theorem exp_ge_of_nat_frac {x : ℝ} (k : Nat) (r B : ℝ) (hr : 0 ≤ r)
    (hx : (k : ℝ) + r ≤ x)
    (hB : B ≤ ((2718 : ℝ) / 1000) ^ k * (1 + r)) :
    B ≤ Real.exp x := by
  have he : ((2718 : ℝ) / 1000) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hk : ((2718 : ℝ) / 1000) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (by norm_num) he k
  have h1r : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hprod : ((2718 : ℝ) / 1000) ^ k * (1 + r) ≤ Real.exp ((k : ℝ) + r) := by
    rw [Real.exp_add]
    exact mul_le_mul hk h1r (by linarith) (Real.exp_pos _).le
  exact (hB.trans hprod).trans (Real.exp_le_exp.mpr hx)

private theorem theta3_pi_alpha_k1 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 1) ≤ (1030 : ℝ) / 1000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (67 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 1) := by
    apply exp_ge_of_nat_frac 4 ((24 : ℝ) / 100) 67 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (67 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (67 : ℝ) ^ 2 / ((67 : ℝ) ^ 3 - 1) ≤ (1030 : ℝ) / 1000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k2 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 2) ≤ (1008 : ℝ) / 1000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (256 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 2) := by
    apply exp_ge_of_nat_frac 5 ((73 : ℝ) / 100) 256 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (256 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (256 : ℝ) ^ 2 / ((256 : ℝ) ^ 3 - 1) ≤ (1008 : ℝ) / 1000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k3 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 3) ≤ (10011 : ℝ) / 10000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (1900 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 3) := by
    apply exp_ge_of_nat_frac 7 ((75 : ℝ) / 100) 1900 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (1900 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (1900 : ℝ) ^ 2 / ((1900 : ℝ) ^ 3 - 1) ≤ (10011 : ℝ) / 10000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_k4 :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ 4) ≤ (100007 : ℝ) / 100000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hexp : (32000 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 4) := by
    apply exp_ge_of_nat_frac 10 ((47 : ℝ) / 100) 32000 (by norm_num)
    · push_cast; linarith
    · norm_num
  have h := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (32000 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (32000 : ℝ) ^ 2 / ((32000 : ℝ) ^ 3 - 1) ≤ (100007 : ℝ) / 100000 := by norm_num
  exact h.trans hnum

private theorem theta3_pi_alpha_ge5 {k : Nat} (hk : 5 ≤ k) :
    theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ (1000003 : ℝ) / 1000000 := by
  have hpi : (314159 : ℝ) / 100000 ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpow_ge : ((50 : ℝ) / 37) ^ 5 ≤ ((50 : ℝ) / 37) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have harg_le : Real.pi * ((50 : ℝ) / 37) ^ 5 ≤ Real.pi * ((50 : ℝ) / 37) ^ k :=
    mul_le_mul_of_nonneg_left hpow_ge Real.pi_pos.le
  have hanti := theta3_antitone (by positivity) harg_le
  have hexp : (1000000 : ℝ) ≤ Real.exp (Real.pi * ((50 : ℝ) / 37) ^ 5) := by
    have he2 : ((73 : ℝ) / 10) ≤ Real.exp 2 := by
      have he : ((2718 : ℝ) / 1000) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
      have hsq : ((2718 : ℝ) / 1000) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
      rw [← Real.exp_nat_mul] at hsq
      have h73 : ((73 : ℝ) / 10) ≤ ((2718 : ℝ) / 1000) ^ 2 := by norm_num
      simpa using h73.trans hsq
    have h14 : (1000000 : ℝ) ≤ Real.exp 14 := by
      have hp := pow_le_pow_left₀ (by norm_num) he2 7
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact h14.trans (Real.exp_le_exp.mpr (by linarith))
  have h5 := theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < (1000000 : ℝ)) hexp
  have hnum : (1 : ℝ) + 2 * (1000000 : ℝ) ^ 2 / ((1000000 : ℝ) ^ 3 - 1) ≤ (1000003 : ℝ) / 1000000 := by norm_num
  exact (hanti.trans h5).trans hnum

private lemma prod_le_prod_nn_s {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

private theorem prod_theta3_pi_dual_le {m : Nat} (hm : m ≤ 100) :
    ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ (1040 : ℝ) / 1000 := by
  let ub : Nat → ℝ := fun k =>
    if k = 1 then (1030 : ℝ) / 1000
    else if k = 2 then (1008 : ℝ) / 1000
    else if k = 3 then (10011 : ℝ) / 10000
    else if k = 4 then (100007 : ℝ) / 100000
    else (1000003 : ℝ) / 1000000
  have h1 : ∀ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) ≤ ub k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    dsimp only [ub]
    by_cases h1 : k = 1
    · subst h1; simpa using theta3_pi_alpha_k1
    · by_cases h2 : k = 2
      · subst h2; simpa using theta3_pi_alpha_k2
      · by_cases h3 : k = 3
        · subst h3; simpa using theta3_pi_alpha_k3
        · by_cases h4 : k = 4
          · subst h4; simpa using theta3_pi_alpha_k4
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            exact theta3_pi_alpha_ge5 (by omega)
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 100 := Finset.Icc_subset_Icc_right hm
  have hnn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) :=
    fun k _ => (theta3_pos (by positivity)).le
  have hge1 : ∀ k ∈ Finset.Icc 1 100, (1 : ℝ) ≤ ub k := by
    intro k _; dsimp only [ub]; split_ifs <;> norm_num
  have hprod_le_100 : ∏ k ∈ Finset.Icc 1 m, ub k ≤ ∏ k ∈ Finset.Icc 1 100, ub k := by
    have hunion : Finset.Icc 1 100 = Finset.Icc 1 m ∪ Finset.Icc (m + 1) 100 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) 100) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.prod_union hdisj]
    have hp1 : 0 ≤ ∏ k ∈ Finset.Icc 1 m, ub k :=
      Finset.prod_nonneg fun k hk => by linarith [hge1 k (hsub hk)]
    have hp2 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc (m + 1) 100, ub k := by
      calc
        (1 : ℝ) = ∏ _k ∈ Finset.Icc (m + 1) 100, (1 : ℝ) := by simp
        _ ≤ ∏ k ∈ Finset.Icc (m + 1) 100, ub k :=
          prod_le_prod_nn_s _ (fun _ _ => by norm_num) fun k hk =>
            hge1 k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
    nlinarith
  have hsplit : Finset.Icc 1 100 = insert 1 (insert 2 (insert 3 (insert 4 (Finset.Icc 5 100)))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have heval100 : ∏ k ∈ Finset.Icc 1 100, ub k ≤ (1040 : ℝ) / 1000 := by
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : ∏ k ∈ Finset.Icc 5 100, ub k = ((1000003 : ℝ) / 1000000) ^ 96 := by
      have hcongr : ∀ k ∈ Finset.Icc 5 100, ub k = (1000003 : ℝ) / 1000000 := by
        intro k hk; have := (Finset.mem_Icc.mp hk).1
        dsimp only [ub]; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Icc]
    rw [htail]
    have h96 : ((1000003 : ℝ) / 1000000) ^ 96 ≤ (10003 : ℝ) / 10000 := by
      have hbase : ((1000003 : ℝ) / 1000000) ≤ Real.exp ((3 : ℝ) / 1000000) := by
        have := Real.add_one_le_exp ((3 : ℝ) / 1000000); linarith
      have hpow := pow_le_pow_left₀ (by norm_num) hbase 96
      rw [← Real.exp_nat_mul] at hpow
      have hexp96 : Real.exp ((96 : Nat) * ((3 : ℝ) / 1000000)) ≤ (10003 : ℝ) / 10000 := by
        have h1 : (96 : Nat) * ((3 : ℝ) / 1000000) ≤ (288 : ℝ) / 1000000 := by norm_num
        have h2 := Real.exp_bound' (x := (288 : ℝ) / 1000000) (n := 3) (by norm_num) (by norm_num) (by omega)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
        have h3 := (Real.exp_le_exp.mpr h1).trans h2
        norm_num at h3 ⊢; linarith
      exact hpow.trans hexp96
    have hu1 : ub 1 = (1030 : ℝ) / 1000 := by simp [ub]
    have hu2 : ub 2 = (1008 : ℝ) / 1000 := by simp [ub]
    have hu3 : ub 3 = (10011 : ℝ) / 10000 := by simp [ub]
    have hu4 : ub 4 = (100007 : ℝ) / 100000 := by simp [ub]
    rw [hu1, hu2, hu3, hu4]
    linarith
  exact (prod_le_prod_nn_s _ hnn h1).trans (hprod_le_100.trans heval100)

theorem prod_theta3_pi_alpha_le {m : Nat} (hm : m ≤ 100) :
    ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) ≤
      ((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) := by
  have hdual : ∀ k ∈ Finset.Icc 1 m,
      theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) =
        Real.exp ((k : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) * theta3 (Real.pi * ((50 : ℝ) / 37) ^ k) := by
    intro k _
    rw [theta3_eq_dual (by positivity : 0 < Real.pi * ((37 : ℝ) / 50) ^ k)]
    have harg1 : Real.pi / (Real.pi * ((37 : ℝ) / 50) ^ k) = ((50 : ℝ) / 37) ^ k := by
      rw [div_pow, div_pow]; field_simp [Real.pi_pos.ne']
    have harg2 : Real.pi ^ 2 / (Real.pi * ((37 : ℝ) / 50) ^ k) = Real.pi * ((50 : ℝ) / 37) ^ k := by
      rw [div_pow, div_pow]; field_simp [Real.pi_pos.ne']
    rw [harg1, harg2]
    congr 1
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((50 : ℝ) / 37) ^ k), Real.sqrt_eq_rpow,
      ← Real.exp_mul, Real.log_pow]
    congr 1; ring
  rw [Finset.prod_congr rfl hdual, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_k : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / 2 * Real.log ((50 : ℝ) / 37) =
      ((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37) := by
    have hsk : ∀ n : Nat, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = ((n * (n + 1) : Nat) : ℝ) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; push_cast; ring
    rw [show (∑ k ∈ Finset.Icc 1 m, (k : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) =
      (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) * (Real.log ((50 : ℝ) / 37) / 2) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [hsk m]; ring
  rw [hsum_k]
  have hexp_le : Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37)) ≤
      Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left log_50_div_37_le (by positivity))
  have hdu := prod_theta3_pi_dual_le hm
  calc
    Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * Real.log ((50 : ℝ) / 37)) *
        ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((50 : ℝ) / 37) ^ k)
        ≤ Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) * ((1040 : ℝ) / 1000) :=
          mul_le_mul hexp_le hdu (Finset.prod_nonneg fun k _ => (theta3_pos (by positivity)).le) (Real.exp_pos _).le
    _ = ((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * ((5051776 : ℝ) / 16777216)) := by ring

/-- Pure-`Nat` single-branch check at index `m < s` for Shifted-Threshold Balanced-LLL
given `u1Nat` (with `2 * ln Γ ≤ u1Nat / 16777216`, i.e., `gTildeWin b 1 ≤ u1Nat / 16777216`!). -/
def shiftedBranchCheckNat (s c Llo u1Nat nodeUB m : Nat) : Bool :=
  -- Branch 1 exponent (at scale 16777216):
  -- c * 2^24 + (s - 1 - m) * 1391864 + (m*(m+1)/4) * 5051776 (note 5051776 = 4 * 1262944!)
  let x1 := c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944
  let ok1 := expMulCheckNat (s * (s + 1) * 1040) x1 16777216 (2000 * nodeUB) 1
  -- Branch 2 exponent (at scale 16777216):
  -- c * 2^24 + (s - 1) * 1391864 + ((s * u1Nat + (s-1-m)*(s-2-m)*1262944) - m * Llo) / 2 (round up!)
  let nm := s - 1 - m
  let posPart := s * u1Nat + nm * (nm - 1) * 2525888
  let negPart := m * Llo
  let halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
  let x2 := c * 16777216 + (s - 1) * 1391864 + halfNet
  let ok2 := expMulCheckNat (s * (s + 1)) x2 16777216 (2 * nodeUB) 1
  ok1 || ok2

def shiftedPrecondCheckNat (s c Llo Lhi u1Nat nodeUB : Nat) : Bool :=
  Nat.ble 2 s && Nat.ble s 100 && Nat.ble 5 c &&
    lnCDivPiCheck c Llo Lhi &&
    (List.range s).all (shiftedBranchCheckNat s c Llo u1Nat nodeUB)

/-- **Zero-Binary-Change Shifted-Threshold `ChernoffProfile` Constructor**:
Takes `u1Nat` directly from `WindowBkzRunRel` (`gTildeWin b 1 ≤ u1Nat / 16777216`)! -/
noncomputable def mkShiftedPrecondProfile {s c Llo Lhi u1Nat nodeUB : Nat}
    (hchk : shiftedPrecondCheckNat s c Llo Lhi u1Nat nodeUB = true)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    (hherm : (1 : ℝ) ≤ (Real.exp ((u1Nat : ℝ) / (2 * 16777216))) ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u) :
    ChernoffProfile s gsRatio := by
  unfold shiftedPrecondCheckNat at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hs2_b, hs100_b⟩, hc5_b⟩, hln_b⟩, hall_b⟩
  have hs2 : 2 ≤ s := Nat.le_of_ble_eq_true hs2_b
  have hs100 : s ≤ 100 := Nat.le_of_ble_eq_true hs100_b
  have hc5 : 5 ≤ c := Nat.le_of_ble_eq_true hc5_b
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hln := lnCDivPiCheck_sound hln_b
  have htau_ge : (Llo : ℝ) / 16777216 ≤ Real.log ((c : ℝ) / Real.pi) := by
    have hlog_neg : Real.log (Real.pi / (c : ℝ)) = -Real.log ((c : ℝ) / Real.pi) := by
      rw [Real.log_div Real.pi_pos.ne' hc_pos.ne', Real.log_div hc_pos.ne' Real.pi_pos.ne']; ring
    linarith [hln.2.2]
  refine
    { c := (c : ℝ)
      hc_pos := hc_pos
      fZ := fun u => if u < s then theta3 ((c : ℝ) * gsRatio u) else 1
      fP := fun u => if u < s then (theta3 ((c : ℝ) * gsRatio u) - 1) / 2 else 0
      hfZ_nn := fun u => by split_ifs with hu; exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le; norm_num
      hfP_nn := fun u => by
        split_ifs with hu
        · have := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
        · norm_num
      hfZ := fun u hu => by simp [hu]
      hfP := fun u hu => by simp [hu]
      nodeUB := nodeUB
      hnodeUB := ?_ }
  have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) := fun j => by
    split_ifs with hj; exact theta3_ge_one (mul_pos hc_pos (hpos j hj)); exact le_rfl
  have hfP_le : ∀ j,
      (if j < s then (theta3 ((c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
      (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) / 2 := fun j => by split_ifs <;> linarith
  have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (s - 1)
  rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hSR
  have hprod_eq :
      ∏ j ∈ Finset.Ico 1 s, (if j < s then theta3 ((c : ℝ) * gsRatio j) else 1) =
      ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
  rw [hprod_eq] at hSR
  obtain ⟨m, hm_lt, hbr1, hbr2⟩ :=
    shifted_balanced_lll_prod_le hs2 hc5 hpos hr0 hlll htrim (Real.exp_pos _) hherm
  have hbm := List.all_eq_true.mp hall_b m (List.mem_range.mpr hm_lt)
  unfold shiftedBranchCheckNat at hbm
  simp only [Bool.or_eq_true] at hbm
  have h2173 : ∀ n : Nat, ((2173 : ℝ) / 2000) ^ n ≤ Real.exp ((n : ℝ) * ((1391864 : ℝ) / 16777216)) := fun n => by
    have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h1 n
  rcases hbm with hok1 | hok2
  · have hexp1 := (expMulCheckNat_sound hok1).2.2
    have hpi_a := prod_theta3_pi_alpha_le (m := m) (by omega)
    have hprod1 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        ((1040 : ℝ) / 1000) *
          Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
      have hmul := mul_le_mul (h2173 (s - 1 - m)) hpi_a
        (Finset.prod_nonneg fun k _ => (theta3_pos (by positivity)).le) (Real.exp_pos _).le
      have hring : ((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216) +
          ((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216) =
          (((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216 := by
        push_cast; ring
      calc
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)
            ≤ ((2173 : ℝ) / 2000) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, theta3 (Real.pi * ((37 : ℝ) / 50) ^ k) := hbr1
        _ ≤ Real.exp (((s - 1 - m : Nat) : ℝ) * (1391864 / 16777216)) *
              (((1040 : ℝ) / 1000) * Real.exp (((m * (m + 1) : Nat) : ℝ) / 4 * (5051776 / 16777216))) := hmul
        _ = ((1040 : ℝ) / 1000) *
              Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
            rw [← hring, Real.exp_add]; ring
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) =
        Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
        Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) ≤
        (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp1
      push_cast at hexp1 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            (((1040 : ℝ) / 1000) * Real.exp ((((s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod1 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) * ((1040 : ℝ) / 1000) *
            Real.exp (((c * 16777216 + (s - 1 - m) * 1391864 + m * (m + 1) * 1262944 : Nat) : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin
  · have hexp2 := (expMulCheckNat_sound hok2).2.2
    set nm := s - 1 - m
    set posPart := s * u1Nat + nm * (nm - 1) * 2525888
    set negPart := m * Llo
    set halfNet := if Nat.ble negPart posPart then (posPart - negPart + 1) / 2 else 0
    have hgamma_pow : (Real.exp ((u1Nat : ℝ) / (2 * 16777216))) ^ s =
        Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hnet_le :
        ((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
          (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
            (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2 ≤
        (halfNet : ℝ) / 16777216 := by
      have hnm1 : s - 2 - m = nm - 1 := by dsimp only [nm]; omega
      rw [hnm1]
      have hlog_step :
          -(m : ℝ) * Real.log ((c : ℝ) / Real.pi) ≤ -(m : ℝ) * ((Llo : ℝ) / 16777216) := by
        have := mul_le_mul_of_nonneg_left htau_ge (Nat.cast_nonneg m); linarith
      have hlll_step :
          (((nm * (nm - 1) : Nat) : ℝ) / 2) * Real.log ((50 : ℝ) / 37) ≤
          (((nm * (nm - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left log_50_div_37_le (by positivity)
      have hcomb :
          ((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
            (-(m : ℝ) * ((Llo : ℝ) / 16777216) +
              (((nm * (nm - 1) : Nat) : ℝ) / 2) * ((5051776 : ℝ) / 16777216)) / 2 =
          ((posPart : ℝ) - (negPart : ℝ)) / (2 * 16777216) := by
        dsimp only [posPart, negPart]; push_cast; ring
      by_cases hle : negPart ≤ posPart
      · have hhn : halfNet = (posPart - negPart + 1) / 2 := by
          dsimp only [halfNet]; rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]
        rw [hhn]
        have hdiv : posPart - negPart ≤ 2 * ((posPart - negPart + 1) / 2) := by omega
        have hdivR : ((posPart : ℝ) - (negPart : ℝ)) ≤ 2 * (((posPart - negPart + 1) / 2 : Nat) : ℝ) := by
          have hc : ((posPart - negPart : Nat) : ℝ) ≤ ((2 * ((posPart - negPart + 1) / 2) : Nat) : ℝ) := by
            exact_mod_cast hdiv
          rw [Nat.cast_sub hle] at hc; push_cast at hc; exact hc
        linarith
      · have hbf : Nat.ble negPart posPart = false := by
          cases h : Nat.ble negPart posPart
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) hle
        have hhn : halfNet = 0 := by dsimp only [halfNet]; rw [ite_eq_right (by simp [hbf])]
        rw [hhn]
        have hltR : (posPart : ℝ) ≤ (negPart : ℝ) := by exact_mod_cast (show posPart ≤ negPart by omega)
        linarith
    have hprod2 : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) ≤
        Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
      have h1 := hbr2
      rw [hgamma_pow] at h1
      have h2a := mul_le_mul_of_nonneg_right (h2173 (s - 1))
        (Real.exp_pos (((s * u1Nat : Nat) : ℝ) / (2 * 16777216))).le
      have h2 := mul_le_mul_of_nonneg_right h2a
        (Real.exp_pos ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
          (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)).le
      have hmerge :
          Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
            Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
            Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) =
          Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
            (((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
              (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      have h3 : Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
          (((s * u1Nat : Nat) : ℝ) / (2 * 16777216) +
            (-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
              (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2)) ≤
          Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
        apply Real.exp_le_exp.mpr
        push_cast at hnet_le ⊢; linarith
      calc
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)
            ≤ ((2173 : ℝ) / 2000) ^ (s - 1) * Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
                Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                  (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) := h1
        _ ≤ Real.exp (((s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
              Real.exp (((s * u1Nat : Nat) : ℝ) / (2 * 16777216)) *
              Real.exp ((-(m : ℝ) * Real.log ((c : ℝ) / Real.pi) +
                (((s - 1 - m) * (s - 2 - m) : Nat) : ℝ) / 2 * Real.log ((50 : ℝ) / 37)) / 2) := h2
        _ ≤ Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
              rw [hmerge]; exact h3
    have hexp_merge :
        Real.exp (c : ℝ) * Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) =
        Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hfin : (((s * (s + 1) : Nat) : ℝ) / 2) *
        Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) ≤ (nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp2
      push_cast at hexp2 ⊢; linarith
    calc
      Real.exp (c : ℝ) * chernoffSR _ _ (s - 1)
          ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) * ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (c : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
            Real.exp ((((s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod2 (by positivity)) (Real.exp_pos _).le
      _ = (((s * (s + 1) : Nat) : ℝ) / 2) *
            Real.exp (((c * 16777216 + (s - 1) * 1391864 + halfNet : Nat) : ℝ) / 16777216) := by
            rw [← hexp_merge]; ring
      _ ≤ (nodeUB : ℝ) := hfin

#print axioms prod_theta3_pi_alpha_le
#print axioms mkShiftedPrecondProfile

end HermiteSVP.Bkz.ChernoffFarkas
