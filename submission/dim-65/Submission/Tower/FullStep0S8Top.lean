import Submission.Tower.FullStep0UVec

/-!
# Step 0 Core-10 `fpRTop`, Basis Helpers & `UVec16` Wrappers (`FullStep0S8Top`)

1. Certified `coreRoot1M` table (`11 ≤ j ≤ 28`) + exact `step0_rtop_core10_{primal,dual}`.
2. Block preservation helpers (`bD`, `dev`, `gsSq`, `geom_mean_drop`, `FPCholeskyInvTight` prefix).
3. Exact `evalPrunedDBKZ` loop induction helpers (`uvec16_runPrunedTour_*`).
4. Tight `step0_uvec16Dual_tight` and `step0_uvec16Primal_tight` (`CY_UVEC16 = 2 * 10^20`).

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
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Certified Core-10 `coreRoot1M` & `hRtop_le` Theorems
-- =====================================================================

/-- Certified ceiling bounds (in `1/10^6` units) for `(hmCeil100k j / 10^5)^(1/(j-1))` (`j = 11..28`). -/
def coreRoot1MList : List Nat :=
  [ 1047091, 1045139, 1043397, 1041827, 1040402, 1039101
  , 1039101, 1039101, 1039103, 1039107, 1039114, 1039128
  , 1039149, 1039180, 1039222, 1039277, 1039345, 1039428
  ]

def coreRoot1M (j : Nat) : Nat := (coreRoot1MList[j - 11]?).getD 1047091

def coreProd1M (m : Nat) : ℚ :=
  ∏ j ∈ Finset.Icc 11 m, ((coreRoot1M j : ℚ) / 1000000)

def coreProdNum (m : Nat) : Nat :=
  ∏ j ∈ Finset.Icc 11 m, coreRoot1M j

def coreProdDen (m : Nat) : Nat :=
  1000000 ^ (m - 10)

theorem coreProd1M_eq_div {m : Nat} (hm10 : 10 ≤ m) :
    coreProd1M m = (coreProdNum m : ℚ) / (coreProdDen m : ℚ) := by
  unfold coreProd1M coreProdNum coreProdDen
  rw [Finset.prod_div_distrib, Nat.cast_prod, Finset.prod_const, Nat.card_Icc,
      show m + 1 - 11 = m - 10 by omega, Nat.cast_pow, Nat.cast_ofNat]

theorem hmCeil100k_10_eq : hmCeil100k 10 = 154210 := by decide

theorem check_coreRoot1M_all :
    (List.range 18).all (fun i =>
      let j := 11 + i
      decide (hmCeil100k j * 1000000 ^ (j - 1) ≤ (coreRoot1M j) ^ (j - 1) * 100000)) = true := by
  decide

theorem check_core10_abound28_all :
    (List.range 18).all (fun i =>
      let m := 11 + i
      let r := m - 1
      let Pnum := coreProdNum m
      let Pden := coreProdDen m
      let h10 := hmCeil100k 10
      let hm := hmCeil100k m
      decide (1001001 * 1000001 * (h10 * hm * Pnum) ^ 2 ≤
        (aBound28_136 r) ^ 2 * 10 ^ 26 * Pden ^ 2)) = true := by
  decide

private theorem step0_core10_abound28_real {m : Nat} (hm11 : 11 ≤ m) (hm28 : m ≤ 28) :
    (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 ≤
    ((aBound28_136 (m - 1) : ℝ) / 1000) ^ 2 := by
  have hnat : 1001001 * 1000001 * (hmCeil100k 10 * hmCeil100k m * coreProdNum m) ^ 2 ≤
      (aBound28_136 (m - 1)) ^ 2 * 10 ^ 26 * (coreProdDen m) ^ 2 := by
    have h := List.all_eq_true.mp check_core10_abound28_all (m - 11) (List.mem_range.mpr (by omega))
    rw [show 11 + (m - 11) = m by omega] at h
    exact of_decide_eq_true h
  have hR : (1001001 * 1000001 : ℝ) * ((hmCeil100k 10 : ℝ) * (hmCeil100k m : ℝ) * (coreProdNum m : ℝ)) ^ 2 ≤
      (aBound28_136 (m - 1) : ℝ) ^ 2 * (10 : ℝ) ^ 26 * (coreProdDen m : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hP : (coreProd1M m : ℝ) = (coreProdNum m : ℝ) / (coreProdDen m : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (coreProd1M_eq_div (by omega : 10 ≤ m))
    simpa only [Rat.cast_div, Rat.cast_natCast] using this
  have hden_pos : (0 : ℝ) < (coreProdDen m : ℝ) := by
    exact_mod_cast (by unfold coreProdDen; exact pow_pos (by decide) _)
  rw [hP]
  have hrew : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((hmCeil100k 10 : ℝ) / 100000 * ((hmCeil100k m : ℝ) / 100000) * ((coreProdNum m : ℝ) / (coreProdDen m : ℝ))) ^ 2 =
      ((1001001 * 1000001 : ℝ) * ((hmCeil100k 10 : ℝ) * (hmCeil100k m : ℝ) * (coreProdNum m : ℝ)) ^ 2) /
      ((10 : ℝ) ^ 32 * (coreProdDen m : ℝ) ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [hrew, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (1000 : ℝ) ^ 2)
  linarith only [hmul]

theorem step0_h_eff_le_hmCeil100k {m : Nat} (h1 : 10 ≤ m) (h2 : m ≤ 28) :
    (if m ≤ 16 then
      Real.sqrt ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))) *
        Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))
     else Real.exp ((uvec16LogBound_136 m : ℝ) / (SCALE : ℝ))) ≤
    (hmCeil100k m : ℝ) / 100000 := by
  by_cases h16 : m ≤ 16
  · rw [ite_eq_left h16]
    have hb := blich_10_16_sqrt_le h1 h16
    have hs := step0_sqrt_1002_1000_le
    have hmul := mul_le_mul hb hs (Real.sqrt_nonneg _) (by positivity)
    set x := (blich10To16List[m - 10]?).getD 177593
    have hdiv : x * 1001 ≤ (x * 1001 / 1000 + 1) * 1000 := by omega
    have hdivR : (x : ℝ) * 1001 ≤ ((x * 1001 / 1000 + 1 : Nat) : ℝ) * 1000 := by exact_mod_cast hdiv
    refine hmul.trans ?_
    unfold hmCeil100k; rw [ite_eq_left h16]
    rw [show (x : ℝ) / 100000 * (1001 / 1000) = ((x : ℝ) * 1001) / (100000 * 1000) by ring,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hdivR]
  · rw [ite_eq_right h16]
    unfold hmCeil100k; rw [ite_eq_right h16]
    exact exp_u16_136_le (by omega) h2

theorem step0_hmCeil_root_le {j : Nat} (h1 : 11 ≤ j) (h2 : j ≤ 28) :
    ((hmCeil100k j : ℝ) / 100000) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ)) ≤
      (coreRoot1M j : ℝ) / 1000000 := by
  have hchk : hmCeil100k j * 1000000 ^ (j - 1) ≤ (coreRoot1M j) ^ (j - 1) * 100000 := by
    have h := List.all_eq_true.mp check_coreRoot1M_all (j - 11) (List.mem_range.mpr (by omega))
    rw [show 11 + (j - 11) = j by omega] at h
    exact of_decide_eq_true h
  have hQ : (hmCeil100k j : ℝ) / 100000 ≤ ((coreRoot1M j : ℝ) / 1000000) ^ (j - 1) := by
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast hchk
  have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hpow := Real.rpow_le_rpow (by positivity) hQ (by positivity : (0 : ℝ) ≤ 1 / ((j - 1 : Nat) : ℝ))
  rwa [← Real.rpow_natCast _ (j - 1), ← Real.rpow_mul (by positivity),
       mul_one_div_cancel hj1_pos.ne', Real.rpow_one] at hpow

/-- Core-10 `hRtop_le` for `aBound28_136` (primal, `q ≤ 28`):
combines `r < 10` (`0.99-LLL` Siegel) and `10 ≤ r < q` (Core-10 telescope `P_10 ≤ (∏ h_j^{2/(j-1)}) P_{r+1}`). -/
theorem step0_rtop_core10_primal {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega))
    (hlov10 : ∀ r (hr : r + 1 < 10), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega))
    (hcore10 : gsSq (rowToCol B) a ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / 10))
    (hsuff : ∀ m, 11 ≤ m → m ≤ q →
      (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (m - 1))) :
    ∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound28_136 r : ℝ) / 1000 := by
  intro r hr
  refine step0_sqrt_rtop_of_gsSq_ratio (by omega) hq28 hr haq hk65 hchol hG_le hgs_le hgs_lb hlow (by positivity) ?_
  by_cases hr10 : r < 10
  · have hchk : (List.range 16).all (fun i =>
        decide (1001001 * 1000001 * 136 ^ i ≤ (aBound16_136 i) ^ 2 * 10 ^ 6 * 100 ^ i)) = true := by decide
    have hsiegel : (gsSqQ B a (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
      have h1 := step0_siegel_ratio_le (B := B) (a := a) (b := a + 10) (by omega) (fun i hi hai => by
        have := hlov10 (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a) (v := a + r) le_rfl (by omega) (by omega)
      have h1R := Rat.cast_le (K := ℝ).mpr h1; push_cast at h1R
      simpa only [show a + r - a = r by omega] using h1R
    have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
    have hdiv : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := by
      rwa [div_le_iff₀ hgsr]
    rw [aBound28_eq_16_of_lt_10 hr10]
    have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
    calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ))
        ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
          rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
              ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hc]
  · set m := r + 1
    have hm11 : 11 ≤ m := by omega
    have hmq : m ≤ q := by omega
    let P : Nat → ℝ := fun t => (∏ i ∈ Finset.range t, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (t : ℝ))
    have hgs_pos : ∀ i < q, 0 < gsSq (rowToCol B) (a + i) := fun i hi => by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      exact_mod_cast (bStar_props B hchol.hdet (a + i) (by omega)).2.1
    have hP_pos : ∀ t, 1 ≤ t → t ≤ q → 0 < P t := fun t ht1 htq =>
      Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hgs_pos i (by have := Finset.mem_range.mp hi; omega)) _
    have hdrop : ∀ j, 11 ≤ j → j ≤ q →
        P (j - 1) ≤ ((coreRoot1M j : ℝ) / 1000000) ^ 2 * P j := fun j hj1 hjq => by
      have hsj := hsuff j hj1 hjq
      have hsplit : ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + i) =
          (∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + i)) * gsSq (rowToCol B) (a + (j - 1)) := by
        have := Finset.prod_range_succ (fun i => gsSq (rowToCol B) (a + i)) (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
      have hPj_pow : P j ^ j = ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hgs_pos i (by have := Finset.mem_range.mp hi; omega)).le),
            one_div_mul_cancel hj_pos.ne', Real.rpow_one]
      have hPjm1_pow : P (j - 1) ^ (j - 1) = ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => (hgs_pos i (by have := Finset.mem_range.mp hi; omega)).le),
            one_div_mul_cancel hj1_pos.ne', Real.rpow_one]
      have hpow_le : P (j - 1) ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * P j ^ (j - 1) := by
        have h1 : P (j - 1) ^ (j - 1) * gsSq (rowToCol B) (a + (j - 1)) = P j * P j ^ (j - 1) := by
          rw [hPjm1_pow, ← hsplit, ← hPj_pow]
          conv_rhs => rw [← pow_succ']
          rw [show j - 1 + 1 = j by omega]
        have h2 : P j * P j ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (j - 1)) * P j ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hsj (pow_nonneg (hP_pos j (by omega) hjq).le _)
        have hgp := hgs_pos (j - 1) (by omega)
        exact le_of_mul_le_mul_right (by linarith only [h1, h2]) hgp
      have hrt := Real.rpow_le_rpow (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((j - 1 : Nat) : ℝ))
      rw [← Real.rpow_natCast (P (j - 1)), ← Real.rpow_mul (hP_pos (j - 1) (by omega) (by omega)).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (pow_nonneg (hP_pos j (by omega) hjq).le _),
          ← Real.rpow_natCast (P j), ← Real.rpow_mul (hP_pos j (by omega) hjq).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one] at hrt
      have hh_sq : (((hmCeil100k j : ℝ) / 100000) ^ 2) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ)) =
          (((hmCeil100k j : ℝ) / 100000) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((hmCeil100k j : ℝ) / 100000), ← Real.rpow_mul (by positivity),
            mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [hh_sq] at hrt
      exact hrt.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (step0_hmCeil_root_le hj1 (by omega)) 2)
        (hP_pos j (by omega) hjq).le)
    have htele : ∀ t, 10 ≤ t → t ≤ q → P 10 ≤ (coreProd1M t : ℝ) ^ 2 * P t := by
      intro t ht10 htq
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h10 : t = 9
        · subst h10
          have hemp : coreProd1M 10 = 1 := by unfold coreProd1M; simp only [show Finset.Icc 11 10 = ∅ by decide, Finset.prod_empty]
          rw [hemp, Rat.cast_one, one_pow, one_mul]
        · have ht10' : 10 ≤ t := by omega
          have h1 := ih ht10' (by omega)
          have h2 := hdrop (t + 1) (by omega) htq
          have hprod_eq : coreProd1M (t + 1) = coreProd1M t * ((coreRoot1M (t + 1) : ℚ) / 1000000) := by
            unfold coreProd1M
            rw [show Finset.Icc 11 (t + 1) = insert (t + 1) (Finset.Icc 11 t) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          have hP_pos' : 0 ≤ P t := (hP_pos t (by omega) (by omega)).le
          calc P 10 ≤ (coreProd1M t : ℝ) ^ 2 * P t := h1
            _ ≤ (coreProd1M t : ℝ) ^ 2 * (((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * P (t + 1)) :=
                mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_cancel] using h2) (sq_nonneg _)
            _ = (coreProd1M (t + 1) : ℝ) ^ 2 * P (t + 1) := by rw [hprod_eq]; push_cast; ring
    have hgs0 : gsSq (rowToCol B) a = (gsSqQ B a (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)
    have hgsr : gsSq (rowToCol B) (a + r) = (gsSqQ B (a + r) (by omega) : ℝ) := gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)
    have hgsr_pos : 0 < gsSq (rowToCol B) (a + r) := hgs_pos r hr
    have hrat_core : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 := by
      rw [← hgs0, ← hgsr, div_le_iff₀ hgsr_pos]
      have h1 : P 10 ≤ (coreProd1M m : ℝ) ^ 2 * P m := htele m (by omega) hmq
      have h2 : P m ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + r) := by
        simpa only [show m - 1 = r by omega] using hsuff m hm11 hmq
      calc gsSq (rowToCol B) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * P 10 := hcore10
        _ ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * ((coreProd1M m : ℝ) ^ 2 * (((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + r))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring
    have hchk : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 ≤
        ((aBound28_136 r : ℝ) / 1000) ^ 2 := by
      simpa only [show m - 1 = r by omega] using step0_core10_abound28_real hm11 (by omega)
    exact (mul_le_mul_of_nonneg_left hrat_core (by norm_num)).trans hchk

/-- Dual mirror of `step0_rtop_core10_primal` for `fpDualD 384 q D a` (`q ≤ 28`). -/
theorem step0_rtop_core10_dual {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega))
    (hlov10 : ∀ r (hr : r + 1 < 10),
      gsSqQ B (a + (q - 10) + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + (q - 10) + r + 1) (by omega))
    (hcore10 : (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
      ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1)))
    (hpref : ∀ m, 11 ≤ m → m ≤ q →
      gsSq (rowToCol B) (a + (q - m)) ≤
        ((hmCeil100k m : ℝ) / 100000) ^ 2 *
          (∏ i ∈ Finset.range m, gsSq (rowToCol B) (a + (q - m) + i)) ^ ((1 : ℝ) / (m : ℝ))) :
    ∀ r < q, Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤
      (aBound28_136 r : ℝ) / 1000 := by
  intro r hr
  refine step0_sqrt_dualRTop_of_gsSq_ratio (by omega) hq28 hr haq hk65 hchol hG_le hgs_le hgs_lb hlow (by positivity) ?_
  by_cases hr10 : r < 10
  · have hchk : (List.range 16).all (fun i =>
        decide (1001001 * 1000001 * 136 ^ i ≤ (aBound16_136 i) ^ 2 * 10 ^ 6 * 100 ^ i)) = true := by decide
    have hsiegel : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
      have h1 := step0_siegel_ratio_le (B := B) (a := a + (q - 10)) (b := a + q) (by omega) (fun i hi hai => by
        have := hlov10 (i - (a + (q - 10))) (by omega)
        simpa only [show a + (q - 10) + (i - (a + (q - 10))) = i by omega,
          show i + 1 = a + (q - 10) + (i - (a + (q - 10))) + 1 by omega] using this)
        (u := a + (q - 1 - r)) (v := a + (q - 1)) (by omega) (by omega) (by omega)
      have h1R := Rat.cast_le (K := ℝ).mpr h1; push_cast at h1R
      simpa only [show a + (q - 1) - (a + (q - 1 - r)) = r by omega] using h1R
    have hgsr : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
    have hdiv : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := by
      rwa [div_le_iff₀ hgsr]
    rw [aBound28_eq_16_of_lt_10 hr10]
    have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
    calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
          ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ))
        ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
          rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
              ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hc]
  · set m := r + 1
    have hm11 : 11 ≤ m := by omega
    have hmq : m ≤ q := by omega
    let P : Nat → ℝ := fun t => (∏ i ∈ Finset.range t, gsSq (rowToCol B) (a + (q - t) + i)) ^ ((1 : ℝ) / (t : ℝ))
    have hgs_pos : ∀ i < q, 0 < gsSq (rowToCol B) (a + i) := fun i hi => by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      exact_mod_cast (bStar_props B hchol.hdet (a + i) (by omega)).2.1
    have hP_pos : ∀ t, 1 ≤ t → t ≤ q → 0 < P t := fun t ht1 htq =>
      Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => by
        have := Finset.mem_range.mp hi
        simpa only [Nat.add_assoc] using hgs_pos (q - t + i) (by omega)) _
    have hdrop : ∀ j, 11 ≤ j → j ≤ q →
        P j ≤ ((coreRoot1M j : ℝ) / 1000000) ^ 2 * P (j - 1) := fun j hj1 hjq => by
      have hpr := hpref j hj1 hjq
      have hsplit : ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + (q - j) + i) =
          gsSq (rowToCol B) (a + (q - j)) * ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + (q - (j - 1)) + i) := by
        have h1 := Finset.prod_range_succ' (fun i => gsSq (rowToCol B) (a + (q - j) + i)) (j - 1)
        rw [show j - 1 + 1 = j by omega, Nat.add_zero] at h1
        rw [h1, mul_comm]; congr 1
        exact Finset.prod_congr rfl fun i _ => by congr 1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
      have hPj_pow : P j ^ j = ∏ i ∈ Finset.range j, gsSq (rowToCol B) (a + (q - j) + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => by
          have := Finset.mem_range.mp hi; simpa only [Nat.add_assoc] using (hgs_pos (q - j + i) (by omega)).le),
          one_div_mul_cancel hj_pos.ne', Real.rpow_one]
      have hPjm1_pow : P (j - 1) ^ (j - 1) = ∏ i ∈ Finset.range (j - 1), gsSq (rowToCol B) (a + (q - (j - 1)) + i) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i hi => by
          have := Finset.mem_range.mp hi; simpa only [Nat.add_assoc] using (hgs_pos (q - (j - 1) + i) (by omega)).le),
          one_div_mul_cancel hj1_pos.ne', Real.rpow_one]
      have hpow_le : P j ^ (j - 1) ≤ ((hmCeil100k j : ℝ) / 100000) ^ 2 * P (j - 1) ^ (j - 1) := by
        have h1 : P j * P j ^ (j - 1) = gsSq (rowToCol B) (a + (q - j)) * P (j - 1) ^ (j - 1) := by
          rw [hPjm1_pow, ← hsplit, ← hPj_pow]
          conv_lhs => rw [← pow_succ']
          rw [show j - 1 + 1 = j by omega]
        have h2 : gsSq (rowToCol B) (a + (q - j)) * P (j - 1) ^ (j - 1) ≤
            ((hmCeil100k j : ℝ) / 100000) ^ 2 * P j * P (j - 1) ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hpr (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _)
        exact le_of_mul_le_mul_left (by linarith only [h1, h2]) (hP_pos j (by omega) hjq)
      have hrt := Real.rpow_le_rpow (pow_nonneg (hP_pos j (by omega) hjq).le _) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((j - 1 : Nat) : ℝ))
      rw [← Real.rpow_natCast (P j), ← Real.rpow_mul (hP_pos j (by omega) hjq).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (pow_nonneg (hP_pos (j - 1) (by omega) (by omega)).le _),
          ← Real.rpow_natCast (P (j - 1)), ← Real.rpow_mul (hP_pos (j - 1) (by omega) (by omega)).le,
          mul_one_div_cancel hj1_pos.ne', Real.rpow_one] at hrt
      have hh_sq : (((hmCeil100k j : ℝ) / 100000) ^ 2) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ)) =
          (((hmCeil100k j : ℝ) / 100000) ^ ((1 : ℝ) / ((j - 1 : Nat) : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((hmCeil100k j : ℝ) / 100000), ← Real.rpow_mul (by positivity),
            mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      rw [hh_sq] at hrt
      exact hrt.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (step0_hmCeil_root_le hj1 (by omega)) 2)
        (hP_pos (j - 1) (by omega) (by omega)).le)
    have htele : ∀ t, 10 ≤ t → t ≤ q → P t ≤ (coreProd1M t : ℝ) ^ 2 * P 10 := by
      intro t ht10 htq
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h10 : t = 9
        · subst h10
          have hemp : coreProd1M 10 = 1 := by unfold coreProd1M; simp only [show Finset.Icc 11 10 = ∅ by decide, Finset.prod_empty]
          rw [hemp, Rat.cast_one, one_pow, one_mul]
        · have h1 := ih (by omega) (by omega)
          have h2 := hdrop (t + 1) (by omega) htq
          have hprod_eq : coreProd1M (t + 1) = coreProd1M t * ((coreRoot1M (t + 1) : ℚ) / 1000000) := by
            unfold coreProd1M
            rw [show Finset.Icc 11 (t + 1) = insert (t + 1) (Finset.Icc 11 t) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
          calc P (t + 1) ≤ ((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * P t := by simpa only [Nat.add_sub_cancel] using h2
            _ ≤ ((coreRoot1M (t + 1) : ℝ) / 1000000) ^ 2 * ((coreProd1M t : ℝ) ^ 2 * P 10) :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = (coreProd1M (t + 1) : ℝ) ^ 2 * P 10 := by rw [hprod_eq]; push_cast; ring
    have hgs0 : gsSq (rowToCol B) (a + (q - m)) = (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) := by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      exact congrArg Rat.cast (by congr 1; omega)
    have hgsr : gsSq (rowToCol B) (a + (q - 1)) = (gsSqQ B (a + (q - 1)) (by omega) : ℝ) :=
      gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)
    have hgsr_pos : 0 < gsSq (rowToCol B) (a + (q - 1)) := hgs_pos (q - 1) (by omega)
    have hrat_core : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 := by
      rw [← hgs0, ← hgsr, div_le_iff₀ hgsr_pos]
      calc gsSq (rowToCol B) (a + (q - m))
          ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * P m := hpref m hm11 hmq
        _ ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * ((coreProd1M m : ℝ) ^ 2 * P 10) :=
            mul_le_mul_of_nonneg_left (htele m (by omega) hmq) (sq_nonneg _)
        _ ≤ ((hmCeil100k m : ℝ) / 100000) ^ 2 * ((coreProd1M m : ℝ) ^ 2 * (((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore10 (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    have hchk : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
        (((hmCeil100k 10 : ℝ) / 100000) * ((hmCeil100k m : ℝ) / 100000) * (coreProd1M m : ℝ)) ^ 2 ≤
        ((aBound28_136 r : ℝ) / 1000) ^ 2 := by
      simpa only [show m - 1 = r by omega] using step0_core10_abound28_real hm11 (by omega)
    exact (mul_le_mul_of_nonneg_left hrat_core (by norm_num)).trans hchk

-- =====================================================================
-- Section 2: Block Preservation & Basis Bound Helpers
-- =====================================================================

theorem step0_gsSq_congr_prefix {k r : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0) (hr : r < k)
    (hfix : ∀ i (hi : i < k), i ≤ r → B2 ⟨i, hi⟩ = B1 ⟨i, hi⟩) :
    gsSqQ B2 r hr = gsSqQ B1 r hr := by
  have hbD : ∀ t ≤ r + 1, bD (gramMat B2) t = bD (gramMat B1) t := fun t ht => by
    unfold bD
    rw [dite_eq_left (by omega : t ≤ k), dite_eq_left (by omega : t ≤ k)]
    congr 1; apply Matrix.ext; intro i j
    dsimp only [Matrix.of_apply, gramMat]
    rw [hfix i.val (by omega) (by omega), hfix j.val (by omega) (by omega)]
  have hsplit : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
      (bD (gramMat M) (r + 1) : ℚ) = (bD (gramMat M) r : ℚ) * gsSqQ M r hr := fun M hM => by
    rw [bD_eq_prod_gsSqQ M hM (by omega : r + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : r ≤ k),
        Fin.prod_univ_castSucc]; rfl
  have hp : (0 : ℚ) < (bD (gramMat B1) r : ℚ) := by
    rw [bD_eq_prod_gsSqQ B1 hdet1 (by omega : r ≤ k)]
    exact Finset.prod_pos fun i _ => (bStar_props B1 hdet1 i.val (by omega)).2.1
  have hbr : (bD (gramMat B2) r : ℚ) = (bD (gramMat B1) r : ℚ) := by exact_mod_cast hbD r (by omega)
  have hbr1 : (bD (gramMat B2) (r + 1) : ℚ) = (bD (gramMat B1) (r + 1) : ℚ) := by exact_mod_cast hbD (r + 1) le_rfl
  have heq : (bD (gramMat B1) r : ℚ) * gsSqQ B2 r hr = (bD (gramMat B1) r : ℚ) * gsSqQ B1 r hr := by
    rw [← hbr, ← hsplit B2 hdet2, hbr1, hsplit B1 hdet1, hbr]
  exact mul_left_cancel₀ hp.ne' heq

theorem step0_bD_congr_block {k a n : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock a n B1 B2) (han : a + n ≤ k) :
    bD (gramMat B2) a = bD (gramMat B1) a ∧
    bD (gramMat B2) (a + n) = bD (gramMat B1) (a + n) := by
  constructor
  · unfold bD
    rw [dite_eq_left (by omega : a ≤ k), dite_eq_left (by omega : a ≤ k)]
    congr 1; apply Matrix.ext; intro i j
    dsimp only [Matrix.of_apply, gramMat]
    rw [hblk.fixLeft ⟨i.val, by omega⟩ i.isLt, hblk.fixLeft ⟨j.val, by omega⟩ j.isLt]
  · have hfwd : ∀ i : Fin (a + n), ∃ c : Fin (a + n) → Int,
        ∀ r : Fin k, B2 ⟨i.val, by omega⟩ r = ∑ j : Fin (a + n), c j * B1 ⟨j.val, by omega⟩ r := fun i => by
      by_cases hia : i.val < a
      · exact ⟨fun j => if j = i then 1 else 0, fun r => by
          rw [hblk.fixLeft ⟨i.val, by omega⟩ hia, Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul]
          · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h⟩
      · obtain ⟨c, hc0, hc⟩ := hblk.spanBlock ⟨i.val, by omega⟩ (by dsimp only; omega) i.isLt
        exact ⟨fun j => c ⟨j.val, by omega⟩, fun r => by
          rw [hc r]
          symm
          calc ∑ j : Fin (a + n), c ⟨j.val, by omega⟩ * B1 ⟨j.val, by omega⟩ r
              = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + n), c j * B1 j r :=
                Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
                  (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                  (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                  (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl)
            _ = ∑ j : Fin k, c j * B1 j r := by
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                intro j _ hj
                have : a + n ≤ j.val := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
                rw [hc0 j this, zero_mul]⟩
    choose C hC using hfwd
    let U : Matrix (Fin (a + n)) (Fin (a + n)) Int := Matrix.of C
    let M1 : Matrix (Fin (a + n)) (Fin k) Int := Matrix.of fun i r => B1 ⟨i.val, by omega⟩ r
    let M2 : Matrix (Fin (a + n)) (Fin k) Int := Matrix.of fun i r => B2 ⟨i.val, by omega⟩ r
    have hmul : M2 = U * M1 := Matrix.ext fun i r => by
      dsimp only [M2, M1, U, Matrix.of_apply, Matrix.mul_apply]; exact hC i r
    let G1 : Matrix (Fin (a + n)) (Fin (a + n)) Int := Matrix.of fun i j => gramMat B1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let G2 : Matrix (Fin (a + n)) (Fin (a + n)) Int := Matrix.of fun i j => gramMat B2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hgram : G2 = U * G1 * U.transpose := by
      have hG1 : G1 = M1 * M1.transpose := Matrix.ext fun i j => rfl
      have hG2 : G2 = M2 * M2.transpose := Matrix.ext fun i j => rfl
      rw [hG1, hG2, hmul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M1]
    have hW_unit : U.det = 1 ∨ U.det = -1 := by
      let W : Matrix (Fin k) (Fin k) Int := Matrix.of fun i j =>
        if hi : i.val < a + n then
          if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if i = j then 1 else 0
      have hW_mul : Matrix.of B2 = W * Matrix.of B1 := Matrix.ext fun i r => by
        dsimp only [Matrix.of_apply, Matrix.mul_apply, W]
        by_cases hi : i.val < a + n
        · simp only [hi, ↓reduceDIte]
          rw [hC ⟨i.val, hi⟩ r]
          calc ∑ j : Fin (a + n), U ⟨i.val, hi⟩ j * B1 ⟨j.val, by omega⟩ r
              = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + n),
                  (if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * B1 j r :=
                Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
                  (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                  (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                  (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun j _ => by simp only [j.isLt, ↓reduceDIte])
            _ = ∑ j : Fin k, (if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * B1 j r := by
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                intro j _ hj
                have hge : ¬j.val < a + n := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
                simp only [hge, ↓reduceDIte, zero_mul]
        · simp only [hi, ↓reduceDIte]
          rw [hblk.fixRight i (by omega), Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul]
          · intro j _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
      have hWd : W.det = 1 ∨ W.det = -1 := by
        have hd := congrArg Matrix.det hW_mul; rw [Matrix.det_mul] at hd
        have hab : |(Matrix.of B2).det| = |(Matrix.of B1).det| := abs_det_eq_of_sameRowLat hblk.sameLat
        have h1 : |W.det| * |(Matrix.of B1).det| = 1 * |(Matrix.of B1).det| := by
          rw [one_mul, ← abs_mul, ← hd, hab]
        have h2 : |W.det| = 1 := mul_right_cancel₀ (abs_ne_zero.mpr hdet1) h1
        exact (abs_eq (by norm_num : (0 : Int) ≤ 1)).mp h2
      have hW_det_eq : W.det = U.det := by
        let e : Fin (a + n) ⊕ Fin (k - (a + n)) ≃ Fin k :=
          finSumFinEquiv.trans (finCongr (by omega))
        have hbl : W.submatrix e e = Matrix.fromBlocks U 0 0 (1 : Matrix (Fin (k - (a + n))) (Fin (k - (a + n))) Int) := by
          apply Matrix.ext; rintro (i | i) (j | j) <;>
            simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
              e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
              finSumFinEquiv_apply_right, W, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
          · simp only [i.isLt, j.isLt, ↓reduceDIte]
          · simp only [i.isLt, show ¬(a + n + j.val < a + n) by omega, ↓reduceDIte]
          · simp only [show ¬(a + n + i.val < a + n) by omega, ↓reduceDIte]
            rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
          · simp only [show ¬(a + n + i.val < a + n) by omega, ↓reduceDIte]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]
            · rw [ite_eq_right (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), ite_eq_right hij]
        have hre : (Matrix.reindex e.symm e.symm W).det = W.det := Matrix.det_reindex_self e.symm W
        rw [← hre, Matrix.reindex_apply, Equiv.symm_symm, hbl,
            Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      rwa [← hW_det_eq]
    unfold bD
    rw [dite_eq_left han, dite_eq_left han]
    change G2.det = G1.det
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq : U.det * U.det = 1 := by rcases hW_unit with h | h <;> rw [h] <;> decide
    rw [show U.det * G1.det * U.det = G1.det * (U.det * U.det) by ring, hsq, mul_one]

theorem step0_dev_congr_block {k a n t : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock a n B1 B2) (han : a + n ≤ k) (ht : t ≤ k)
    (hout : t ≤ a ∨ a + n ≤ t) :
    dev (rowToCol B2) t = dev (rowToCol B1) t := by
  have hlogVol_eq : ∀ s ≤ k, bD (gramMat B2) s = bD (gramMat B1) s →
      logVol (rowToCol B2) s = logVol (rowToCol B1) s := fun s hs h => by
    have hv : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
        vol (rowToCol M) s = (bD (gramMat M) s : ℝ) := fun M hM => by
      have hdetC : (rowToCol M).det ≠ 0 := by have : rowToCol M = (Matrix.of M).transpose := rfl; rwa [this, Matrix.det_transpose]
      rw [show vol (rowToCol M) s = ∏ i ∈ Finset.range s, gsSq (rowToCol M) i by
            have := vol_div_eq_prod_gsSq hdetC 0 s; simpa only [Nat.zero_add, vol_zero, div_one] using this]
      have h1 := bD_eq_prod_gsSqQ M hM hs
      have hR := congrArg (fun x : ℚ => (x : ℝ)) h1; push_cast at hR
      rw [hR, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => gsSq_rowToCol_eq_gsSqQ M hM (by omega)
    unfold logVol; rw [hv B2 hdet2, hv B1 hdet1, h]
  have hlogVol_t : logVol (rowToCol B2) t = logVol (rowToCol B1) t := by
    apply hlogVol_eq t ht
    rcases hout with hta | hat
    · unfold bD
      rw [dite_eq_left ht, dite_eq_left ht]
      congr 1; apply Matrix.ext; intro i j
      dsimp only [Matrix.of_apply, gramMat]
      rw [hblk.fixLeft ⟨i.val, by omega⟩ (by dsimp only; omega), hblk.fixLeft ⟨j.val, by omega⟩ (by dsimp only; omega)]
    · have hsub : SameRowBlock 0 t B1 B2 :=
        step0_sameRowBlock_of_sub (a1 := 0) (q1 := t) (Nat.zero_le a) (by omega) hblk
      have := (step0_bD_congr_block hdet1 hdet2 hsub (by omega)).2
      rwa [Nat.zero_add] at this
  have hlogVol_k : logVol (rowToCol B2) k = logVol (rowToCol B1) k := by
    have hsub : SameRowBlock 0 k B1 B2 :=
      step0_sameRowBlock_of_sub (a1 := 0) (q1 := k) (Nat.zero_le a) (by omega) hblk
    have := (step0_bD_congr_block hdet1 hdet2 hsub (by omega)).2
    rw [Nat.zero_add] at this
    exact hlogVol_eq k le_rfl this
  unfold dev; rw [hlogVol_t, hlogVol_k]

theorem step0_gsSq_prod_congr_block {k a n : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock a n B1 B2) (han : a + n ≤ k) :
    ∏ i ∈ Finset.range n, gsSq (rowToCol B2) (a + i) =
    ∏ i ∈ Finset.range n, gsSq (rowToCol B1) (a + i) := by
  have hbD := step0_bD_congr_block hdet1 hdet2 hblk han
  have hprod : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
      (bD (gramMat M) (a + n) : ℝ) = (bD (gramMat M) a : ℝ) * ∏ i ∈ Finset.range n, gsSq (rowToCol M) (a + i) := fun M hM => by
    have hdetC : (rowToCol M).det ≠ 0 := by have : rowToCol M = (Matrix.of M).transpose := rfl; rwa [this, Matrix.det_transpose]
    have hv : ∀ s ≤ k, vol (rowToCol M) s = (bD (gramMat M) s : ℝ) := fun s hs => by
      have := vol_div_eq_prod_gsSq hdetC 0 s; simp only [Nat.zero_add, vol_zero, div_one] at this
      rw [this]; have h1 := bD_eq_prod_gsSqQ M hM hs
      have hR := congrArg (fun x : ℚ => (x : ℝ)) h1; push_cast at hR
      rw [hR, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => gsSq_rowToCol_eq_gsSqQ M hM (by omega)
    rw [← hv (a + n) han, ← hv a (by omega), vol_add_eq_mul_prod_gsSq hdetC a n]
  have hp : (0 : ℝ) < (bD (gramMat B1) a : ℝ) := by
    have h1 := bD_eq_prod_gsSqQ B1 hdet1 (by omega : a ≤ k)
    have hpos : (0 : ℚ) < (bD (gramMat B1) a : ℚ) := by
      rw [h1]; exact Finset.prod_pos fun (j : Fin a) _ => (bStar_props B1 hdet1 j.val (by omega)).2.1
    exact_mod_cast hpos
  have hba : (bD (gramMat B2) a : ℝ) = (bD (gramMat B1) a : ℝ) := by exact_mod_cast hbD.1
  have hban : (bD (gramMat B2) (a + n) : ℝ) = (bD (gramMat B1) (a + n) : ℝ) := by exact_mod_cast hbD.2
  have heq : (bD (gramMat B1) a : ℝ) * ∏ i ∈ Finset.range n, gsSq (rowToCol B2) (a + i) =
      (bD (gramMat B1) a : ℝ) * ∏ i ∈ Finset.range n, gsSq (rowToCol B1) (a + i) := by
    rw [← hba, ← hprod B2 hdet2, hban, hprod B1 hdet1, hba]
  exact mul_left_cancel₀ hp.ne' heq

theorem step0_chol_prefix_congr {k a : Nat} {B1 B2 : Fin k → Fin k → Int}
    {MU1 MU2 : Nat → Nat → Int} {D1 D2 : Nat → Int} {G : Nat → ℚ}
    (hchol : FPCholeskyInvTight B1 MU1 D1 a 384 0 (136 / 100) G)
    (hdet2 : (Matrix.of B2).det ≠ 0)
    (hfix : ∀ r (hr : r < k), r < a → B2 ⟨r, hr⟩ = B1 ⟨r, hr⟩)
    (hD : ∀ i < a, D2 i = D1 i)
    (hMU : ∀ i < a, ∀ j < i, MU2 i j = MU1 i j) :
    FPCholeskyInvTight B2 MU2 D2 a 384 0 (136 / 100) G :=
  fsl_fpCholeskyInvTight_congr hchol
    (fun r hr => hfix r (Nat.lt_of_lt_of_le hr hchol.hi) hr)
    hdet2 hMU hD

end Submission.Tower
