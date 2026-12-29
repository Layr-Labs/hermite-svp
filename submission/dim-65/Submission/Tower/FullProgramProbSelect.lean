import Submission.Tower.FullProgramProbAnalytic
import Submission.Tower.FullProgramProbDist
import Submission.Tower.RodataTables
import Submission.Tower.RodataLoadCode
import Submission.Step0.UVecDim65Cert
import Submission.Math.Existence65
import Submission.Math.PrimalCE64
import Submission.Math.PrimalCE65

/-!
# Certified 26-Dimension Good-Prime Selection (`FullProgramProbSelect`)

Kernel-certified 26-dimension suffix dual bound (`suffix_dualMass_le_pMax`) and master
good-prime selection (`exists_good_prime_opt5c`) under locked `OPT-5C` (`k_tr = 18`, 1-FIFO).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Matrix Real
open Submission.Math.ProthPrimes Submission.Math.GaussianPoisson Submission.Math.TowerDistortion
open Submission.Math.Existence65 Submission.Math.PrimalCE64 Submission.Math.PrimalCE65

-- =====================================================================
-- Section 3: 26-Dim Certified Tables & Suffix Dual Upper Bound
-- =====================================================================

/-- Exact Step-0 per-suffix bound table `R_step0(r) * 10000` for `1 ≤ r ≤ 65`. -/
abbrev suffixBound10000Table : List Nat := Submission.Step0.UVecDim65Cert.suffixBound10000Table

noncomputable def step0SuffixR (r : Nat) : ℝ :=
  ((suffixBound10000Table.getD (r - 1) 60088 : Nat) : ℝ) / 10000

/-- Prime-independent reference `t_ref(m) * 100000` (`40 ≤ m ≤ 65`). -/
def tRef100kTable : List Nat :=
  [ 98104, 98294, 98556, 98890, 99300, 99787, 100783, 101906, 104646, 102591
  , 97505, 96127, 97319, 95965, 94651, 93374, 92133, 93374, 92148, 90955
  , 90193, 89451, 88333, 89635, 86942, 85891 ]

noncomputable def tRefOpt5C (m : Nat) : ℝ :=
  ((tRef100kTable.getD (m - 40) 85891 : Nat) : ℝ) / 100000

def tail100kTable : List Nat :=
  [ 24779, 30266, 36747, 44233, 52662, 61826, 73869, 85244, 96057, 94245
  , 77126, 74125, 86112, 83526, 80763, 77832, 74756, 87236, 84640, 81844
  , 81561, 81286, 78242, 90639, 77626, 74360 ]

def s0LLo100kTable : List Nat :=
  [ 137345, 137612, 135613, 136073, 136637, 137307, 138678, 140223, 143993, 141165
  , 134167, 132271, 133911, 132048, 130239, 128483, 126776, 128483, 126795, 125154
  , 124106, 125232, 123667, 123338, 123980, 122481 ]

def s0LHi100kTable : List Nat :=
  [ 137484, 137751, 135750, 136210, 136774, 137445, 138817, 140365, 144138, 141307
  , 134302, 132404, 134046, 132181, 130371, 128612, 126903, 128612, 126923, 125280
  , 124231, 125358, 123791, 123462, 124105, 122605 ]

def s0HHi100kTable : List Nat :=
  [ 145340, 145622, 146010, 146505, 147112, 147834, 149309, 150974, 155032, 151988
  , 144453, 142412, 144177, 142171, 140224, 138333, 136495, 138333, 136516, 134749
  , 133621, 132521, 130865, 132794, 132285, 130687 ]

private def yNumLTable : List Nat :=
  [ 113317, 112877, 116230, 115445, 114494, 113380, 111149, 108713, 103095, 107267
  , 118749, 122177, 119203, 122590, 126019, 129488, 132998, 129488, 132958, 136468
  , 138782, 136298, 139769, 140516, 120340, 123239 ]

private def pNumLTable : List Nat :=
  [ 892860, 893253, 890263, 890962, 891810, 892804, 894799, 896982, 902036, 898280
  , 888022, 884982, 887619, 884617, 881587, 878533, 875454, 878533, 875489, 872420
  , 870402, 872568, 869543, 868893, 886610, 884042 ]

def deg3Lb1000Table : List Nat := [9873, 6390, 4158, 2529, 1544, 809, 428, 220, 69]

def S15 : Nat := 10 ^ 15

/-- 7 repeated floor squarings in `10^15`-scale: sound lower bound for `(a / 10^6)^128`. -/
def pow2Dn7 (a1e6 : Nat) : Nat :=
  let s0 := a1e6 * 10 ^ 9
  let s1 := (s0 * s0) / S15
  let s2 := (s1 * s1) / S15
  let s3 := (s2 * s2) / S15
  let s4 := (s3 * s3) / S15
  let s5 := (s4 * s4) / S15
  let s6 := (s5 * s5) / S15
  (s6 * s6) / S15

theorem pow2Dn7_sound (a1e6 : Nat) :
    (pow2Dn7 a1e6 : ℝ) / (S15 : ℝ) ≤ ((a1e6 : ℝ) / 10 ^ 6) ^ 128 := by
  have hsq : ∀ x : Nat, ((x * x / S15 : Nat) : ℝ) / (S15 : ℝ) ≤ ((x : ℝ) / (S15 : ℝ)) ^ 2 := fun x => by
    have h1 : ((x * x / S15 : Nat) : ℝ) * (S15 : ℝ) ≤ (x : ℝ) * (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (x * x) S15
    have hS : (0 : ℝ) < (S15 : ℝ) := by unfold S15; positivity
    rw [div_pow, div_le_div_iff₀ hS (pow_pos hS 2)]
    nlinarith only [h1, hS]
  have hstep : ∀ (x : Nat) (y : ℝ), (x : ℝ) / (S15 : ℝ) ≤ y →
      ((x * x / S15 : Nat) : ℝ) / (S15 : ℝ) ≤ y ^ 2 := fun x y hxy =>
    (hsq x).trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by unfold S15; positivity)) hxy 2)
  have h0 : ((a1e6 * 10 ^ 9 : Nat) : ℝ) / (S15 : ℝ) ≤ (a1e6 : ℝ) / 10 ^ 6 := by
    unfold S15; push_cast; ring_nf; exact le_rfl
  have h1 := hstep _ _ h0
  have h2 := hstep _ _ h1
  have h3 := hstep _ _ h2
  have h4 := hstep _ _ h3
  have h5 := hstep _ _ h4
  have h6 := hstep _ _ h5
  have h7 := hstep _ _ h6
  simpa only [pow2Dn7, ← pow_mul] using h7

/-- Ceiling `10^9`-scaled power `(x100k / 10^5)^m`. -/
def powUp100k (x100k : Nat) : Nat → Nat
  | 0 => FP_SCALE
  | n + 1 => (powUp100k x100k n * x100k + 99999) / 100000

theorem powUp100k_sound (x100k : Nat) :
    ∀ n : Nat, ((x100k : ℝ) / 100000) ^ n ≤ (powUp100k x100k n : ℝ) / (FP_SCALE : ℝ)
  | 0 => by simp only [pow_zero, powUp100k]; rw [div_self (by unfold FP_SCALE; positivity)]
  | n + 1 => by
    rw [pow_succ]
    have ih := powUp100k_sound x100k n
    have hmul := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (x100k : ℝ) / 100000)
    refine hmul.trans ?_
    change (powUp100k x100k n : ℝ) / (FP_SCALE : ℝ) * ((x100k : ℝ) / 100000) ≤
      (((powUp100k x100k n * x100k + 99999) / 100000 : Nat) : ℝ) / (FP_SCALE : ℝ)
    have hceil : powUp100k x100k n * x100k ≤ 100000 * ((powUp100k x100k n * x100k + 99999) / 100000) := by omega
    have hR : ((powUp100k x100k n : ℝ) * (x100k : ℝ)) ≤
        100000 * (((powUp100k x100k n * x100k + 99999) / 100000 : Nat) : ℝ) := by exact_mod_cast hceil
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hFP]
    nlinarith only [hR, hFP]

/-- Floor `10^9`-scaled power `(x100k / 10^5)^m`. -/
def powDn100k (x100k : Nat) : Nat → Nat
  | 0 => FP_SCALE
  | n + 1 => (powDn100k x100k n * x100k) / 100000

theorem powDn100k_sound (x100k : Nat) :
    ∀ n : Nat, (powDn100k x100k n : ℝ) / (FP_SCALE : ℝ) ≤ ((x100k : ℝ) / 100000) ^ n
  | 0 => by simp only [pow_zero, powDn100k]; rw [div_self (by unfold FP_SCALE; positivity)]
  | n + 1 => by
    rw [pow_succ]
    have ih := powDn100k_sound x100k n
    have hmul := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (x100k : ℝ) / 100000)
    refine le_trans ?_ hmul
    change (((powDn100k x100k n * x100k) / 100000 : Nat) : ℝ) / (FP_SCALE : ℝ) ≤
      (powDn100k x100k n : ℝ) / (FP_SCALE : ℝ) * ((x100k : ℝ) / 100000)
    have hfl : 100000 * ((powDn100k x100k n * x100k) / 100000) ≤ powDn100k x100k n * x100k := by omega
    have hR : 100000 * (((powDn100k x100k n * x100k) / 100000 : Nat) : ℝ) ≤
        (powDn100k x100k n : ℝ) * (x100k : ℝ) := by exact_mod_cast hfl
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    rw [div_mul_div_comm, div_le_div_iff₀ hFP (by positivity)]
    nlinarith only [hR, hFP]

/-- Upper bound `∏_{j=0}^{m-1} (1 + (suffixBound10000(m-j)/10^4) * (10065/10^4) / (tRef/10^5))` in `10^9`-scale. -/
private def suffixDualProdUp (m tRef100k : Nat) : Nat :=
  (List.range m).foldl (fun acc j =>
    let r := m - j
    let b := suffixBound10000Table.getD (r - 1) 60088
    -- factor = 1 + (b * 10065 * 10) / (tRef100k * 10^4) = (tRef100k * 10^4 + b * 100650) / (tRef100k * 10^4)
    let num := tRef100k * 10000 + b * 100650
    let den := tRef100k * 10000
    (acc * num + den - 1) / den) FP_SCALE

private theorem suffixDualProdUp_sound (m tRef100k : Nat) (ht : 0 < tRef100k) :
    (∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))) ≤
      (suffixDualProdUp m tRef100k : ℝ) / (FP_SCALE : ℝ) := by
  have hfold : ∀ (l : List Nat) (acc : Nat),
      let step := fun a j =>
        let b := suffixBound10000Table.getD (m - j - 1) 60088
        let num := tRef100k * 10000 + b * 100650
        let den := tRef100k * 10000
        (a * num + den - 1) / den
      ((acc : ℝ) / (FP_SCALE : ℝ)) *
        (l.map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod ≤
      ((l.foldl step acc : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    intro l; induction l with
    | nil => intro acc; simp only [List.map_nil, List.prod_nil, mul_one, List.foldl_nil, le_refl]
    | cons j rest ih =>
      intro acc
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
      have htR : (0 : ℝ) < (tRef100k : ℝ) := by exact_mod_cast ht
      set b := suffixBound10000Table.getD (m - j - 1) 60088
      set num := tRef100k * 10000 + b * 100650
      set den := tRef100k * 10000
      have hden_pos : 0 < den := Nat.mul_pos ht (by decide)
      have hfac_eq : 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000) =
          (num : ℝ) / (den : ℝ) := by
        unfold step0SuffixR; dsimp only [b, num, den]; push_cast; field_simp [htR.ne']; ring
      have h1 : ((acc : ℝ) / (FP_SCALE : ℝ)) * ((num : ℝ) / (den : ℝ)) ≤
          (((acc * num + den - 1) / den : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        have hceil : acc * num ≤ den * ((acc * num + den - 1) / den) := by
          have := Nat.div_add_mod (acc * num + den - 1) den
          have := Nat.mod_lt (acc * num + den - 1) hden_pos
          omega
        have hR : (acc : ℝ) * (num : ℝ) ≤ (den : ℝ) * (((acc * num + den - 1) / den : Nat) : ℝ) := by
          exact_mod_cast hceil
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hFP (by exact_mod_cast hden_pos)) hFP]
        nlinarith only [hR, hFP]
      have hprod_nn : 0 ≤ (rest.map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod := by
        refine List.prod_nonneg ?_
        intro x hx; rcases List.mem_map.mp hx with ⟨j', _, rfl⟩
        unfold step0SuffixR; positivity
      calc ((acc : ℝ) / (FP_SCALE : ℝ)) * ((1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000)) *
              (rest.map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod)
          = (((acc : ℝ) / (FP_SCALE : ℝ)) * ((num : ℝ) / (den : ℝ))) *
              (rest.map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod := by
            rw [hfac_eq, mul_assoc]
        _ ≤ ((((acc * num + den - 1) / den : Nat) : ℝ) / (FP_SCALE : ℝ)) *
              (rest.map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod :=
            mul_le_mul_of_nonneg_right h1 hprod_nn
        _ ≤ _ := ih ((acc * num + den - 1) / den)
  have h := hfold (List.range m) FP_SCALE
  rw [div_self (by unfold FP_SCALE; positivity), one_mul] at h
  have hprod_eq : (∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))) =
      ((List.range m).map (fun j => 1 + (step0SuffixR (m - j) * (10065 / 10000 : ℝ)) / ((tRef100k : ℝ) / 100000))).prod := by
    rw [← Fin.prod_ofFn]; congr 1
    exact List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
      (fun i h1 h2 => by simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range])
  rw [hprod_eq]; exact h

/-- Master kernel-checked consecutive Proth prime ratio: `p[j] * 100000 ≤ p[j-1] * 201627`. -/
theorem prothPrime_ratio_le :
    ∀ j : Fin 143,
      (prothPrimeTable.getD (j.val + 1) ⟨1, 6, 3⟩).val * 100000 ≤
        (prothPrimeTable.getD j.val ⟨1, 6, 3⟩).val * 201627 := by
  decide

/-- Master kernel-checked 26-dim suffix dual bound: `suffixDualProdUp m (tRef100k) ≤ (228 / 10^4) * p[jMax - 1]`. -/
private theorem checkSuffixDualAll :
    ∀ mIdx : Fin 26,
      let m := 40 + mIdx.val
      let tRef := tRef100kTable.getD mIdx.val 0
      let pMax := (prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val
      0 < tRef ∧ 10000 * suffixDualProdUp m tRef ≤ 228 * FP_SCALE * pMax := by
  decide

/-- Uniform `(10001 / 10000)^64 ≤ 10065 / 10000` slack bound. -/
theorem pow64_10001_le_10065 : ((10001 : ℝ) / 10000) ^ 64 ≤ 10065 / 10000 := by
  have h : (10001 : Nat) ^ 64 * 10000 ≤ 10065 * 10000 ^ 64 := by decide
  have hR : ((10001 : ℝ) ^ 64) * 10000 ≤ 10065 * ((10000 : ℝ) ^ 64) := by exact_mod_cast h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact hR

/-- **Product-Form Suffix Dual Bound (`suffix_dualMass_le_pMax_of_prod`):**
If `B_norm` has upper-triangular Gram-Schmidt factor `R` satisfying the Step-0 product bound
`∏ j, (1 + R j j / tRefOpt5C m) ≤ ∏ j, (1 + (step0SuffixR (m - j) * 10065 / 10000) / tRefOpt5C m)`
(invariant across `j_postLLL` Lovász swaps!), then
`dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤ (228 / 10000) * p[jMax - 1]`! -/
theorem suffix_dualMass_le_pMax_of_prod {m : ℕ} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (B_norm R : Matrix (Fin m) (Fin m) ℝ) (hdet : B_norm.det ≠ 0)
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hgram : Rᵀ * R = B_normᵀ * B_norm)
    (hprod_suf : (∏ j : Fin m, (1 + R j j / tRefOpt5C m)) ≤
      ∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / tRefOpt5C m)) :
    dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
  have hchk := checkSuffixDualAll ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hchk
  set tRef := tRef100kTable.getD (m - 40) 0
  have ht_eq : tRefOpt5C m = (tRef : ℝ) / 100000 := by
    unfold tRefOpt5C; dsimp only [tRef]
    have h26 : tRef100kTable.length = 26 := by decide
    have hlen : m - 40 < tRef100kTable.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have ht_pos : (0 : ℝ) < tRefOpt5C m := by
    rw [ht_eq]; exact div_pos (by exact_mod_cast hchk.1) (by norm_num)
  have h1 := one_add_dualMass_le_prod B_norm R hdet hR hpos hgram ht_pos
  have hprod_le : (∏ j : Fin m, (1 + R j j / tRefOpt5C m)) ≤
      (suffixDualProdUp m tRef : ℝ) / (FP_SCALE : ℝ) :=
    hprod_suf.trans (by rw [ht_eq]; exact suffixDualProdUp_sound m tRef hchk.1)
  have h2R : 10000 * (suffixDualProdUp m tRef : ℝ) ≤
      228 * (FP_SCALE : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
    exact_mod_cast hchk.2
  have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  have hdiv : (suffixDualProdUp m tRef : ℝ) / (FP_SCALE : ℝ) ≤
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
    rw [div_le_iff₀ hFP]; linarith only [h2R]
  linarith only [h1, hprod_le, hdiv]

/-- **Master Suffix Dual Bound (`suffix_dualMass_le_pMax`):**
If `B_norm` has upper-triangular Gram-Schmidt factor `R` satisfying the Step-0 per-suffix bound
`R j j ≤ step0SuffixR (m - j) * (10001 / 10000)^(j / (m - j))`, then
`dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤ (228 / 10000) * p[jMax - 1]`! -/
theorem suffix_dualMass_le_pMax {m : ℕ} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (B_norm R : Matrix (Fin m) (Fin m) ℝ) (hdet : B_norm.det ≠ 0)
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hgram : Rᵀ * R = B_normᵀ * B_norm)
    (hsuf : ∀ j : Fin m, R j j ≤ step0SuffixR (m - j.val) *
      ((10001 : ℝ) / 10000) ^ ((j.val : ℝ) / ((m - j.val : Nat) : ℝ))) :
    dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
  have hchk := checkSuffixDualAll ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hchk
  set tRef := tRef100kTable.getD (m - 40) 0
  have ht_eq : tRefOpt5C m = (tRef : ℝ) / 100000 := by
    unfold tRefOpt5C; dsimp only [tRef]
    have h26 : tRef100kTable.length = 26 := by decide
    have hlen : m - 40 < tRef100kTable.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have ht_pos : (0 : ℝ) < tRefOpt5C m := by
    rw [ht_eq]; exact div_pos (by exact_mod_cast hchk.1) (by norm_num)
  have h1 := one_add_dualMass_le_prod B_norm R hdet hR hpos hgram ht_pos
  have hfac_le : ∀ j : Fin m,
      1 + R j j / tRefOpt5C m ≤ 1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / tRefOpt5C m := fun j => by
    have hexp_le : (j.val : ℝ) / ((m - j.val : Nat) : ℝ) ≤ 64 := by
      have hden : (1 : ℝ) ≤ ((m - j.val : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ m - j.val by omega)
      have hj64 : (j.val : ℝ) ≤ 64 := by exact_mod_cast (show j.val ≤ 64 by omega)
      rw [div_le_iff₀ (by linarith only [hden])]; nlinarith only [hden, hj64]
    have hpow : ((10001 : ℝ) / 10000) ^ ((j.val : ℝ) / ((m - j.val : Nat) : ℝ)) ≤ 10065 / 10000 := by
      calc ((10001 : ℝ) / 10000) ^ ((j.val : ℝ) / ((m - j.val : Nat) : ℝ))
          ≤ ((10001 : ℝ) / 10000) ^ (64 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((10001 : ℝ) / 10000) ^ (64 : ℕ) := Real.rpow_natCast _ 64
        _ ≤ 10065 / 10000 := pow64_10001_le_10065
    have hRj : R j j ≤ step0SuffixR (m - j.val) * (10065 / 10000 : ℝ) :=
      (hsuf j).trans (mul_le_mul_of_nonneg_left hpow (by unfold step0SuffixR; positivity))
    exact add_le_add_right (div_le_div_of_nonneg_right hRj ht_pos.le) 1
  have hprod_le : (∏ j : Fin m, (1 + R j j / tRefOpt5C m)) ≤
      (suffixDualProdUp m tRef : ℝ) / (FP_SCALE : ℝ) := by
    rw [ht_eq]
    have hfin : (∏ j : Fin m, (1 + R j j / ((tRef : ℝ) / 100000))) ≤
        ∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / ((tRef : ℝ) / 100000)) :=
      Finset.prod_le_prod₀ (fun j _ => by have := hpos j; positivity)
        (fun j _ => by rw [← ht_eq]; exact hfac_le j)
    exact hfin.trans (suffixDualProdUp_sound m tRef hchk.1)
  have h2R : 10000 * (suffixDualProdUp m tRef : ℝ) ≤
      228 * (FP_SCALE : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
    exact_mod_cast hchk.2
  have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  have hdiv : (suffixDualProdUp m tRef : ℝ) / (FP_SCALE : ℝ) ≤
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ) := by
    rw [div_le_iff₀ hFP]; linarith only [h2R]
  linarith only [h1, hprod_le, hdiv]

-- =====================================================================
-- Section 4: Master 26-Dim Good-Prime Selection (`exists_good_prime_opt5c`)
-- =====================================================================

/-- Exact integer check verifying all rational table bounds and `expo ≥ 62/100` for one dim `m = 40 + idx`. -/
private def checkOpt5CDim (mIdx : Fin 26) : Bool :=
  let m := 40 + mIdx.val
  let dp := dimParams m
  let chiL := chiLight1Fifo m
  let chiH := chiHeavy1Fifo m
  let tRef := tRef100kTable.getD mIdx.val 0
  let tail := tail100kTable.getD mIdx.val 100000
  let s0LLo := s0LLo100kTable.getD mIdx.val 0
  let s0LHi := s0LHi100kTable.getD mIdx.val 0
  let s0HHi := s0HHi100kTable.getD mIdx.val 0
  let yL := yNumLTable.getD mIdx.val 0
  let pL := pNumLTable.getD mIdx.val 0
  let cH := evalTower1FifoNat m [4, 4, 5] [3, 1, 1] (aHeavy1Fifo m) chiH
  let a1L := (towerLevelDesc m false 1).a
  let a1H := (towerLevelDesc m true 1).a
  -- 1) Scale consistency: tRef <= sqrt(999/1000) * s0 / chi, s0Lo <= sqrt(999/1000)*s0, sqrt(1001/1000)*s0 <= s0Hi
  let okT :=
    decide (0 < tRef) && decide (tail < 100000) &&
    (if 64 ≤ m then decide (1000 * (tRef * chiL * 2 ^ 32) ^ 2 ≤ 999 * (dp.s0LightFp32 * 100000 * 1000) ^ 2) else true) &&
    decide (1000 * (tRef * chiH * 2 ^ 32) ^ 2 ≤ 999 * (dp.s0HeavyFp32 * 100000 * 1000) ^ 2) &&
    decide (1000 * (s0LLo * 2 ^ 32) ^ 2 ≤ 999 * (dp.s0LightFp32 * 100000) ^ 2) &&
    decide (1001 * (dp.s0LightFp32 * 100000) ^ 2 ≤ 1000 * (s0LHi * 2 ^ 32) ^ 2) &&
    decide (1001 * (dp.s0HeavyFp32 * 100000) ^ 2 ≤ 1000 * (s0HHi * 2 ^ 32) ^ 2)
  -- 2) Tail bound check: u_lo = 2 * 31415926/10^7 * (9999999/10^7) * (2951135/10^6)^2 / (m * (tRef/10^5)^2) > 1
  --    and either 1/u_lo <= tail/10^5 OR (u_lo / taylor6(u_lo - 1))^m <= (tail/10^5)^2
  let uNum := 2 * 31415926 * 9999999 * (2951135 ^ 2)
  let uDen := m * (tRef ^ 2) * (10 ^ 16)
  let okU := decide (uDen < uNum)
  let okTailMarkov := decide (uDen * 100000 ≤ tail * uNum)
  -- 6-term Taylor lower bound for exp(x) at x = (uNum - uDen) / uDen:
  -- e6_num / (120 * uDen^5) = sum_{i=0}^5 (120 / i!) * (uNum - uDen)^i * uDen^(5 - i)
  let xN := uNum - uDen
  let e6Num := 120 * uDen ^ 5 + 120 * xN * uDen ^ 4 + 60 * xN ^ 2 * uDen ^ 3 +
    20 * xN ^ 3 * uDen ^ 2 + 5 * xN ^ 4 * uDen + xN ^ 5
  -- base_ub = u / e6 = (120 * uNum * uDen^4) / e6Num
  -- Check (base_ub)^m <= (tail/10^5)^2 using 10^9-scaled powUp!
  let baseNum := 120 * uNum * uDen ^ 4
  let base9 := (baseNum * FP_SCALE + e6Num - 1) / e6Num
  let basePow9 := powUp base9 m
  let okTailBan := decide (basePow9 * (10 ^ 10) ≤ tail * tail * FP_SCALE)
  let okTail := okU && (okTailMarkov || okTailBan)
  -- 3) Single-vector cubic-pow128 check:
  --    yL / 10^6 >= (31415927/10^7) * R_sv^2 / (128 * (s0LLo/10^5)^2) and pL/10^6 <= 1 - y + y^2/2 - y^3/6
  let rSvNum : Nat := if m ≤ 63 then 2951135 else if m == 64 then 2745271 else 274455555
  let rSvDen : Nat := if m ≤ 63 then 1000000 else if m == 64 then 1000000 else 100000000
  let okSV :=
    decide (yL ≤ 1000000) &&
    decide (31415927 * (rSvNum ^ 2) * (10 ^ 9) ≤ yL * 128 * (s0LLo ^ 2) * (rSvDen ^ 2)) &&
    decide (6 * pL * (10 ^ 12) + 6 * yL * (10 ^ 12) + yL ^ 3 ≤ 6 * (10 ^ 18) + 3 * (yL ^ 2) * (10 ^ 6))
  -- 4) Level-1 exponent >= 62/100 helper
  let checkExpo (cert : Tower1FifoCert) (a1 N rho15 s0mUp pv : Nat) : Bool :=
    let cNUp := divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9
    let cAUp := mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
      (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9))
    decide (0 < cert.K1_e9) && decide (0 < cert.alpha_e9) && decide (cert.eden1_e9 < FP_SCALE) && decide (1 ≤ N) &&
    decide (62 * S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) ≤
      100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1))
  let s0Lm := powUp100k s0LHi m
  let s0Hm := powUp100k s0HHi m
  let tm := powDn100k tRef m
  let omT := 100000 - tail
  let rhoSv15 := 2 * pow2Dn7 pL
  -- 5) Light j = 0..17 for m ∈ {64, 65} (40..63 Light is certified by `FullProgramProbSelectGrid`)
  let okL0 := if 64 ≤ m then
      let cL := evalTower1FifoNat m [5, 6] [4, 1] (aLight1Fifo m) chiL
      checkExpo cL a1L (1024 * lightN1Div1024 m 0) rhoSv15 s0Lm (prothPrimeTable.getD 0 ⟨1, 6, 3⟩).val
    else true
  let okLRest := if 64 ≤ m then
      let cL := evalTower1FifoNat m [5, 6] [4, 1] (aLight1Fifo m) chiL
      (List.range 17).all fun idx =>
        let j := idx + 1
        let pPrev := (prothPrimeTable.getD idx ⟨1, 6, 3⟩).val
        let pCur := (prothPrimeTable.getD j ⟨1, 6, 3⟩).val
        let pbPos := (omT * tm * (10000 + 228 * pPrev)) / 1000
        let rhoPb15 := if S15 < pbPos then pbPos - S15 else 0
        checkExpo cL a1L (1024 * lightN1Div1024 m j) (max rhoSv15 rhoPb15) s0Lm pCur
    else true
  -- 7) Heavy uniform (all 18 <= j < jMax)
  let S24 : Nat := 10 ^ 24
  let p18 := (prothPrimeTable.getD 18 ⟨1, 6, 3⟩).val
  let t1_24 := (omT * tm * 228 * 100000 * 10 ^ 6) / 201627
  let t2_24 := (S24 + p18 - 1) / p18
  let rhoHP24 := if t2_24 < t1_24 then t1_24 - t2_24 else 0
  let cNHUp := divUp (mulUp (FP_SCALE + cH.K1_e9) cH.alpha_e9) cH.K1_e9
  let cAHUp := mulUp (4 * divUp (mulUp cH.alpha_e9 cH.alpha_e9) cH.K1_e9)
    (divUp (FP_SCALE + cH.em1s1_e9) (FP_SCALE - cH.eden1_e9))
  let NH := dp.n1Heavy
  let okH :=
    decide (t2_24 < t1_24) && decide (0 < cH.K1_e9) && decide (0 < cH.alpha_e9) &&
    decide (cH.eden1_e9 < FP_SCALE) && decide (1 ≤ NH) &&
    decide (62 * S24 * s0Hm * (cNHUp * (NH - 1) + cAHUp * (2 ^ a1H)) ≤
      100 * cH.L0Eff_e9 * FP_SCALE * rhoHP24 * (NH - 1) * (NH - 1))
  -- 8) Scale A (m = 64, 65 at pIdx = 7)
  let okA :=
    if m == 64 || m == 65 then
      let loA := if m == 64 then 137046 else 135741
      let hiA := if m == 64 then 137184 else 135878
      let yA := if m == 64 then 113812 else 116011
      let pA := if m == 64 then 892418 else 890458
      let tALo100k := if m == 64 then 96105 else 95190
      let epsA10 := if m == 64 then 172 else 170
      let p7 := (prothPrimeTable.getD 7 ⟨1, 6, 3⟩).val
      let s0Am := powUp100k hiA m
      let tAmDn := powDn100k tALo100k m
      decide (dp.isTwoScale == true) && decide (7 < dp.nScaleAPrimes) &&
      decide (1000 * (loA * 2 ^ 32) ^ 2 ≤ 999 * (dp.s0ScaleAFp32 * 100000) ^ 2) &&
      decide (1001 * (dp.s0ScaleAFp32 * 100000) ^ 2 ≤ 1000 * (hiA * 2 ^ 32) ^ 2) &&
      decide (tALo100k * 1426 ≤ loA * 1000) &&
      -- D(t_real) <= t_real^(-m) * (epsA10 / 10) - 1 <= (228/10000) * p7
      -- i.e. 10000 * (epsA10 * FP_SCALE) <= 10 * (228 * p7 + 10000) * tAmDn
      decide (10000 * epsA10 * FP_SCALE ≤ 10 * (228 * p7 + 10000) * tAmDn) &&
      decide (yA ≤ 1000000) &&
      decide (31415927 * (2951135 ^ 2) * (10 ^ 9) ≤ yA * 128 * (loA ^ 2) * (1000000 ^ 2)) &&
      decide (6 * pA * (10 ^ 12) + 6 * yA * (10 ^ 12) + yA ^ 3 ≤ 6 * (10 ^ 18) + 3 * (yA ^ 2) * (10 ^ 6)) &&
      checkExpo (evalTower1FifoNat m [5, 6] [4, 1] (aLight1Fifo m) chiL) a1L (1024 * scaleAN1Div1024 m 7) (2 * pow2Dn7 pA) s0Am p7
    else true
  okT && okTail && okSV && okL0 && okLRest && okH && okA

set_option maxHeartbeats 4000000 in
private theorem checkOpt5C_all : ∀ mIdx : Fin 26, checkOpt5CDim mIdx = true := by
  intro mIdx; fin_cases mIdx <;> decide

/-- Parameterized soundness of the integer `checkExpo` arithmetic for ANY target `E100 / 100`
with `(100001 / 100000)` denominator margin (absorbs `1 + 10^{-9}` `K2`/`K1` rounding slack). -/
theorem checkExpo_real_sound_param {cert : Tower1FifoCert} {E100 a1 N rho15 s0mUp pv : Nat}
    {rhoG s0m : ℝ}
    (hK1 : 0 < cert.K1_e9) (halpha : 0 < cert.alpha_e9) (hed : cert.eden1_e9 < FP_SCALE)
    (hpv : 0 < pv) (hs0m_pos : 0 < s0m)
    (hs0m_le : s0m ≤ (s0mUp : ℝ) / (FP_SCALE : ℝ))
    (hrho_ge : (rho15 : ℝ) / (S15 : ℝ) ≤ rhoG)
    (hnat : E100 * S15 * s0mUp * pv *
        (divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9 * (N - 1) +
         mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
           (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9)) * (2 ^ a1)) * 100001 ≤
      100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000) :
    let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
    let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
    let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
    let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
    ((E100 : ℝ) / 100) * (100001 / 100000 : ℝ) ≤
      (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0) := by
  intro K1 alpha L0 A0
  have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  have hS15 : (0 : ℝ) < (S15 : ℝ) := by unfold S15; positivity
  have hK1_pos : 0 < K1 := div_pos (by exact_mod_cast hK1) hFP
  have halpha_pos : 0 < alpha := div_pos (by exact_mod_cast halpha) hFP
  have hed_lt : (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) < 1 := (div_lt_one hFP).mpr (by exact_mod_cast hed)
  have h1m_pos : 0 < 1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) := by linarith only [hed_lt]
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  set cNUp := divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9
  set cAUp := mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
    (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9))
  have hcN_le : (1 + K1) * alpha / K1 ≤ (cNUp : ℝ) / (FP_SCALE : ℝ) := by
    have h1 : (1 + K1) * alpha ≤ (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
      have heq : 1 + K1 = ((FP_SCALE + cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        dsimp only [K1]; push_cast; field_simp [hFP.ne']
      rw [heq]; exact mulUp_sound _ _
    calc (1 + K1) * alpha / K1
        ≤ ((mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
          div_le_div_of_nonneg_right h1 hK1_pos.le
      _ = (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
          dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
      _ ≤ (cNUp : ℝ) / (FP_SCALE : ℝ) := divUp_sound hK1
  have hcA_le : 4 * (alpha ^ 2 / K1) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ))) ≤ (cAUp : ℝ) / (FP_SCALE : ℝ) := by
    have h1 : alpha ^ 2 ≤ (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
      rw [sq]; exact mulUp_sound _ _
    have h2 : 4 * (alpha ^ 2 / K1) ≤
        ((4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
      have hd : alpha ^ 2 / K1 ≤ (divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) := by
        calc alpha ^ 2 / K1
            ≤ ((mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
              div_le_div_of_nonneg_right h1 hK1_pos.le
          _ = (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
              dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
          _ ≤ _ := divUp_sound hK1
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [hd]
    have h3 : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) ≤
        (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9) : ℝ) / (FP_SCALE : ℝ) := by
      have hrew : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) =
          ((FP_SCALE + cert.em1s1_e9 : Nat) : ℝ) / ((FP_SCALE - cert.eden1_e9 : Nat) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hed.le]
        have hne : (FP_SCALE : ℝ) - (cert.eden1_e9 : ℝ) ≠ 0 := by
          have : (cert.eden1_e9 : ℝ) < (FP_SCALE : ℝ) := by exact_mod_cast hed
          linarith only [this]
        field_simp [hFP.ne', hne]
      rw [hrew]; exact divUp_sound (by omega : 0 < FP_SCALE - cert.eden1_e9)
    exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans (mulUp_sound _ _)
  have hden_le : ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 ≤
      ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcN_le (Nat.cast_nonneg (N - 1))
    have h2 : 4 * (alpha ^ 2 / K1) * A0 ≤ ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
      dsimp only [A0]; have h := mul_le_mul_of_nonneg_left hcA_le (Nat.cast_nonneg (2 ^ a1)); linarith only [h]
    have heq : ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) =
        ((cNUp : ℝ) / (FP_SCALE : ℝ)) * ((N - 1 : Nat) : ℝ) + ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
      push_cast; ring
    rw [heq]; linarith only [h1, h2]
  have hden_pos : 0 < ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 := by positivity
  have hs0mUp_pos : (0 : ℝ) < (s0mUp : ℝ) / (FP_SCALE : ℝ) := lt_of_lt_of_le hs0m_pos hs0m_le
  have hpv_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hrho_nn : 0 ≤ (rho15 : ℝ) / (S15 : ℝ) := by positivity
  have hrat_ge : ((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)) ≤
      rhoG / (s0m * (pv : ℝ)) :=
    div_le_div₀ (hrho_nn.trans hrho_ge) hrho_ge (mul_pos hs0m_pos hpv_pos)
      (mul_le_mul_of_nonneg_right hs0m_le hpv_pos.le)
  have hnatR : (E100 : ℝ) * (S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) *
      ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) * 100001 ≤
      100 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2 * 100000 := by
    have h : ((E100 * S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) * 100001 : Nat) : ℝ) ≤
        ((100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000 : Nat) : ℝ) := by exact_mod_cast hnat
    have hL : ((E100 * S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) * 100001 : Nat) : ℝ) =
        (E100 : ℝ) * (S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) * 100001 := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hR : ((100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) * 100000 : Nat) : ℝ) =
        100 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2 * 100000 := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith only [h, hL, hR]
  have hstep1 : (((E100 : ℝ) / 100) * (100001 / 100000 : ℝ)) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) ≤
      (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := by
    have hs0U_ne : (s0mUp : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_div] at hs0mUp_pos; exact lt_irrefl 0 hs0mUp_pos
    dsimp only [L0]
    rw [show (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) * ((rho15 : ℝ) / (S15 : ℝ) / ((s0mUp : ℝ) / (FP_SCALE : ℝ) * (pv : ℝ))) *
          ((N - 1 : Nat) : ℝ) ^ 2 =
        ((cert.L0Eff_e9 : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2) / ((S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ)) by
      field_simp [hFP.ne', hS15.ne', hs0U_ne, hpv_pos.ne']]
    rw [show ((E100 : ℝ) / 100) * (100001 / 100000 : ℝ) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) =
        ((E100 : ℝ) * 100001 * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ)) / (100 * 100000 * (FP_SCALE : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hnatR]
  rw [le_div_iff₀ hden_pos]
  calc (((E100 : ℝ) / 100) * (100001 / 100000 : ℝ)) * (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0)
      ≤ (((E100 : ℝ) / 100) * (100001 / 100000 : ℝ)) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ ≤ (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := hstep1
    _ ≤ (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_ge (by dsimp only [L0]; positivity)) (sq_nonneg _)

/-- Soundness of the integer `checkExpo` arithmetic against the real Level-1 exponent. -/
private theorem checkExpo_real_sound {cert : Tower1FifoCert} {a1 N rho15 s0mUp pv : Nat}
    {rhoG s0m : ℝ}
    (hK1 : 0 < cert.K1_e9) (halpha : 0 < cert.alpha_e9) (hed : cert.eden1_e9 < FP_SCALE)
    (hpv : 0 < pv) (hs0m_pos : 0 < s0m)
    (hs0m_le : s0m ≤ (s0mUp : ℝ) / (FP_SCALE : ℝ))
    (hrho_ge : (rho15 : ℝ) / (S15 : ℝ) ≤ rhoG)
    (hnat : 62 * S15 * s0mUp * pv *
        (divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9 * (N - 1) +
         mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
           (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9)) * (2 ^ a1)) ≤
      100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1)) :
    let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
    let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
    let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
    let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
    (62 / 100 : ℝ) ≤
      (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0) := by
  intro K1 alpha L0 A0
  have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  have hS15 : (0 : ℝ) < (S15 : ℝ) := by unfold S15; positivity
  have hK1_pos : 0 < K1 := div_pos (by exact_mod_cast hK1) hFP
  have halpha_pos : 0 < alpha := div_pos (by exact_mod_cast halpha) hFP
  have hed_lt : (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) < 1 := (div_lt_one hFP).mpr (by exact_mod_cast hed)
  have h1m_pos : 0 < 1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ) := by linarith only [hed_lt]
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  set cNUp := divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9
  set cAUp := mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
    (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9))
  have hcN_le : (1 + K1) * alpha / K1 ≤ (cNUp : ℝ) / (FP_SCALE : ℝ) := by
    have h1 : (1 + K1) * alpha ≤ (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
      have heq : 1 + K1 = ((FP_SCALE + cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
        dsimp only [K1]; push_cast; field_simp [hFP.ne']
      rw [heq]; exact mulUp_sound _ _
    calc (1 + K1) * alpha / K1
        ≤ ((mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
          div_le_div_of_nonneg_right h1 hK1_pos.le
      _ = (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
          dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
      _ ≤ (cNUp : ℝ) / (FP_SCALE : ℝ) := divUp_sound hK1
  have hcA_le : 4 * (alpha ^ 2 / K1) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ))) ≤ (cAUp : ℝ) / (FP_SCALE : ℝ) := by
    have h1 : alpha ^ 2 ≤ (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) := by
      rw [sq]; exact mulUp_sound _ _
    have h2 : 4 * (alpha ^ 2 / K1) ≤
        ((4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) := by
      have hd : alpha ^ 2 / K1 ≤ (divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) := by
        calc alpha ^ 2 / K1
            ≤ ((mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) / K1 :=
              div_le_div_of_nonneg_right h1 hK1_pos.le
          _ = (mulUp cert.alpha_e9 cert.alpha_e9 : ℝ) / (cert.K1_e9 : ℝ) := by
              dsimp only [K1]; field_simp [hFP.ne', (by exact_mod_cast hK1.ne' : (cert.K1_e9 : ℝ) ≠ 0)]
          _ ≤ _ := divUp_sound hK1
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [hd]
    have h3 : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) ≤
        (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9) : ℝ) / (FP_SCALE : ℝ) := by
      have hrew : (1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) / (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)) =
          ((FP_SCALE + cert.em1s1_e9 : Nat) : ℝ) / ((FP_SCALE - cert.eden1_e9 : Nat) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hed.le]
        have hne : (FP_SCALE : ℝ) - (cert.eden1_e9 : ℝ) ≠ 0 := by
          have : (cert.eden1_e9 : ℝ) < (FP_SCALE : ℝ) := by exact_mod_cast hed
          linarith only [this]
        field_simp [hFP.ne', hne]
      rw [hrew]; exact divUp_sound (by omega : 0 < FP_SCALE - cert.eden1_e9)
    exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans (mulUp_sound _ _)
  have hden_le : ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 ≤
      ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcN_le (Nat.cast_nonneg (N - 1))
    have h2 : 4 * (alpha ^ 2 / K1) * A0 ≤ ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
      dsimp only [A0]; have h := mul_le_mul_of_nonneg_left hcA_le (Nat.cast_nonneg (2 ^ a1)); linarith only [h]
    have heq : ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ) =
        ((cNUp : ℝ) / (FP_SCALE : ℝ)) * ((N - 1 : Nat) : ℝ) + ((cAUp : ℝ) / (FP_SCALE : ℝ)) * ((2 ^ a1 : Nat) : ℝ) := by
      push_cast; ring
    rw [heq]; linarith only [h1, h2]
  have hden_pos : 0 < ((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0 := by positivity
  have hs0mUp_pos : (0 : ℝ) < (s0mUp : ℝ) / (FP_SCALE : ℝ) := lt_of_lt_of_le hs0m_pos hs0m_le
  have hpv_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hrho_nn : 0 ≤ (rho15 : ℝ) / (S15 : ℝ) := by positivity
  have hrat_ge : ((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)) ≤
      rhoG / (s0m * (pv : ℝ)) :=
    div_le_div₀ (hrho_nn.trans hrho_ge) hrho_ge (mul_pos hs0m_pos hpv_pos)
      (mul_le_mul_of_nonneg_right hs0m_le hpv_pos.le)
  have hnatR : (62 : ℝ) * (S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ) *
      ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) ≤
      100 * (cert.L0Eff_e9 : ℝ) * (FP_SCALE : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2 := by
    have h : ((62 * S15 * s0mUp * pv * (cNUp * (N - 1) + cAUp * (2 ^ a1)) : Nat) : ℝ) ≤
        ((100 * cert.L0Eff_e9 * FP_SCALE * rho15 * (N - 1) * (N - 1) : Nat) : ℝ) := by exact_mod_cast hnat
    have hsqN : ((N - 1 : Nat) : ℝ) ^ 2 = ((N - 1 : Nat) : ℝ) * ((N - 1 : Nat) : ℝ) := sq _
    rw [hsqN, ← mul_assoc]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hstep1 : (62 / 100 : ℝ) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) ≤
      (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := by
    have hs0U_ne : (s0mUp : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_div] at hs0mUp_pos; exact lt_irrefl 0 hs0mUp_pos
    dsimp only [L0]
    rw [show (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) * ((rho15 : ℝ) / (S15 : ℝ) / ((s0mUp : ℝ) / (FP_SCALE : ℝ) * (pv : ℝ))) *
          ((N - 1 : Nat) : ℝ) ^ 2 =
        ((cert.L0Eff_e9 : ℝ) * (rho15 : ℝ) * ((N - 1 : Nat) : ℝ) ^ 2) / ((S15 : ℝ) * (s0mUp : ℝ) * (pv : ℝ)) by
      field_simp [hFP.ne', hS15.ne', hs0U_ne, hpv_pos.ne']]
    rw [show (62 / 100 : ℝ) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) =
        (62 * ((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ)) / (100 * (FP_SCALE : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hnatR]
  rw [le_div_iff₀ hden_pos]
  calc (62 / 100 : ℝ) * (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0)
      ≤ (62 / 100 : ℝ) * (((cNUp * (N - 1) + cAUp * (2 ^ a1) : Nat) : ℝ) / (FP_SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (by norm_num)
    _ ≤ (L0 * (((rho15 : ℝ) / (S15 : ℝ)) / (((s0mUp : ℝ) / (FP_SCALE : ℝ)) * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) := hstep1
    _ ≤ (L0 * (rhoG / (s0m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_ge (by dsimp only [L0]; positivity)) (sq_nonneg _)

/-- Soundness of the integer Heavy exponent check (uniform over all `18 ≤ pIdx < jMax`). -/
private theorem checkHeavyExpo_real_sound {cert : Tower1FifoCert} {a1 N rhoHP24 s0mUp : Nat}
    {rhoOverP s0m : ℝ}
    (hK1 : 0 < cert.K1_e9) (halpha : 0 < cert.alpha_e9) (hed : cert.eden1_e9 < FP_SCALE)
    (hs0m_pos : 0 < s0m)
    (hs0m_le : s0m ≤ (s0mUp : ℝ) / (FP_SCALE : ℝ))
    (hrho_ge : (rhoHP24 : ℝ) / ((10 ^ 24 : Nat) : ℝ) ≤ rhoOverP)
    (hnat : 62 * 10 ^ 24 * s0mUp *
        (divUp (mulUp (FP_SCALE + cert.K1_e9) cert.alpha_e9) cert.K1_e9 * (N - 1) +
         mulUp (4 * divUp (mulUp cert.alpha_e9 cert.alpha_e9) cert.K1_e9)
           (divUp (FP_SCALE + cert.em1s1_e9) (FP_SCALE - cert.eden1_e9)) * (2 ^ a1)) ≤
      100 * cert.L0Eff_e9 * FP_SCALE * rhoHP24 * (N - 1) * (N - 1)) :
    let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
    let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
    let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
    let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
      (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
    (62 / 100 : ℝ) ≤
      (L0 * (rhoOverP / s0m)) * (((N - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0) := by
  have h1 := checkExpo_real_sound (cert := cert) (a1 := a1) (N := N) (rho15 := rhoHP24)
    (s0mUp := s0mUp) (pv := 10 ^ 9) (rhoG := rhoOverP * (10 ^ 9 : ℝ)) (s0m := s0m)
    hK1 halpha hed (by decide) hs0m_pos hs0m_le
    (by
      unfold S15
      have hrew : (rhoHP24 : ℝ) / ((10 ^ 15 : Nat) : ℝ) = ((rhoHP24 : ℝ) / ((10 ^ 24 : Nat) : ℝ)) * (10 ^ 9 : ℝ) := by
        push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hrho_ge (by positivity))
    (by
      unfold S15
      have h10 : 62 * 10 ^ 15 * s0mUp * 10 ^ 9 = 62 * 10 ^ 24 * s0mUp := by
        have : 10 ^ 15 * 10 ^ 9 = 10 ^ 24 := by rw [← Nat.pow_add]
        calc 62 * 10 ^ 15 * s0mUp * 10 ^ 9 = 62 * (10 ^ 15 * 10 ^ 9) * s0mUp := by ring
          _ = 62 * 10 ^ 24 * s0mUp := by rw [this]
      rw [h10]; exact hnat)
  have hrew : rhoOverP * (10 ^ 9 : ℝ) / (s0m * ((10 ^ 9 : Nat) : ℝ)) = rhoOverP / s0m := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp [(by positivity : (10 : ℝ) ^ 9 ≠ 0)]
  simpa only [hrew] using h1

/-- Exact `n1Total` matching `TrialLoopModel.phaseN1Schedule` product `s.1 * s.2`. -/
def opt5CN1Total (m : Nat) (isHeavy isScaleA : Bool) (pIdx : Nat) : Nat :=
  if isHeavy then (dimParams m).n1Heavy
  else if isScaleA then 1024 * scaleAN1Div1024 m pIdx
  else 1024 * lightN1Div1024 m pIdx

/-- **Single-Prime Good-Prime Selection (`exists_good_prime_opt5c_single`):**
Covers ALL `m ∈ {64, 65}` (Scale A, Light, Heavy) AND ALL `40 ≤ m ≤ 63` Heavy lattices
(`dualGaussianMassNonzero B_norm (tRefOpt5C m) > (228/10000) * p[17]`), yielding a single active
prime with `e0 = 6/100`, `d2 = 16/100`, `cDual = 228/10000`, and exact 1-FIFO Level-1 exponent `≥ 62/100`! -/
theorem exists_good_prime_opt5c_single {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (B_norm R : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1)
    (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i) (hgram : Rᵀ * R = B_normᵀ * B_norm)
    (hdual_ub : dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD ((dimParams m).jMax - 1) ⟨1, 6, 3⟩).val : ℝ))
    (hsingle : 64 ≤ m ∨
      (228 / 10000 : ℝ) * ((prothPrimeTable.getD 17 ⟨1, 6, 3⟩).val : ℝ) <
        dualGaussianMassNonzero B_norm (tRefOpt5C m)) :
    ∃ (isHeavy isScaleA : Bool) (pIdx : Nat),
      let dp := dimParams m
      let s0Fp32 := if isHeavy then dp.s0HeavyFp32 else if isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
      let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
      let pv := (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val
      let N := opt5CN1Total m isHeavy isScaleA pIdx
      let cert := evalTower1FifoNat m (if isHeavy then [4, 4, 5] else [5, 6])
        (if isHeavy then [3, 1, 1] else [4, 1])
        (if isHeavy then aHeavy1Fifo m else aLight1Fifo m) chiNum
      ((isHeavy = false ∧ isScaleA = true ∧ dp.isTwoScale = true ∧ 7 ≤ pIdx ∧ pIdx < dp.nScaleAPrimes) ∨
       (isHeavy = false ∧ isScaleA = false ∧ pIdx < dp.nLightPrimes) ∨
       (isHeavy = true ∧ isScaleA = false ∧ dp.nLightPrimes ≤ pIdx ∧ pIdx < dp.jMax)) ∧
      (∀ s0_real : ℝ,
        Real.sqrt (999 / 1000) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ s0_real →
        s0_real ≤ Real.sqrt (1001 / 1000) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) →
        let t_real := s0_real / ((chiNum : ℝ) / 1000)
        dualGaussianMassNonzero B_norm t_real ≤ (228 / 10000 : ℝ) * (pv : ℝ) ∧
        ∀ T_hit : ℝ, (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 ≤ T_hit →
          let rhoG := ∑' z : Fin m → ℤ,
            if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0
          let K1 := (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ)
          let alpha := (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)
          let L0 := (cert.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ)
          let a1 := (towerLevelDesc m isHeavy 1).a
          let A0 := ((2 ^ a1 : Nat) : ℝ) * ((1 + (cert.em1s1_e9 : ℝ) / (FP_SCALE : ℝ)) /
            (1 - (cert.eden1_e9 : ℝ) / (FP_SCALE : ℝ)))
          (62 / 100 : ℝ) ≤
            (L0 * (rhoG / (s0_real ^ m * (pv : ℝ)))) * (((N - 1 : Nat) : ℝ) ^ 2) /
              (((1 + K1) * alpha / K1) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K1) * A0)) := by
  have hdet : B_norm.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  have hdv := dimParams_all_valid ⟨m - 40, by omega⟩
  have hchk_all := checkOpt5C_all ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hdv hchk_all
  set dp := dimParams m
  have hjMax_le144 : dp.jMax ≤ 144 := hdv.2.2.2.2.1
  have hnL18 : dp.nLightPrimes = 18 := hdv.2.2.2.2.2.1
  have hnL_le : dp.nLightPrimes ≤ dp.jMax := hdv.2.2.2.2.2.2.1
  have hm_pos : 0 < m := by omega
  -- Unpack `checkOpt5CDim` boolean components
  unfold checkOpt5CDim at hchk_all
  simp only [show 40 + (m - 40) = m by omega, Bool.and_eq_true] at hchk_all
  rcases hchk_all with ⟨⟨⟨⟨⟨⟨hokT, hokTail⟩, hokSV⟩, hokL0⟩, hokLRest⟩, hokH⟩, hokA⟩
  -- Helper: from `1000 * (a * 2^32)^2 <= 999 * (s * 10^5)^2` deduce `a/10^5 <= sqrt(999/1000) * s / 2^32`
  have hsq_lo : ∀ (a s : Nat), 1000 * (a * 2 ^ 32) ^ 2 ≤ 999 * (s * 100000) ^ 2 →
      (a : ℝ) / 100000 ≤ Real.sqrt (999 / 1000) * ((s : ℝ) / (2 : ℝ) ^ 32) := fun a s h => by
    have hR : (1000 : ℝ) * ((a : ℝ) * (2 : ℝ) ^ 32) ^ 2 ≤ 999 * ((s : ℝ) * 100000) ^ 2 := by exact_mod_cast h
    have hsq : ((a : ℝ) / 100000) ^ 2 ≤ (Real.sqrt (999 / 1000) * ((s : ℝ) / (2 : ℝ) ^ 32)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow, div_pow, div_le_iff₀ (by positivity)]
      have hrew : 999 / 1000 * ((s : ℝ) ^ 2 / ((2 : ℝ) ^ 32) ^ 2) * (100000 : ℝ) ^ 2 =
          999 * ((s : ℝ) * 100000) ^ 2 / (1000 * ((2 : ℝ) ^ 32) ^ 2) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]; nlinarith only [hR]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsq_hi : ∀ (a s : Nat), 1001 * (s * 100000) ^ 2 ≤ 1000 * (a * 2 ^ 32) ^ 2 →
      Real.sqrt (1001 / 1000) * ((s : ℝ) / (2 : ℝ) ^ 32) ≤ (a : ℝ) / 100000 := fun a s h => by
    have hR : (1001 : ℝ) * ((s : ℝ) * 100000) ^ 2 ≤ 1000 * ((a : ℝ) * (2 : ℝ) ^ 32) ^ 2 := by exact_mod_cast h
    have hsq : (Real.sqrt (1001 / 1000) * ((s : ℝ) / (2 : ℝ) ^ 32)) ^ 2 ≤ ((a : ℝ) / 100000) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow, div_pow]
      have hrew : 1001 / 1000 * ((s : ℝ) ^ 2 / ((2 : ℝ) ^ 32) ^ 2) =
          1001 * (s : ℝ) ^ 2 / (1000 * ((2 : ℝ) ^ 32) ^ 2) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hR]
    exact le_of_sq_le_sq hsq (by positivity)
  -- Helper: cubic-pow128 single-vector exponential lower bound
  have hsv_exp : ∀ (yN pN rN rD sLo : Nat) (s0 : ℝ),
      0 < sLo → (sLo : ℝ) / 100000 ≤ s0 →
      yN ≤ 1000000 →
      31415927 * rN ^ 2 * 10 ^ 9 ≤ yN * 128 * sLo ^ 2 * rD ^ 2 →
      6 * pN * 10 ^ 12 + 6 * yN * 10 ^ 12 + yN ^ 3 ≤ 6 * 10 ^ 18 + 3 * yN ^ 2 * 10 ^ 6 →
      0 < rD →
      (pow2Dn7 pN : ℝ) / (S15 : ℝ) ≤
        Real.exp (-Real.pi * ((rN : ℝ) / (rD : ℝ)) ^ 2 / s0 ^ 2) := fun yN pN rN rD sLo s0 hsLo_pos hs0_lo hy1 hxy hp hrD_pos => by
    have hsLoR : (0 : ℝ) < (sLo : ℝ) / 100000 := div_pos (by exact_mod_cast hsLo_pos) (by norm_num)
    have hs0_pos : 0 < s0 := lt_of_lt_of_le hsLoR hs0_lo
    have hpi : Real.pi < 31415927 / 10 ^ 7 := by have := Real.pi_lt_d20; linarith
    have hxyR : (31415927 : ℝ) * (rN : ℝ) ^ 2 * 10 ^ 9 ≤ (yN : ℝ) * 128 * (sLo : ℝ) ^ 2 * (rD : ℝ) ^ 2 := by
      exact_mod_cast hxy
    have harg : Real.pi * ((rN : ℝ) / (rD : ℝ)) ^ 2 / s0 ^ 2 ≤ 128 * ((yN : ℝ) / 10 ^ 6) := by
      have hrDR : (0 : ℝ) < (rD : ℝ) := by exact_mod_cast hrD_pos
      have hsSq : ((sLo : ℝ) / 100000) ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hsLoR.le hs0_lo 2
      have h1 : Real.pi * ((rN : ℝ) / (rD : ℝ)) ^ 2 / s0 ^ 2 ≤
          (31415927 / 10 ^ 7 : ℝ) * ((rN : ℝ) / (rD : ℝ)) ^ 2 / ((sLo : ℝ) / 100000) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hpi.le (sq_nonneg _)) (pow_pos hsLoR 2) hsSq
      refine h1.trans ?_
      rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
      have hrew : (31415927 / 10 ^ 7 : ℝ) * ((rN : ℝ) ^ 2 / (rD : ℝ) ^ 2) =
          (31415927 * (rN : ℝ) ^ 2) / (10 ^ 7 * (rD : ℝ) ^ 2) := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have hrew2 : 128 * ((yN : ℝ) / 10 ^ 6) * ((sLo : ℝ) ^ 2 / (100000 : ℝ) ^ 2) * (10 ^ 7 * (rD : ℝ) ^ 2) =
          (yN : ℝ) * 128 * (sLo : ℝ) ^ 2 * (rD : ℝ) ^ 2 / 10 ^ 9 := by ring
      rw [hrew2, le_div_iff₀ (by positivity)]; nlinarith only [hxyR]
    have hpR : 6 * (pN : ℝ) * 10 ^ 12 + 6 * (yN : ℝ) * 10 ^ 12 + (yN : ℝ) ^ 3 ≤
        6 * 10 ^ 18 + 3 * (yN : ℝ) ^ 2 * 10 ^ 6 := by exact_mod_cast hp
    have hp_le : (pN : ℝ) / 10 ^ 6 ≤ 1 - (yN : ℝ) / 10 ^ 6 + ((yN : ℝ) / 10 ^ 6) ^ 2 / 2 - ((yN : ℝ) / 10 ^ 6) ^ 3 / 6 := by
      have hdiff : 6 * (10 : ℝ) ^ 18 * ((1 - (yN : ℝ) / 10 ^ 6 + ((yN : ℝ) / 10 ^ 6) ^ 2 / 2 -
          ((yN : ℝ) / 10 ^ 6) ^ 3 / 6) - (pN : ℝ) / 10 ^ 6) =
          (6 * 10 ^ 18 + 3 * (yN : ℝ) ^ 2 * 10 ^ 6) - (6 * (pN : ℝ) * 10 ^ 12 + 6 * (yN : ℝ) * 10 ^ 12 + (yN : ℝ) ^ 3) := by ring
      have hnn : 0 ≤ 6 * (10 : ℝ) ^ 18 * ((1 - (yN : ℝ) / 10 ^ 6 + ((yN : ℝ) / 10 ^ 6) ^ 2 / 2 -
          ((yN : ℝ) / 10 ^ 6) ^ 3 / 6) - (pN : ℝ) / 10 ^ 6) := by rw [hdiff]; linarith only [hpR]
      linarith only [nonneg_of_mul_nonneg_right hnn (by positivity : (0 : ℝ) < 6 * 10 ^ 18)]
    calc (pow2Dn7 pN : ℝ) / (S15 : ℝ)
        ≤ ((pN : ℝ) / 10 ^ 6) ^ 128 := pow2Dn7_sound pN
      _ ≤ (1 - (yN : ℝ) / 10 ^ 6 + ((yN : ℝ) / 10 ^ 6) ^ 2 / 2 - ((yN : ℝ) / 10 ^ 6) ^ 3 / 6) ^ 128 :=
          pow_le_pow_left₀ (by positivity) hp_le 128
      _ ≤ Real.exp (-(128 * ((yN : ℝ) / 10 ^ 6))) :=
          cubic_pow128_le_exp_neg (by positivity) (by rw [div_le_one (by positivity)]; exact_mod_cast hy1)
      _ ≤ Real.exp (-Real.pi * ((rN : ℝ) / (rD : ℝ)) ^ 2 / s0 ^ 2) := by
          apply Real.exp_le_exp.mpr; rw [neg_mul, neg_div]; linarith only [harg]
  -- Helper: check if we are in Scale A (`m ∈ {64, 65}` AND `λ_1(B_norm) ≥ r0(m)`)!
  let r0Sq : ℝ :=
    if m = 64 then ((2745271 : ℝ) / 1000000) ^ 2
    else (((93 : ℝ) / 100) * ((2951135 : ℝ) / 1000000)) ^ 2
  by_cases hScaleA : (m = 64 ∨ m = 65) ∧
      (∀ z : Fin m → ℤ, z ≠ 0 → r0Sq ≤ vecSqNorm (B_norm.mulVec (liftZ z)))
  · -- CASE A: Scale-A Light at `pIdx = 7` (`m ∈ {64, 65}`)!
    have hm6465 : (m == 64 || m == 65) = true := by
      rcases hScaleA.1 with rfl | rfl <;> decide
    simp only [hm6465, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokA
    rcases hokA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2s, h7lt⟩, hloA⟩, hhiA⟩, htALo⟩, hDA⟩, hyA1⟩, hxyA⟩, hpA⟩,
      ⟨⟨⟨⟨hK1A, halphaA⟩, hedA⟩, hNA1⟩, hexpA⟩⟩
    refine ⟨false, true, 7, Or.inl ⟨rfl, rfl, h2s, le_rfl, h7lt⟩, ?_⟩
    intro s0_real hs0_lo hs0_hi
    dsimp only at hs0_lo hs0_hi ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hs0_lo hs0_hi ⊢
    have hchiA : chiLight1Fifo m = 1426 := by rcases hScaleA.1 with rfl | rfl <;> decide
    rw [hchiA]
    set loA : Nat := if m = 64 then 137046 else 135741
    set hiA : Nat := if m = 64 then 137184 else 135878
    set yA : Nat := if m = 64 then 113812 else 116011
    set pA : Nat := if m = 64 then 892418 else 890458
    set tALo100k : Nat := if m = 64 then 96105 else 95190
    set epsA10 : Nat := if m = 64 then 172 else 170
    set p7 : Nat := (prothPrimeTable.getD 7 ⟨1, 6, 3⟩).val
    have hloA_pos : 0 < loA := by rcases hScaleA.1 with rfl | rfl <;> decide
    have htALo_pos : 0 < tALo100k := by rcases hScaleA.1 with rfl | rfl <;> decide
    have hp7_pos : 0 < p7 := by decide
    have hloA' : 1000 * (loA * 2 ^ 32) ^ 2 ≤ 999 * (dp.s0ScaleAFp32 * 100000) ^ 2 := by
      rcases hScaleA.1 with rfl | rfl <;> decide
    have hhiA' : 1001 * (dp.s0ScaleAFp32 * 100000) ^ 2 ≤ 1000 * (hiA * 2 ^ 32) ^ 2 := by
      rcases hScaleA.1 with rfl | rfl <;> decide
    have hs0_lo_r : (loA : ℝ) / 100000 ≤ s0_real := (hsq_lo loA dp.s0ScaleAFp32 hloA').trans hs0_lo
    have hs0_hi_r : s0_real ≤ (hiA : ℝ) / 100000 := hs0_hi.trans (hsq_hi hiA dp.s0ScaleAFp32 hhiA')
    have hs0_pos : 0 < s0_real := lt_of_lt_of_le (div_pos (by exact_mod_cast hloA_pos) (by norm_num)) hs0_lo_r
    set t_real : ℝ := s0_real / ((1426 : Nat) : ℝ) * 1000
    have ht_eq : s0_real / ((1426 : ℝ) / 1000) = t_real := by dsimp only [t_real]; ring
    have ht_ge : (tALo100k : ℝ) / 100000 ≤ s0_real / ((1426 : ℝ) / 1000) := by
      have htR : (tALo100k : ℝ) * 1426 ≤ (loA : ℝ) * 1000 := by exact_mod_cast htALo
      have h1 : (tALo100k : ℝ) / 100000 ≤ ((loA : ℝ) / 100000) / ((1426 : ℝ) / 1000) := by
        rw [le_div_iff₀ (by norm_num)]; linarith only [htR]
      exact h1.trans (div_le_div_of_nonneg_right hs0_lo_r (by norm_num))
    have ht_pos : 0 < s0_real / ((1426 : ℝ) / 1000) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast htALo_pos) (by norm_num)) ht_ge
    -- 1) Dual mass bound via `primal_ce_64_unit` / `primal_ce_65_unit`!
    have hdualA : dualGaussianMassNonzero B_norm (s0_real / ((1426 : ℝ) / 1000)) ≤ (228 / 10000 : ℝ) * (p7 : ℝ) := by
      set tA_cert : ℝ := if m = 64 then (25 : ℝ) / 26 else (20 : ℝ) / 21
      have htA_pos : 0 < tA_cert := by rcases hScaleA.1 with rfl | rfl <;> norm_num [tA_cert]
      have hprimal_ce : latticeGaussianMass B_norm tA_cert 0 ≤ (epsA10 : ℝ) / 10 := by
        rcases hScaleA.1 with rfl | rfl
        · have hce := primal_ce_64_unit B_norm hdet1 (fun z hz => by
            have h := hScaleA.2 z hz; dsimp only [r0Sq] at h; rw [ite_eq_left rfl] at h; exact h)
          have heq : latticeGaussianMass B_norm tA_cert 0 =
              ∑' z : Fin 64 → ℤ, Real.exp (-Real.pi * (∑ i : Fin 64, (B_norm.mulVec (fun j => (z j : ℝ)) i) ^ 2) / ((25 : ℝ) / 26) ^ 2) := by
            unfold latticeGaussianMass gaussianRho vecSqNorm liftZ; simp only [tA_cert, ↓reduceIte, add_zero]
          rw [heq]; exact hce.trans (by dsimp only [epsA10]; norm_num)
        · have hce := primal_ce_65_unit B_norm hdet1 (fun z hz => by
            have h := hScaleA.2 z hz; dsimp only [r0Sq] at h
            rw [ite_eq_right (by decide : ¬(65 = 64))] at h; exact h)
          have heq : latticeGaussianMass B_norm tA_cert 0 =
              ∑' z : Fin 65 → ℤ, Real.exp (-Real.pi * (∑ i : Fin 65, (B_norm.mulVec (fun j => (z j : ℝ)) i) ^ 2) / ((20 : ℝ) / 21) ^ 2) := by
            unfold latticeGaussianMass gaussianRho vecSqNorm liftZ
            simp only [tA_cert, show ¬(65 = 64) by decide, ↓reduceIte, add_zero]
          rw [heq]; exact hce.trans (by dsimp only [epsA10]; norm_num)
      have hpois_t : ∀ s : ℝ, 0 < s → s ≤ tA_cert →
          (tALo100k : ℝ) / 100000 ≤ s →
          dualGaussianMassNonzero B_norm s ≤ (228 / 10000 : ℝ) * (p7 : ℝ) := fun s hs hle hge => by
        have hmono : latticeGaussianMass B_norm s 0 ≤ latticeGaussianMass B_norm tA_cert 0 := by
          refine (summable_latticeGaussian B_norm hdet hs 0).tsum_le_tsum (fun z => ?_)
            (summable_latticeGaussian B_norm hdet htA_pos 0)
          simp only [add_zero]; unfold gaussianRho; apply Real.exp_le_exp.mpr
          have h1 := div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg (B_norm.mulVec (liftZ z))))
            (pow_pos hs 2) (pow_le_pow_left₀ hs.le hle 2)
          have hL : -Real.pi * vecSqNorm (B_norm.mulVec (liftZ z)) / s ^ 2 =
              -(Real.pi * vecSqNorm (B_norm.mulVec (liftZ z)) / s ^ 2) := by ring
          have hR' : -Real.pi * vecSqNorm (B_norm.mulVec (liftZ z)) / tA_cert ^ 2 =
              -(Real.pi * vecSqNorm (B_norm.mulVec (liftZ z)) / tA_cert ^ 2) := by ring
          rw [hL, hR']; linarith only [h1]
        have hpois := poisson_lattice_unshifted_nonzero B_norm hdet hs
        rw [hdet1, div_one] at hpois
        have hpow_le : (powDn100k tALo100k m : ℝ) / (FP_SCALE : ℝ) ≤ s ^ m :=
          (powDn100k_sound tALo100k m).trans (pow_le_pow_left₀ (by positivity) hge m)
        have hDA_R : (10000 : ℝ) * (epsA10 : ℝ) * (FP_SCALE : ℝ) ≤
            10 * (228 * (p7 : ℝ) + 10000) * (powDn100k tALo100k m : ℝ) := by exact_mod_cast hDA
        have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
        have hprod : ((epsA10 : ℝ) / 10) ≤ (1 + (228 / 10000 : ℝ) * (p7 : ℝ)) * s ^ m := by
          have hstep1 : (epsA10 : ℝ) / 10 ≤ (1 + (228 / 10000 : ℝ) * (p7 : ℝ)) * ((powDn100k tALo100k m : ℝ) / (FP_SCALE : ℝ)) := by
            rw [show (1 + (228 / 10000 : ℝ) * (p7 : ℝ)) * ((powDn100k tALo100k m : ℝ) / (FP_SCALE : ℝ)) =
              ((228 * (p7 : ℝ) + 10000) * (powDn100k tALo100k m : ℝ)) / (10000 * (FP_SCALE : ℝ)) by ring,
              div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith only [hDA_R]
          exact hstep1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        have hle_tot : s ^ m * (1 + dualGaussianMassNonzero B_norm s) ≤ (1 + (228 / 10000 : ℝ) * (p7 : ℝ)) * s ^ m :=
          (hpois ▸ hmono).trans (hprimal_ce.trans hprod)
        have hsm_pos : 0 < s ^ m := pow_pos hs m
        nlinarith only [hle_tot, hsm_pos]
      by_cases hcmp : s0_real / ((1426 : ℝ) / 1000) ≤ tA_cert
      · exact hpois_t _ ht_pos hcmp ht_ge
      · have hgeA : tA_cert ≤ s0_real / ((1426 : ℝ) / 1000) := le_of_not_ge hcmp
        have htA_ge_lo : (tALo100k : ℝ) / 100000 ≤ tA_cert := by
          rcases hScaleA.1 with rfl | rfl <;> norm_num [tALo100k, tA_cert]
        exact (dualGaussianMassNonzero_anti B_norm hdet htA_pos hgeA).trans (hpois_t tA_cert htA_pos le_rfl htA_ge_lo)
    refine ⟨hdualA, fun T_hit hT => ?_⟩
    -- 2) Single-vector `Existence65` lower bound at Scale A!
    obtain ⟨z0, hz0, hz0_norm⟩ := exists_short_vector_real_le_870919 (by omega) hm65 B_norm hdet
    rw [hdet1, Real.one_rpow, mul_one] at hz0_norm
    have hRT : ((870919 : ℝ) / 100000) ≤ T_hit :=
      (by norm_num : ((870919 : ℝ) / 100000) ≤ (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2).trans hT
    have hrho_sv := rhoG_ge_of_short_vec B_norm hdet hs0_pos hRT hz0 hz0_norm
    have hrho_sv' : 2 * Real.exp (-Real.pi * ((2951135 : ℝ) / 1000000) ^ 2 / s0_real ^ 2) ≤
        ∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0 := by
      refine le_trans ?_ hrho_sv
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have h87 : ((870919 : ℝ) / 100000) ≤ ((2951135 : ℝ) / 1000000) ^ 2 := by norm_num
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h87 Real.pi_pos.le) (sq_nonneg s0_real)
      have h1 : -Real.pi * ((2951135 : ℝ) / 1000000) ^ 2 / s0_real ^ 2 = -(Real.pi * ((2951135 : ℝ) / 1000000) ^ 2 / s0_real ^ 2) := by ring
      have h2 : -Real.pi * ((870919 : ℝ) / 100000) / s0_real ^ 2 = -(Real.pi * ((870919 : ℝ) / 100000) / s0_real ^ 2) := by ring
      linarith only [hmul, h1, h2]
    have hexp_lb := hsv_exp yA pA 2951135 1000000 loA s0_real hloA_pos hs0_lo_r hyA1 hxyA hpA (by decide)
    have hrho_ge : ((2 * pow2Dn7 pA : Nat) : ℝ) / (S15 : ℝ) ≤
        ∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0 := by
      push_cast; rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hexp_lb (by norm_num)).trans hrho_sv'
    have hs0m_le : s0_real ^ m ≤ (powUp100k hiA m : ℝ) / (FP_SCALE : ℝ) :=
      (pow_le_pow_left₀ hs0_pos.le hs0_hi_r m).trans (powUp100k_sound hiA m)
    have hN_eq : opt5CN1Total m false true 7 = 1024 * scaleAN1Div1024 m 7 := rfl
    rw [hN_eq]
    have hres := checkExpo_real_sound (a1 := (towerLevelDesc m false 1).a) (N := 1024 * scaleAN1Div1024 m 7)
      (rho15 := 2 * pow2Dn7 pA) (s0mUp := powUp100k hiA m) (pv := p7)
      hK1A halphaA hedA hp7_pos (pow_pos hs0_pos m) hs0m_le hrho_ge hexpA
    simpa only [hchiA] using hres
  · -- CASE B: Either `40 ≤ m ≤ 63`, OR `m ∈ {64, 65}` with `∃ z0 ≠ 0, ‖B_norm z0‖^2 < r0Sq`!
    -- Unpack `hokT`, `hokTail`, `hokSV`
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hokT hokTail hokSV
    rcases hokT with ⟨⟨⟨⟨⟨⟨htRef_pos, htail_lt⟩, htRefL⟩, htRefH⟩, hs0LLo_ok⟩, hs0LHi_ok⟩, hs0HHi_ok⟩
    rcases hokTail with ⟨hu_ok, htail_case⟩
    rcases hokSV with ⟨⟨hyL1, hxyL⟩, hpL_ok⟩
    set tRef := tRef100kTable.getD (m - 40) 0
    set tail := tail100kTable.getD (m - 40) 100000
    set s0LLo := s0LLo100kTable.getD (m - 40) 0
    set s0LHi := s0LHi100kTable.getD (m - 40) 0
    set s0HHi := s0HHi100kTable.getD (m - 40) 0
    set yL := yNumLTable.getD (m - 40) 0
    set pL := pNumLTable.getD (m - 40) 0
    have htRef_eq : tRefOpt5C m = (tRef : ℝ) / 100000 := by
      unfold tRefOpt5C; dsimp only [tRef]
      have h26 : tRef100kTable.length = 26 := by decide
      have hlen : m - 40 < tRef100kTable.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    have htRefR_pos : 0 < tRefOpt5C m := by rw [htRef_eq]; exact div_pos (by exact_mod_cast htRef_pos) (by norm_num)
    -- Select the LEAST `j < dp.jMax` such that `dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤ (228/10000) * p[j]`!
    let Pj : Nat → Prop := fun j =>
      dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤ (228 / 10000 : ℝ) * ((prothPrimeTable.getD j ⟨1, 6, 3⟩).val : ℝ)
    have hj_ex : ∃ j, Pj j := ⟨dp.jMax - 1, hdual_ub⟩
    classical
    set jStar : Nat := Nat.find hj_ex
    have hjStar_ok : Pj jStar := Nat.find_spec hj_ex
    have hjStar_lt : jStar < dp.jMax := by
      have hle : jStar ≤ dp.jMax - 1 := Nat.find_min' hj_ex hdual_ub
      have hpos : 0 < dp.jMax := by omega
      omega
    have hjStar_min : ∀ j < jStar, (228 / 10000 : ℝ) * ((prothPrimeTable.getD j ⟨1, 6, 3⟩).val : ℝ) <
        dualGaussianMassNonzero B_norm (tRefOpt5C m) := fun j hj => lt_of_not_ge (Nat.find_min hj_ex hj)
    -- Prove Banaszczyk tail upper bound `tail / 100000` at `tRefOpt5C m` and `T_hit`!
    have htail_bound : ∀ T_hit : ℝ, (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 ≤ T_hit →
        let u := 2 * Real.pi * T_hit / ((m : ℝ) * (tRefOpt5C m) ^ 2)
        1 < u ∧ min (1 / u) ((u * Real.exp (1 - u)) ^ ((m : ℝ) / 2)) ≤ (tail : ℝ) / 100000 := fun T_hit hT => by
      intro u
      set uNum : Nat := 2 * 31415926 * 9999999 * (2951135 ^ 2)
      set uDen : Nat := m * (tRef ^ 2) * (10 ^ 16)
      have huDen_pos : 0 < uDen := by dsimp only [uDen]; positivity
      have huLo_gt1 : (1 : ℝ) < (uNum : ℝ) / (uDen : ℝ) := (one_lt_div (by exact_mod_cast huDen_pos)).mpr (by exact_mod_cast hu_ok)
      have hpi : (31415926 : ℝ) / 10 ^ 7 < Real.pi := by have := Real.pi_gt_d20; linarith
      have hu_ge : (uNum : ℝ) / (uDen : ℝ) ≤ u := by
        dsimp only [u, uNum, uDen]; rw [htRef_eq, div_pow]
        have h1 : (2 * ((31415926 : ℝ) / 10 ^ 7) * ((9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2)) /
            ((m : ℝ) * ((tRef : ℝ) ^ 2 / (100000 : ℝ) ^ 2)) ≤
            2 * Real.pi * T_hit / ((m : ℝ) * ((tRef : ℝ) ^ 2 / (100000 : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul (by linarith only [hpi]) hT (by positivity) (by positivity)) (by positivity)
        refine (le_of_eq ?_).trans h1
        push_cast; field_simp [(by exact_mod_cast hm_pos.ne' : (m : ℝ) ≠ 0), (by exact_mod_cast htRef_pos.ne' : (tRef : ℝ) ≠ 0)]; ring
      have hu1 : 1 < u := lt_of_lt_of_le huLo_gt1 hu_ge
      refine ⟨hu1, ?_⟩
      rcases htail_case with hmk | hban
      · refine (min_le_left _ _).trans ?_
        have h1 : 1 / u ≤ (uDen : ℝ) / (uNum : ℝ) := by
          have hinv : 1 / u ≤ 1 / ((uNum : ℝ) / (uDen : ℝ)) :=
            one_div_le_one_div_of_le (by linarith only [huLo_gt1]) hu_ge
          exact hinv.trans_eq (one_div_div (uNum : ℝ) (uDen : ℝ))
        have hmkR : (uDen : ℝ) * 100000 ≤ (tail : ℝ) * (uNum : ℝ) := by exact_mod_cast hmk
        exact h1.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hmkR])
      · refine (min_le_right _ _).trans ?_
        -- `u * exp(1 - u)` is antitone on `[1, ∞)`!
        have hanti_ue : u * Real.exp (1 - u) ≤ ((uNum : ℝ) / (uDen : ℝ)) * Real.exp (1 - (uNum : ℝ) / (uDen : ℝ)) := by
          let f : ℝ → ℝ := fun x => x * Real.exp (1 - x)
          have hderiv : ∀ x : ℝ, HasDerivAt f ((1 - x) * Real.exp (1 - x)) x := fun x => by
            have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
            have h2 : HasDerivAt (fun y : ℝ => Real.exp (1 - y)) (Real.exp (1 - x) * (-1)) x :=
              (Real.hasDerivAt_exp (1 - x)).comp x h1
            have h3 : HasDerivAt f (1 * Real.exp (1 - x) + x * (Real.exp (1 - x) * (-1))) x :=
              (hasDerivAt_id' x).mul h2
            exact h3.congr_deriv (by ring)
          have hanti : AntitoneOn f (Set.Ici 1) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
              (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
              (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
            rw [interior_Ici] at hx; rw [(hderiv x).deriv]
            have hx1 : 1 < x := Set.mem_Ioi.mp hx
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hx1]) (Real.exp_pos _).le
          exact hanti (le_of_lt huLo_gt1) (le_of_lt hu1) hu_ge
        set xR : ℝ := (uNum : ℝ) / (uDen : ℝ) - 1
        have hxR_nn : 0 ≤ xR := by dsimp only [xR]; linarith only [huLo_gt1]
        have he6 := exp_neg_le_taylor6 hxR_nn
        have hsum_eq : ∑ i ∈ Finset.range 6, xR ^ i / (i.factorial : ℝ) =
            ((120 * uDen ^ 5 + 120 * (uNum - uDen) * uDen ^ 4 + 60 * (uNum - uDen) ^ 2 * uDen ^ 3 +
              20 * (uNum - uDen) ^ 3 * uDen ^ 2 + 5 * (uNum - uDen) ^ 4 * uDen + (uNum - uDen) ^ 5 : Nat) : ℝ) /
            (120 * (uDen : ℝ) ^ 5) := by
          have hsub : ((uNum - uDen : Nat) : ℝ) = (uNum : ℝ) - (uDen : ℝ) := Nat.cast_sub hu_ok.le
          have hx_eq : xR = ((uNum : ℝ) - (uDen : ℝ)) / (uDen : ℝ) := by
            dsimp only [xR]; field_simp [(by exact_mod_cast huDen_pos.ne' : (uDen : ℝ) ≠ 0)]
          rw [hx_eq]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, Nat.cast_add,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub]
          field_simp [(by exact_mod_cast huDen_pos.ne' : (uDen : ℝ) ≠ 0)]; ring
        set e6Num : Nat := 120 * uDen ^ 5 + 120 * (uNum - uDen) * uDen ^ 4 + 60 * (uNum - uDen) ^ 2 * uDen ^ 3 +
          20 * (uNum - uDen) ^ 3 * uDen ^ 2 + 5 * (uNum - uDen) ^ 4 * uDen + (uNum - uDen) ^ 5
        have he6_pos : 0 < e6Num := by dsimp only [e6Num]; positivity
        set baseNum : Nat := 120 * uNum * uDen ^ 4
        set base9 : Nat := (baseNum * FP_SCALE + e6Num - 1) / e6Num
        have hbase_le : ((uNum : ℝ) / (uDen : ℝ)) * Real.exp (1 - (uNum : ℝ) / (uDen : ℝ)) ≤
            (base9 : ℝ) / (FP_SCALE : ℝ) := by
          rw [show 1 - (uNum : ℝ) / (uDen : ℝ) = -xR by dsimp only [xR]; ring]
          refine (mul_le_mul_of_nonneg_left he6 (by positivity)).trans ?_
          rw [hsum_eq, inv_div]
          have hrew : (uNum : ℝ) / (uDen : ℝ) * (120 * (uDen : ℝ) ^ 5 / (e6Num : ℝ)) = (baseNum : ℝ) / (e6Num : ℝ) := by
            dsimp only [baseNum]; push_cast; field_simp [(by exact_mod_cast huDen_pos.ne' : (uDen : ℝ) ≠ 0)]
          rw [hrew]
          have hceil : baseNum * FP_SCALE ≤ e6Num * base9 := by
            dsimp only [base9]; have := Nat.div_add_mod (baseNum * FP_SCALE + e6Num - 1) e6Num
            have := Nat.mod_lt (baseNum * FP_SCALE + e6Num - 1) he6_pos; omega
          have hR : (baseNum : ℝ) * (FP_SCALE : ℝ) ≤ (e6Num : ℝ) * (base9 : ℝ) := by exact_mod_cast hceil
          rw [div_le_div_iff₀ (by exact_mod_cast he6_pos) (by unfold FP_SCALE; positivity)]
          linarith only [hR]
        have hpow_le : (u * Real.exp (1 - u)) ^ m ≤ (powUp base9 m : ℝ) / (FP_SCALE : ℝ) := by
          have hnn : 0 ≤ u * Real.exp (1 - u) := mul_nonneg (by linarith only [hu1]) (Real.exp_pos _).le
          exact (pow_le_pow_left₀ hnn (hanti_ue.trans hbase_le) m).trans (powUp_sound (by omega : m < 4096))
        have hbanR : (powUp base9 m : ℝ) * 10 ^ 10 ≤ (tail : ℝ) * (tail : ℝ) * (FP_SCALE : ℝ) := by exact_mod_cast hban
        have hsq_le : ((u * Real.exp (1 - u)) ^ ((m : ℝ) / 2)) ^ 2 ≤ ((tail : ℝ) / 100000) ^ 2 := by
          have hnn : 0 ≤ u * Real.exp (1 - u) := mul_nonneg (by linarith only [hu1]) (Real.exp_pos _).le
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          refine hpow_le.trans ?_
          rw [div_pow, div_le_div_iff₀ (by unfold FP_SCALE; positivity) (by positivity)]
          linarith only [hbanR]
        exact le_of_sq_le_sq hsq_le (by positivity)
    -- Helper: `tRefOpt5C m ≤ s0_real / (chi / 1000)` for Light and Heavy
    have ht_le_s0 : ∀ (chi s0Fp : Nat) (s0_real : ℝ),
        0 < chi →
        1000 * (tRef * chi * 2 ^ 32) ^ 2 ≤ 999 * (s0Fp * 100000 * 1000) ^ 2 →
        Real.sqrt (999 / 1000) * ((s0Fp : ℝ) / (2 : ℝ) ^ 32) ≤ s0_real →
        tRefOpt5C m ≤ s0_real / ((chi : ℝ) / 1000) := fun chi s0Fp s0_real hchi hsq hlo => by
      rw [htRef_eq, le_div_iff₀ (div_pos (by exact_mod_cast hchi) (by norm_num))]
      have h1 : (tRef : ℝ) / 100000 * ((chi : ℝ) / 1000) ≤ Real.sqrt (999 / 1000) * ((s0Fp : ℝ) / (2 : ℝ) ^ 32) := by
        have hR : (1000 : ℝ) * ((tRef : ℝ) * (chi : ℝ) * (2 : ℝ) ^ 32) ^ 2 ≤
            999 * ((s0Fp : ℝ) * 100000 * 1000) ^ 2 := by exact_mod_cast hsq
        have hsq' : ((tRef : ℝ) / 100000 * ((chi : ℝ) / 1000)) ^ 2 ≤
            (Real.sqrt (999 / 1000) * ((s0Fp : ℝ) / (2 : ℝ) ^ 32)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow, div_pow, div_pow]
          have hL : (tRef : ℝ) ^ 2 / 100000 ^ 2 * ((chi : ℝ) ^ 2 / 1000 ^ 2) =
              ((tRef : ℝ) * (chi : ℝ)) ^ 2 / (100000 * 1000) ^ 2 := by ring
          have hR' : 999 / 1000 * ((s0Fp : ℝ) ^ 2 / ((2 : ℝ) ^ 32) ^ 2) =
              999 * (s0Fp : ℝ) ^ 2 / (1000 * ((2 : ℝ) ^ 32) ^ 2) := by ring
          rw [hL, hR', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hR]
        exact le_of_sq_le_sq hsq' (by positivity)
      exact h1.trans hlo
    -- Branch on Light (`jStar < 18`) vs Heavy (`18 ≤ jStar < dp.jMax`)!
    by_cases hLight : jStar < dp.nLightPrimes
    · -- CASE B1: Scale-B Light (`m ∈ {64, 65}`, `pIdx = jStar < 18`)
      have hm64 : 64 ≤ m := by
        rcases hsingle with h | hgt
        · exact h
        · exfalso
          have h17 : jStar ≤ 17 := by omega
          have hp_le : (prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val ≤ (prothPrimeTable.getD 17 ⟨1, 6, 3⟩).val := by
            have hall : ∀ i : Fin 18, (prothPrimeTable.getD i.val ⟨1, 6, 3⟩).val ≤ (prothPrimeTable.getD 17 ⟨1, 6, 3⟩).val := by decide
            exact hall ⟨jStar, by omega⟩
          have hp_leR : ((prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val : ℝ) ≤ ((prothPrimeTable.getD 17 ⟨1, 6, 3⟩).val : ℝ) := by
            exact_mod_cast hp_le
          linarith only [hjStar_ok, hgt, hp_leR]
      simp only [hm64, ↓reduceIte, decide_eq_true_eq] at htRefL hokL0 hokLRest
      refine ⟨false, false, jStar, Or.inr (Or.inl ⟨rfl, rfl, hLight⟩), ?_⟩
      intro s0_real hs0_lo hs0_hi
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hchiL_pos : 0 < chiLight1Fifo m := by
        have hv := chiLight1Fifo_valid hm40 hm65; unfold ValidChiNum at hv; omega
      have ht_ge := ht_le_s0 (chiLight1Fifo m) dp.s0LightFp32 s0_real hchiL_pos htRefL hs0_lo
      have hdualB : dualGaussianMassNonzero B_norm (s0_real / ((chiLight1Fifo m : ℝ) / 1000)) ≤
          (228 / 10000 : ℝ) * ((prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val : ℝ) :=
        (dualGaussianMassNonzero_anti B_norm hdet htRefR_pos ht_ge).trans hjStar_ok
      refine ⟨hdualB, fun T_hit hT => ?_⟩
      have hs0LLo_pos : 0 < s0LLo := by
        have hall : ∀ i : Fin 26, 0 < s0LLo100kTable.getD i.val 0 := by decide
        exact hall ⟨m - 40, by omega⟩
      have hs0_lo_r : (s0LLo : ℝ) / 100000 ≤ s0_real := (hsq_lo s0LLo dp.s0LightFp32 hs0LLo_ok).trans hs0_lo
      have hs0_hi_r : s0_real ≤ (s0LHi : ℝ) / 100000 := hs0_hi.trans (hsq_hi s0LHi dp.s0LightFp32 hs0LHi_ok)
      have hs0_pos : 0 < s0_real := lt_of_lt_of_le (div_pos (by exact_mod_cast hs0LLo_pos) (by norm_num)) hs0_lo_r
      have hs0m_le : s0_real ^ m ≤ (powUp100k s0LHi m : ℝ) / (FP_SCALE : ℝ) :=
        (pow_le_pow_left₀ hs0_pos.le hs0_hi_r m).trans (powUp100k_sound s0LHi m)
      have hpv_pos : 0 < (prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val := by
        have hall : ∀ i : Fin 18, 0 < (prothPrimeTable.getD i.val ⟨1, 6, 3⟩).val := by decide
        exact hall ⟨jStar, by omega⟩
      -- Single-vector lower bound `2 * pow2Dn7 pL / S15 ≤ rhoG`
      have hrho_sv_lb : ((2 * pow2Dn7 pL : Nat) : ℝ) / (S15 : ℝ) ≤
          ∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0 := by
        set rSvNum : Nat := if m ≤ 63 then 2951135 else if m == 64 then 2745271 else 274455555
        set rSvDen : Nat := if m ≤ 63 then 1000000 else if m == 64 then 1000000 else 100000000
        have hrD_pos : 0 < rSvDen := by dsimp only [rSvDen]; split_ifs <;> decide
        have hex_short : ∃ z0 : Fin m → ℤ, z0 ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z0)) ≤ ((rSvNum : ℝ) / (rSvDen : ℝ)) ^ 2 := by
          have hm6465 : m = 64 ∨ m = 65 := by omega
          have hnot_all : ¬(∀ z : Fin m → ℤ, z ≠ 0 → r0Sq ≤ vecSqNorm (B_norm.mulVec (liftZ z))) :=
            fun hall => hScaleA ⟨hm6465, hall⟩
          push Not at hnot_all
          obtain ⟨z0, hz0, hlt⟩ := hnot_all
          refine ⟨z0, hz0, hlt.le.trans (le_of_eq ?_)⟩
          rcases hm6465 with rfl | rfl
          · dsimp only [r0Sq, rSvNum, rSvDen]; norm_num
          · dsimp only [r0Sq, rSvNum, rSvDen]; norm_num
        obtain ⟨z0, hz0, hz0_norm⟩ := hex_short
        have hRT : ((rSvNum : ℝ) / (rSvDen : ℝ)) ^ 2 ≤ T_hit := by
          have hm6465 : m = 64 ∨ m = 65 := by omega
          have h1 : ((rSvNum : ℝ) / (rSvDen : ℝ)) ^ 2 ≤ (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 := by
            rcases hm6465 with rfl | rfl <;> dsimp only [rSvNum, rSvDen] <;> norm_num
          exact h1.trans hT
        have hsv1 := rhoG_ge_of_short_vec B_norm hdet hs0_pos hRT hz0 hz0_norm
        have hexp1 := hsv_exp yL pL rSvNum rSvDen s0LLo s0_real hs0LLo_pos hs0_lo_r hyL1 hxyL hpL_ok hrD_pos
        push_cast; rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hexp1 (by norm_num)).trans hsv1
      have hN_eq : opt5CN1Total m false false jStar = 1024 * lightN1Div1024 m jStar := rfl
      rw [hN_eq]
      by_cases hj0 : jStar = 0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hokL0
        rcases hokL0 with ⟨⟨⟨⟨hK1L, halphaL⟩, hedL⟩, _⟩, hexpL0⟩
        rw [hj0] at hpv_pos ⊢
        exact checkExpo_real_sound hK1L halphaL hedL hpv_pos (pow_pos hs0_pos m) hs0m_le hrho_sv_lb hexpL0
      · -- `1 ≤ jStar < 18`: use `max(rhoSv15, rhoPb15)`!
        have hj_idx : jStar - 1 ∈ List.range 17 := List.mem_range.mpr (by omega)
        have hokJ := List.all_eq_true.mp hokLRest (jStar - 1) hj_idx
        simp only [show jStar - 1 + 1 = jStar by omega, Bool.and_eq_true, decide_eq_true_eq] at hokJ
        rcases hokJ with ⟨⟨⟨⟨hK1L, halphaL⟩, hedL⟩, _⟩, hexpLJ⟩
        set pPrev := (prothPrimeTable.getD (jStar - 1) ⟨1, 6, 3⟩).val
        set pbPos := ((100000 - tail) * powDn100k tRef m * (10000 + 228 * pPrev)) / 1000
        set rhoPb15 := if S15 < pbPos then pbPos - S15 else 0
        have hrho_pb_lb : (rhoPb15 : ℝ) / (S15 : ℝ) ≤
            ∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0 := by
          by_cases hpos_pb : S15 < pbPos
          · simp only [rhoPb15, hpos_pb, ↓reduceIte]
            have hT_pos : 0 < T_hit := lt_of_lt_of_le (by norm_num) hT
            have hchi_ge1 : (1 : ℝ) ≤ (chiLight1Fifo m : ℝ) / 1000 := by
              have hv := chiLight1Fifo_valid hm40 hm65; unfold ValidChiNum at hv
              have : (1000 : ℝ) ≤ (chiLight1Fifo m : ℝ) := by exact_mod_cast (show 1000 ≤ chiLight1Fifo m by omega)
              linarith only [this]
            have ht_le_s : tRefOpt5C m ≤ s0_real := by
              have h1 : s0_real / ((chiLight1Fifo m : ℝ) / 1000) ≤ s0_real :=
                div_le_self hs0_pos.le hchi_ge1
              exact ht_ge.trans h1
            obtain ⟨hu1, htub⟩ := htail_bound T_hit hT
            have hpb := rhoG_ge_of_poisson_tail hm_pos B_norm hdet1 htRefR_pos ht_le_s hT_pos hu1 htub
            have hD_gt := hjStar_min (jStar - 1) (by omega)
            have htm_le : (powDn100k tRef m : ℝ) / (FP_SCALE : ℝ) ≤ (tRefOpt5C m) ^ m := by
              rw [htRef_eq]; exact powDn100k_sound tRef m
            have homT : 1 - (tail : ℝ) / 100000 = ((100000 - tail : Nat) : ℝ) / 100000 := by
              rw [Nat.cast_sub htail_lt.le]; push_cast; ring
            have h1D : ((10000 + 228 * pPrev : Nat) : ℝ) / 10000 ≤ 1 + dualGaussianMassNonzero B_norm (tRefOpt5C m) := by
              push_cast; linarith only [hD_gt]
            have hpb_le : ((pbPos - S15 : Nat) : ℝ) / (S15 : ℝ) ≤
                (1 - (tail : ℝ) / 100000) * (tRefOpt5C m) ^ m * (1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) - 1 := by
              rw [Nat.cast_sub hpos_pb.le, sub_div, div_self (by unfold S15; positivity), homT]
              have hfl : (pbPos : ℝ) / (S15 : ℝ) ≤
                  (((100000 - tail : Nat) : ℝ) / 100000) * ((powDn100k tRef m : ℝ) / (FP_SCALE : ℝ)) *
                    (((10000 + 228 * pPrev : Nat) : ℝ) / 10000) := by
                have hnat_fl : 1000 * pbPos ≤ (100000 - tail) * powDn100k tRef m * (10000 + 228 * pPrev) := by
                  dsimp only [pbPos]; omega
                have hR : (1000 : ℝ) * (pbPos : ℝ) ≤
                    ((100000 - tail : Nat) : ℝ) * (powDn100k tRef m : ℝ) * ((10000 + 228 * pPrev : Nat) : ℝ) := by
                  exact_mod_cast hnat_fl
                unfold S15 FP_SCALE
                rw [show ((100000 - tail : Nat) : ℝ) / 100000 * ((powDn100k tRef m : ℝ) / ((10 ^ 9 : Nat) : ℝ)) *
                    (((10000 + 228 * pPrev : Nat) : ℝ) / 10000) =
                    (((100000 - tail : Nat) : ℝ) * (powDn100k tRef m : ℝ) * ((10000 + 228 * pPrev : Nat) : ℝ)) / (1000 * ((10 ^ 15 : Nat) : ℝ)) by
                  push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith only [hR]
              have hmul_le : (((100000 - tail : Nat) : ℝ) / 100000) * ((powDn100k tRef m : ℝ) / (FP_SCALE : ℝ)) *
                    (((10000 + 228 * pPrev : Nat) : ℝ) / 10000) ≤
                  (((100000 - tail : Nat) : ℝ) / 100000) * (tRefOpt5C m) ^ m *
                    (1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left htm_le (by positivity)) h1D (by positivity)
                  (mul_nonneg (by positivity) (pow_nonneg htRefR_pos.le m))
              linarith only [hfl, hmul_le]
            exact hpb_le.trans hpb
          · simp only [rhoPb15, hpos_pb, ↓reduceIte, Nat.cast_zero, zero_div]
            exact tsum_nonneg fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]
        have hrho_max : ((max (2 * pow2Dn7 pL) rhoPb15 : Nat) : ℝ) / (S15 : ℝ) ≤
            ∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0 := by
          rcases le_total (2 * pow2Dn7 pL) rhoPb15 with hle | hle
          · rw [max_eq_right hle]; exact hrho_pb_lb
          · rw [max_eq_left hle]; exact hrho_sv_lb
        exact checkExpo_real_sound hK1L halphaL hedL hpv_pos (pow_pos hs0_pos m) hs0m_le hrho_max hexpLJ
    · -- CASE B2: Scale-B Heavy (`18 ≤ jStar < dp.jMax`)
      have hj18 : dp.nLightPrimes ≤ jStar := le_of_not_gt hLight
      refine ⟨true, false, jStar, Or.inr (Or.inr ⟨rfl, rfl, hj18, hjStar_lt⟩), ?_⟩
      intro s0_real hs0_lo hs0_hi
      dsimp only
      simp only [↓reduceIte]
      have hchiH_pos : 0 < chiHeavy1Fifo m := by
        have hv := chiHeavy1Fifo_valid hm40 hm65; unfold ValidChiNum at hv; omega
      have ht_ge := ht_le_s0 (chiHeavy1Fifo m) dp.s0HeavyFp32 s0_real hchiH_pos htRefH hs0_lo
      have hdualB : dualGaussianMassNonzero B_norm (s0_real / ((chiHeavy1Fifo m : ℝ) / 1000)) ≤
          (228 / 10000 : ℝ) * ((prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val : ℝ) :=
        (dualGaussianMassNonzero_anti B_norm hdet htRefR_pos ht_ge).trans hjStar_ok
      refine ⟨hdualB, fun T_hit hT => ?_⟩
      simp only [decide_eq_true_eq] at hokH
      rcases hokH with ⟨⟨⟨⟨⟨ht21, hK1H⟩, halphaH⟩, hedH⟩, _⟩, hexpH⟩
      have hchiH_ge1 : (1 : ℝ) ≤ (chiHeavy1Fifo m : ℝ) / 1000 := by
        have hv := chiHeavy1Fifo_valid hm40 hm65; unfold ValidChiNum at hv
        have : (1000 : ℝ) ≤ (chiHeavy1Fifo m : ℝ) := by exact_mod_cast (show 1000 ≤ chiHeavy1Fifo m by omega)
        linarith only [this]
      have hs0_pos : 0 < s0_real := by
        have h1 : 0 < s0_real / ((chiHeavy1Fifo m : ℝ) / 1000) := lt_of_lt_of_le htRefR_pos ht_ge
        exact (div_pos_iff_of_pos_right (by linarith only [hchiH_ge1])).mp h1
      have ht_le_s : tRefOpt5C m ≤ s0_real := ht_ge.trans (div_le_self hs0_pos.le hchiH_ge1)
      have hs0_hi_r : s0_real ≤ (s0HHi : ℝ) / 100000 := hs0_hi.trans (hsq_hi s0HHi dp.s0HeavyFp32 hs0HHi_ok)
      have hs0m_le : s0_real ^ m ≤ (powUp100k s0HHi m : ℝ) / (FP_SCALE : ℝ) :=
        (pow_le_pow_left₀ hs0_pos.le hs0_hi_r m).trans (powUp100k_sound s0HHi m)
      have hp18_le : (prothPrimeTable.getD 18 ⟨1, 6, 3⟩).val ≤ (prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val := by
        have hall : ∀ i : Fin 144, 18 ≤ i.val → (prothPrimeTable.getD 18 ⟨1, 6, 3⟩).val ≤ (prothPrimeTable.getD i.val ⟨1, 6, 3⟩).val := by
          decide
        have hj144 : jStar < 144 := lt_of_lt_of_le hjStar_lt hjMax_le144
        have hj18' : 18 ≤ jStar := hnL18 ▸ hj18
        exact hall ⟨jStar, hj144⟩ hj18'
      have hp18_pos : 0 < (prothPrimeTable.getD 18 ⟨1, 6, 3⟩).val := by decide
      have hpv_pos : 0 < (prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val := lt_of_lt_of_le hp18_pos hp18_le
      have hrat := prothPrime_ratio_le ⟨jStar - 1, by omega⟩
      simp only [show jStar - 1 + 1 = jStar by omega] at hrat
      have hD_gt := hjStar_min (jStar - 1) (by omega)
      have hT_pos : 0 < T_hit := lt_of_lt_of_le (by norm_num) hT
      obtain ⟨hu1, htub⟩ := htail_bound T_hit hT
      have hpb := rhoG_ge_of_poisson_tail hm_pos B_norm hdet1 htRefR_pos ht_le_s hT_pos hu1 htub
      -- Lower bound `rhoG / pv` by `rhoHP24 / 10^24`!
      set p18 := (prothPrimeTable.getD 18 ⟨1, 6, 3⟩).val
      set pv := (prothPrimeTable.getD jStar ⟨1, 6, 3⟩).val
      set pPrev := (prothPrimeTable.getD (jStar - 1) ⟨1, 6, 3⟩).val
      set t1_24 := ((100000 - tail) * powDn100k tRef m * 228 * 100000 * 10 ^ 6) / 201627
      set t2_24 := (10 ^ 24 + p18 - 1) / p18
      have hrhoOverP_ge : ((t1_24 - t2_24 : Nat) : ℝ) / ((10 ^ 24 : Nat) : ℝ) ≤
          (∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0) /
            (pv : ℝ) := by
        have htm_le : (powDn100k tRef m : ℝ) / (FP_SCALE : ℝ) ≤ (tRefOpt5C m) ^ m := by
          rw [htRef_eq]; exact powDn100k_sound tRef m
        have homT : 1 - (tail : ℝ) / 100000 = ((100000 - tail : Nat) : ℝ) / 100000 := by
          rw [Nat.cast_sub htail_lt.le]; push_cast; ring
        have h1_le : (t1_24 : ℝ) / ((10 ^ 24 : Nat) : ℝ) ≤
            (1 - (tail : ℝ) / 100000) * (tRefOpt5C m) ^ m * ((1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) / (pv : ℝ)) := by
          have hratR : (100000 : ℝ) / 201627 ≤ (pPrev : ℝ) / (pv : ℝ) := by
            have hR : (pv : ℝ) * 100000 ≤ (pPrev : ℝ) * 201627 := by exact_mod_cast hrat
            rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hpv_pos)]; linarith only [hR]
          have hDp : (228 / 10000 : ℝ) * ((100000 : ℝ) / 201627) ≤ (1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) / (pv : ℝ) := by
            have h1 : (228 / 10000 : ℝ) * (pPrev : ℝ) ≤ 1 + dualGaussianMassNonzero B_norm (tRefOpt5C m) := by linarith only [hD_gt]
            calc (228 / 10000 : ℝ) * ((100000 : ℝ) / 201627)
                ≤ (228 / 10000 : ℝ) * ((pPrev : ℝ) / (pv : ℝ)) := mul_le_mul_of_nonneg_left hratR (by norm_num)
              _ = ((228 / 10000 : ℝ) * (pPrev : ℝ)) / (pv : ℝ) := by ring
              _ ≤ (1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) / (pv : ℝ) :=
                  div_le_div_of_nonneg_right h1 (by exact_mod_cast hpv_pos.le)
          have hfl : (t1_24 : ℝ) / ((10 ^ 24 : Nat) : ℝ) ≤
              (((100000 - tail : Nat) : ℝ) / 100000) * ((powDn100k tRef m : ℝ) / (FP_SCALE : ℝ)) *
                ((228 / 10000 : ℝ) * ((100000 : ℝ) / 201627)) := by
            have hnat_fl : 201627 * t1_24 ≤ (100000 - tail) * powDn100k tRef m * 228 * 100000 * 10 ^ 6 := by
              dsimp only [t1_24]; omega
            have hR : (201627 : ℝ) * (t1_24 : ℝ) ≤
                ((100000 - tail : Nat) : ℝ) * (powDn100k tRef m : ℝ) * 228 * 100000 * 10 ^ 6 := by exact_mod_cast hnat_fl
            unfold FP_SCALE
            rw [show ((100000 - tail : Nat) : ℝ) / 100000 * ((powDn100k tRef m : ℝ) / ((10 ^ 9 : Nat) : ℝ)) *
                (228 / 10000 * (100000 / 201627)) =
                (((100000 - tail : Nat) : ℝ) * (powDn100k tRef m : ℝ) * 228 * 100000 * 10 ^ 6) /
                  (201627 * ((10 ^ 24 : Nat) : ℝ)) by push_cast; ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hR]
          rw [homT]
          exact hfl.trans (mul_le_mul (mul_le_mul_of_nonneg_left htm_le (by positivity)) hDp (by positivity) (by positivity))
        have h2_ge : (1 : ℝ) / (pv : ℝ) ≤ (t2_24 : ℝ) / ((10 ^ 24 : Nat) : ℝ) := by
          have h1 : (1 : ℝ) / (pv : ℝ) ≤ (1 : ℝ) / (p18 : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast hp18_pos) (by exact_mod_cast hp18_le)
          have hceil : 10 ^ 24 ≤ p18 * t2_24 := by
            dsimp only [t2_24]; have := Nat.div_add_mod (10 ^ 24 + p18 - 1) p18
            have := Nat.mod_lt (10 ^ 24 + p18 - 1) hp18_pos; omega
          have hR : ((10 ^ 24 : Nat) : ℝ) ≤ (p18 : ℝ) * (t2_24 : ℝ) := by exact_mod_cast hceil
          exact h1.trans (by rw [div_le_div_iff₀ (by exact_mod_cast hp18_pos) (by positivity)]; linarith only [hR])
        have hdiv_pb := div_le_div_of_nonneg_right hpb (by exact_mod_cast hpv_pos.le : (0 : ℝ) ≤ (pv : ℝ))
        rw [Nat.cast_sub ht21.le, sub_div]
        have hrew : ((1 - (tail : ℝ) / 100000) * (tRefOpt5C m) ^ m * (1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) - 1) / (pv : ℝ) =
            (1 - (tail : ℝ) / 100000) * (tRefOpt5C m) ^ m * ((1 + dualGaussianMassNonzero B_norm (tRefOpt5C m)) / (pv : ℝ)) - 1 / (pv : ℝ) := by ring
        rw [hrew] at hdiv_pb
        linarith only [h1_le, h2_ge, hdiv_pb]
      have hN_eq : opt5CN1Total m true false jStar = dp.n1Heavy := rfl
      rw [hN_eq]
      have hres := checkHeavyExpo_real_sound (a1 := (towerLevelDesc m true 1).a) (N := dp.n1Heavy)
        (rhoHP24 := t1_24 - t2_24) (s0mUp := powUp100k s0HHi m)
        hK1H halphaH hedH (pow_pos hs0_pos m) hs0m_le hrhoOverP_ge
        (by
          have heq : (if t2_24 < t1_24 then t1_24 - t2_24 else 0) = t1_24 - t2_24 := ite_eq_left ht21
          rw [heq] at hexpH; exact hexpH)
      have hdiv_eq : (∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0) /
          (pv : ℝ) / s0_real ^ m =
          (∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0_real (B_norm.mulVec (liftZ z)) else 0) /
          (s0_real ^ m * (pv : ℝ)) := by rw [div_div, mul_comm]
      simpa only [hdiv_eq] using hres

end Submission.Tower
