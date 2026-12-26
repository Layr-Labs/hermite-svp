import Submission.Bkz.BkzChernoff
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Gaussian `θ₃` Enumeration Tree Node-Count Bound

Proves the elementary 1D Gaussian sum bound via Mathlib's `integral_gaussian`:
  `∑ z ∈ S, exp(-π a (z - c)²) ≤ 1 + 1 / √a`
for any `a > 0`, `c : ℝ`, and finite `S : Finset ℤ`.

Then applies it inductively over levels `u = m - 1 .. 0` to bound the number of
integer vectors `(c_0, ..., c_{m-1})` whose projected squared norm is at most `R`
on any LLL-reduced block with `‖b*_{pos+u}‖² ≥ α^(-u) ‖b*_{pos}‖²`.
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open MeasureTheory Real

/-- 1D unimodal Gaussian sum bound: for any `a > 0`, `c : ℝ`, and finite `S : Finset ℤ`,
`∑ z ∈ S, exp (-π * a * (z - c)²) ≤ 1 + 1 / √a`. -/
theorem finset_sum_exp_neg_pi_mul_sq_le {a : ℝ} (ha : 0 < a) (c : ℝ) (S : Finset ℤ) :
    ∑ z ∈ S, Real.exp (-Real.pi * a * ((z : ℝ) - c) ^ 2) ≤ 1 + 1 / Real.sqrt a := by
  let f : ℝ → ℝ := fun t => Real.exp (-Real.pi * a * (t - c) ^ 2)
  have hf_nn : ∀ t, 0 ≤ f t := fun t => (Real.exp_pos _).le
  have hf_le1 : ∀ t, f t ≤ 1 := fun t => by
    dsimp only [f]
    rw [Real.exp_le_one_iff]
    have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    nlinarith [sq_nonneg (t - c)]
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-(Real.pi * a) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)
    have h2 := h1.comp_sub_right c
    refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [f, Function.comp]
    congr 1; ring
  have hint_eq : ∫ t : ℝ, f t = 1 / Real.sqrt a := by
    have hsub : ∫ t : ℝ, f t = ∫ x : ℝ, Real.exp (-(Real.pi * a) * x ^ 2) := by
      rw [← integral_sub_right_eq_self (fun x => Real.exp (-(Real.pi * a) * x ^ 2)) c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [f]; congr 1; ring
    rw [hsub, integral_gaussian (Real.pi * a)]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
        div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
  let z0 : ℤ := ⌊c⌋
  have hz0_le : (z0 : ℝ) ≤ c := Int.floor_le c
  have hz0_gt : c < (z0 : ℝ) + 1 := Int.lt_floor_add_one c
  have hle_int : ∀ (a b : ℝ) (M : ℝ), a ≤ b → (∀ t ∈ Set.Icc a b, M ≤ f t) →
      M * (b - a) ≤ ∫ t in Set.Ioc a b, f t := by
    intro a b M hab hM
    have hconst : ∫ _t in Set.Ioc a b, M = M * (b - a) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn measurableSet_Ioc ?_
    intro t ht
    exact hM t ⟨ht.1.le, ht.2⟩
  have hlt_bound : ∀ z : ℤ, z < z0 → f z ≤ ∫ t in Set.Ioc (z : ℝ) ((z : ℝ) + 1), f t := by
    intro z hz
    have hz1 : (z : ℝ) + 1 ≤ c := by
      have : z + 1 ≤ z0 := by omega
      have : ((z + 1 : ℤ) : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have h1 := hle_int (z : ℝ) ((z : ℝ) + 1) (f z) (by linarith) fun t ht => by
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      have hsq : (t - c) ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by nlinarith [ht.1, ht.2]
      have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha
      nlinarith
    linarith
  have hgt_bound : ∀ z : ℤ, z0 + 1 < z → f z ≤ ∫ t in Set.Ioc ((z : ℝ) - 1) (z : ℝ), f t := by
    intro z hz
    have hz1 : c ≤ (z : ℝ) - 1 := by
      have : z0 + 1 ≤ z - 1 := by omega
      have : ((z0 + 1 : ℤ) : ℝ) ≤ ((z - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have h1 := hle_int ((z : ℝ) - 1) (z : ℝ) (f z) (by linarith) fun t ht => by
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      have hsq : (t - c) ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by nlinarith [ht.1, ht.2]
      have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha
      nlinarith
    linarith
  have hmid_bound : min (f (z0 : ℝ)) (f ((z0 : ℝ) + 1)) ≤ ∫ t in Set.Ioc (z0 : ℝ) ((z0 : ℝ) + 1), f t := by
    have hsplit : Set.Ioc (z0 : ℝ) ((z0 : ℝ) + 1) = Set.Ioc (z0 : ℝ) c ∪ Set.Ioc c ((z0 : ℝ) + 1) :=
      (Set.Ioc_union_Ioc_eq_Ioc hz0_le hz0_gt.le).symm
    have hdisj : Disjoint (Set.Ioc (z0 : ℝ) c) (Set.Ioc c ((z0 : ℝ) + 1)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn]
    have hL : f z0 * (c - (z0 : ℝ)) ≤ ∫ t in Set.Ioc (z0 : ℝ) c, f t :=
      hle_int (z0 : ℝ) c (f z0) hz0_le fun t ht => by
        dsimp only [f]; apply Real.exp_le_exp.mpr
        have hsq : (t - c) ^ 2 ≤ ((z0 : ℝ) - c) ^ 2 := by nlinarith [ht.1, ht.2]
        have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha
        nlinarith
    have hR : f ((z0 : ℝ) + 1) * ((z0 : ℝ) + 1 - c) ≤ ∫ t in Set.Ioc c ((z0 : ℝ) + 1), f t :=
      hle_int c ((z0 : ℝ) + 1) (f ((z0 : ℝ) + 1)) hz0_gt.le fun t ht => by
        dsimp only [f]; apply Real.exp_le_exp.mpr
        have hsq : (t - c) ^ 2 ≤ (((z0 : ℝ) + 1) - c) ^ 2 := by nlinarith [ht.1, ht.2]
        have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha
        nlinarith
    have hmin1 : min (f z0) (f ((z0 : ℝ) + 1)) ≤ f z0 := min_le_left _ _
    have hmin2 : min (f z0) (f ((z0 : ℝ) + 1)) ≤ f ((z0 : ℝ) + 1) := min_le_right _ _
    have hcomb : min (f z0) (f ((z0 : ℝ) + 1)) ≤
        f z0 * (c - (z0 : ℝ)) + f ((z0 : ℝ) + 1) * ((z0 : ℝ) + 1 - c) := by
      have : min (f z0) (f ((z0 : ℝ) + 1)) * ((c - (z0 : ℝ)) + ((z0 : ℝ) + 1 - c)) =
          min (f z0) (f ((z0 : ℝ) + 1)) := by ring
      nlinarith
    linarith
  let S_lt := S.filter (fun z => z < z0)
  let S_gt := S.filter (fun z => z0 + 1 < z)
  let S_mid := S.filter (fun z => z = z0 ∨ z = z0 + 1)
  have hS_sum : ∑ z ∈ S, f z = (∑ z ∈ S_lt, f z) + (∑ z ∈ S_mid, f z) + (∑ z ∈ S_gt, f z) := by
    have h1 : S = (S_lt ∪ S_mid) ∪ S_gt := by
      ext z; simp only [S_lt, S_mid, S_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz; by_cases h1 : z < z0
        · exact Or.inl (Or.inl ⟨hz, h1⟩)
        · by_cases h2 : z0 + 1 < z
          · exact Or.inr ⟨hz, h2⟩
          · exact Or.inl (Or.inr ⟨hz, by omega⟩)
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint S_lt S_mid := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S_lt, S_mid, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (S_lt ∪ S_mid) S_gt := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [S_lt, S_mid, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hmid_sum : ∑ z ∈ S_mid, f z ≤ 1 + ∫ t in Set.Ioc (z0 : ℝ) ((z0 : ℝ) + 1), f t := by
    have hsub : S_mid ⊆ {z0, z0 + 1} := by
      intro z hz; simp only [S_mid, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      exact hz.2
    have hle : ∑ z ∈ S_mid, f z ≤ ∑ z ∈ ({z0, z0 + 1} : Finset ℤ), f z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf_nn z
    have hne : z0 ≠ z0 + 1 := by omega
    rw [Finset.sum_pair hne] at hle
    have hcast : ((z0 + 1 : ℤ) : ℝ) = (z0 : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at hle
    have hmax : max (f (z0 : ℝ)) (f ((z0 : ℝ) + 1)) ≤ 1 := max_le (hf_le1 _) (hf_le1 _)
    have hadd : f (z0 : ℝ) + f ((z0 : ℝ) + 1) =
        max (f (z0 : ℝ)) (f ((z0 : ℝ) + 1)) + min (f (z0 : ℝ)) (f ((z0 : ℝ) + 1)) := by
      rcases le_total (f (z0 : ℝ)) (f ((z0 : ℝ) + 1)) with h | h
      · rw [max_eq_right h, min_eq_left h, add_comm]
      · rw [max_eq_left h, min_eq_right h]
    linarith
  let I : Finset ℤ := S_lt ∪ ({z0} ∪ S_gt.image (fun z => z - 1))
  have hd_lt_z0 : Disjoint S_lt {z0} := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [S_lt, Finset.mem_filter, Finset.mem_singleton] at h1 h2; omega
  have hd_z0_gt : Disjoint ({z0} : Finset ℤ) (S_gt.image (fun z => z - 1)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [S_gt, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨w, ⟨_, hw⟩, rfl⟩; omega
  have hd_lt_gt : Disjoint S_lt (S_gt.image (fun z => z - 1)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_image] at h1 h2
    rcases h2 with ⟨w, ⟨_, hw⟩, rfl⟩; omega
  have hsum_ints :
      (∑ z ∈ S_lt, ∫ t in Set.Ioc (z : ℝ) ((z : ℝ) + 1), f t) +
      (∫ t in Set.Ioc (z0 : ℝ) ((z0 : ℝ) + 1), f t) +
      (∑ z ∈ S_gt, ∫ t in Set.Ioc ((z : ℝ) - 1) (z : ℝ), f t) =
      ∑ k ∈ I, ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), f t := by
    have hgt_img : ∑ z ∈ S_gt, ∫ t in Set.Ioc ((z : ℝ) - 1) (z : ℝ), f t =
        ∑ k ∈ S_gt.image (fun z : ℤ => z - 1), ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), f t := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ((z - 1 : ℤ) : ℝ) = (z : ℝ) - 1 := by push_cast; rfl
      rw [h1, sub_add_cancel]
    rw [hgt_img]
    have hd_all : Disjoint S_lt ({z0} ∪ S_gt.image (fun z => z - 1)) :=
      Finset.disjoint_union_right.mpr ⟨hd_lt_z0, hd_lt_gt⟩
    dsimp only [I]
    rw [Finset.sum_union hd_all, Finset.sum_union hd_z0_gt, Finset.sum_singleton]
    ring
  have hdisj_Ioc : (I : Set ℤ).PairwiseDisjoint (fun k : ℤ => Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (by
        have : a + 1 ≤ b := by omega
        have : ((a + 1 : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
        push_cast at this; linarith)
    · exact (Set.Ioc_disjoint_Ioc_of_le (by
        have : b + 1 ≤ a := by omega
        have : ((b + 1 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
        push_cast at this; linarith)).symm
  have hI_le : ∑ k ∈ I, ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), f t ≤ ∫ t : ℝ, f t := by
    rw [← integral_biUnion_finset I (fun k _ => measurableSet_Ioc) hdisj_Ioc
          (fun k _ => hf_int.integrableOn)]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  have hlt_sum : ∑ z ∈ S_lt, f z ≤ ∑ z ∈ S_lt, ∫ t in Set.Ioc (z : ℝ) ((z : ℝ) + 1), f t :=
    Finset.sum_le_sum fun z hz => hlt_bound z (Finset.mem_filter.mp hz).2
  have hgt_sum : ∑ z ∈ S_gt, f z ≤ ∑ z ∈ S_gt, ∫ t in Set.Ioc ((z : ℝ) - 1) (z : ℝ), f t :=
    Finset.sum_le_sum fun z hz => hgt_bound z (Finset.mem_filter.mp hz).2
  change ∑ z ∈ S, f z ≤ 1 + 1 / Real.sqrt a
  linarith [hS_sum, hlt_sum, hmid_sum, hgt_sum, hsum_ints, hI_le, hint_eq]

/-- Inductive `m`-level Gaussian `θ₃` cardinality bound. -/
theorem theta3_enum_card_bound {m : Nat} (d : Fin m → ℝ) (hd : ∀ u, 0 < d u)
    (mu : Fin m → Fin m → ℝ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (T : Finset (Fin m → ℤ))
    (hT : ∀ c ∈ T,
      ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u ≤ R) :
    (T.card : ℝ) ≤ Real.exp (Real.pi * s ^ 2) * ∏ u : Fin m, (1 + Real.sqrt (R / d u) / s) := by
  have h1 : (T.card : ℝ) ≤ Real.exp (Real.pi * s ^ 2) *
      ∑ c ∈ T, Real.exp (-Real.pi * s ^ 2 / R *
        ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u) := by
    rw [Finset.mul_sum]
    have hcard : (T.card : ℝ) = ∑ _c ∈ T, (1 : ℝ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← Real.exp_add]
    have hQ := hT c hc
    have hexp_nn : 0 ≤ Real.pi * s ^ 2 +
        -Real.pi * s ^ 2 / R *
          ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u := by
      have hcoef : 0 < Real.pi * s ^ 2 / R := by positivity
      have : Real.pi * s ^ 2 / R *
          ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u ≤
          Real.pi * s ^ 2 / R * R := mul_le_mul_of_nonneg_left hQ hcoef.le
      rw [div_mul_cancel₀ _ hR.ne'] at this
      have hneg : -Real.pi * s ^ 2 / R = -(Real.pi * s ^ 2 / R) := by ring
      rw [hneg]; linarith
    exact Real.one_le_exp hexp_nn
  suffices hsum : ∀ (n : Nat) (dn : Fin n → ℝ) (_ : ∀ u, 0 < dn u)
      (mun : Fin n → Fin n → ℝ) (Tn : Finset (Fin n → ℤ)),
      ∑ c ∈ Tn, ∏ u : Fin n,
        Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
          ((c u : ℝ) + ∑ j : Fin n, if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) ≤
      ∏ u : Fin n, (1 + Real.sqrt (R / dn u) / s) by
    have hprod_eq : ∀ c : Fin m → ℤ,
        Real.exp (-Real.pi * s ^ 2 / R *
          ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u) =
        ∏ u : Fin m, Real.exp (-Real.pi * (s ^ 2 * d u / R) *
          ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2) := by
      intro c
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun u _ => by congr 1; ring
    simp_rw [hprod_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum m d hd mu T) (Real.exp_pos _).le)
  intro n
  induction n with
  | zero =>
    intro dn _ mun Tn
    simp only [Fin.prod_univ_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : Tn.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a _ b _
      funext i; exact i.elim0
    exact_mod_cast hcard
  | succ n ih =>
    intro dn hdn mun Tn
    let tail : (Fin (n + 1) → ℤ) → (Fin n → ℤ) := fun c i => c i.succ
    let Ttail : Finset (Fin n → ℤ) := Tn.image tail
    let d' : Fin n → ℝ := fun i => dn i.succ
    let mu' : Fin n → Fin n → ℝ := fun j i => mun j.succ i.succ
    have hgroup : ∑ c ∈ Tn, ∏ u : Fin (n + 1),
        Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
          ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) =
      ∑ t ∈ Ttail, ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
        Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
          ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem tail hc)]
    rw [hgroup]
    have hstep : ∀ t ∈ Ttail,
        ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
          Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
            ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) ≤
        (1 + Real.sqrt (R / dn 0) / s) *
          ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
            ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
      intro t _
      let c0_shift : ℝ := -∑ j : Fin n, (t j : ℝ) * mun j.succ 0
      have hfactor : ∀ c ∈ Tn.filter (fun c => tail c = t),
          ∏ u : Fin (n + 1), Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
            ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) =
          Real.exp (-Real.pi * (s ^ 2 * dn 0 / R) * ((c 0 : ℝ) - c0_shift) ^ 2) *
          ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
            ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
        intro c hc
        have hct : tail c = t := (Finset.mem_filter.mp hc).2
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine congrArg Real.exp ?_
          have h0sum : ∑ j : Fin (n + 1), (if (0 : Fin (n + 1)).val < j.val then (c j : ℝ) * mun j 0 else 0) =
              ∑ j : Fin n, (t j : ℝ) * mun j.succ 0 := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpos : 0 < j.succ.val := Nat.succ_pos j.val
            have htj : c j.succ = t j := congrFun hct j
            simp [hpos, htj]
          rw [h0sum]; dsimp only [c0_shift]; ring
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hti : c i.succ = t i := congrFun hct i
          have hisum : ∑ j : Fin (n + 1), (if i.succ.val < j.val then (c j : ℝ) * mun j i.succ else 0) =
              ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0 := by
            rw [Fin.sum_univ_succ]
            have h0 : ¬ i.succ.val < (0 : Fin (n + 1)).val := by simp
            simp only [h0, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have htj : c j.succ = t j := congrFun hct j
            simp [Fin.val_succ, Nat.succ_lt_succ_iff, htj, mu']
          rw [hti, hisum]
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
      have hprod_nn : 0 ≤ ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
          ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      let S0 : Finset ℤ := (Tn.filter (fun c => tail c = t)).image (fun c => c 0)
      have hinj : Set.InjOn (fun c : Fin (n + 1) → ℤ => c 0) (Tn.filter (fun c => tail c = t)) := by
        intro c1 hc1 c2 hc2 heq
        have ht1 : tail c1 = t := (Finset.mem_filter.mp hc1).2
        have ht2 : tail c2 = t := (Finset.mem_filter.mp hc2).2
        funext u
        refine Fin.cases heq (fun i => ?_) u
        have h1 := congrFun ht1 i
        have h2 := congrFun ht2 i
        dsimp only [tail] at h1 h2; linarith
      rw [← Finset.sum_image (f := fun z : ℤ => Real.exp (-Real.pi * (s ^ 2 * dn 0 / R) * ((z : ℝ) - c0_shift) ^ 2)) hinj]
      have ha_pos : 0 < s ^ 2 * dn 0 / R := div_pos (mul_pos (sq_pos_of_pos hs) (hdn 0)) hR
      have h1d := finset_sum_exp_neg_pi_mul_sq_le ha_pos c0_shift S0
      have hsqrt_eq : 1 / Real.sqrt (s ^ 2 * dn 0 / R) = Real.sqrt (R / dn 0) / s := by
        have h1 : Real.sqrt (s ^ 2 * dn 0 / R) = s * Real.sqrt (dn 0 / R) := by
          rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
        rw [h1, Real.sqrt_div (hdn 0).le, Real.sqrt_div hR.le]
        have hsd : 0 < Real.sqrt (dn 0) := Real.sqrt_pos.mpr (hdn 0)
        have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
        field_simp [hs.ne', hsd.ne', hsR.ne']
      linarith
    calc ∑ t ∈ Ttail, ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
            Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
              ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2)
        ≤ ∑ t ∈ Ttail, (1 + Real.sqrt (R / dn 0) / s) *
            ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
              ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = (1 + Real.sqrt (R / dn 0) / s) *
            ∑ t ∈ Ttail, ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
              ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 + Real.sqrt (R / dn 0) / s) * ∏ i : Fin n, (1 + Real.sqrt (R / d' i) / s) :=
          mul_le_mul_of_nonneg_left (ih d' (fun i => hdn i.succ) mu' Ttail) (by positivity)
      _ = ∏ u : Fin (n + 1), (1 + Real.sqrt (R / dn u) / s) := by
          rw [Fin.prod_univ_succ]


/-- Positivity of Jacobi theta `θ₃(a) > 0` for `a > 0`. -/
theorem theta3_pos {a : ℝ} (ha : 0 < a) : 0 < HermiteSVP.Bkz.Chernoff.theta3 a := by
  rw [HermiteSVP.Bkz.Chernoff.theta3_eq_one_add_two_pos ha]
  have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  linarith

/-- Monotonicity: `θ₃` is antitone on `(0, ∞)`. -/
theorem theta3_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HermiteSVP.Bkz.Chernoff.theta3 b ≤ HermiteSVP.Bkz.Chernoff.theta3 a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [HermiteSVP.Bkz.Chernoff.theta3_eq_one_add_two_pos ha,
      HermiteSVP.Bkz.Chernoff.theta3_eq_one_add_two_pos hb]
  have summable_pos : ∀ {c : ℝ}, 0 < c →
      Summable (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro c hc
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : n ≤ (n + 1) * (n + 1) := by nlinarith
      exact_mod_cast (by simpa [pow_two] using this)
    nlinarith
  have hsum_a : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := summable_pos ha
  have hsum_b : Summable (fun n : ℕ => Real.exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2)) := summable_pos hb
  have hle : ∑' n : ℕ, Real.exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    hsum_b.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])) hsum_a
  linarith

/-- Exact Jacobi-theta Poisson summation enumeration cardinality bound:
`|T| ≤ exp(π s²) * ∏ u, θ₃(π s² d_u / R)` for any `s > 0`. -/
theorem theta3_enum_card_bound_exact {m : Nat} (d : Fin m → ℝ) (hd : ∀ u, 0 < d u)
    (mu : Fin m → Fin m → ℝ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (T : Finset (Fin m → ℤ))
    (hT : ∀ c ∈ T,
      ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u ≤ R) :
    (T.card : ℝ) ≤ Real.exp (Real.pi * s ^ 2) *
      ∏ u : Fin m, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * d u / R) := by
  have h1 : (T.card : ℝ) ≤ Real.exp (Real.pi * s ^ 2) *
      ∑ c ∈ T, Real.exp (-Real.pi * s ^ 2 / R *
        ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u) := by
    rw [Finset.mul_sum]
    have hcard : (T.card : ℝ) = ∑ _c ∈ T, (1 : ℝ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← Real.exp_add]
    have hsum_le := hT c hc
    have harg : 0 ≤ Real.pi * s ^ 2 + -Real.pi * s ^ 2 / R *
        ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u := by
      have hcoef : 0 < Real.pi * s ^ 2 / R := div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hs)) hR
      have hmul := mul_le_mul_of_nonneg_left hsum_le hcoef.le
      have hRmul : Real.pi * s ^ 2 / R * R = Real.pi * s ^ 2 := div_mul_cancel₀ _ hR.ne'
      have hrew : -Real.pi * s ^ 2 / R *
          ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u =
          -(Real.pi * s ^ 2 / R *
          ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u) := by ring
      linarith
    exact Real.one_le_exp harg
  have hsum_eq :
      ∑ c ∈ T, Real.exp (-Real.pi * s ^ 2 / R *
        ∑ u : Fin m, ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2 * d u) =
      ∑ c ∈ T, ∏ u : Fin m, Real.exp (-Real.pi * (s ^ 2 * d u / R) *
        ((c u : ℝ) + ∑ j : Fin m, if u.val < j.val then (c j : ℝ) * mu j u else 0) ^ 2) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun u _ => ?_
    congr 1; ring
  suffices hind : ∀ (n : Nat) (dn : Fin n → ℝ), (∀ u, 0 < dn u) →
      ∀ (mun : Fin n → Fin n → ℝ) (Tn : Finset (Fin n → ℤ)),
      ∑ c ∈ Tn, ∏ u : Fin n, Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
        ((c u : ℝ) + ∑ j : Fin n, if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) ≤
      ∏ u : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn u / R) by
    have h2 := hind m d hd mu T
    rw [hsum_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  intro n
  induction n with
  | zero =>
    intro _ _ _ Tn
    simp only [Fin.prod_univ_zero]
    have hcard : Tn.card ≤ 1 := by
      have : Fintype.card (Fin 0 → ℤ) = 1 := by simp
      exact (Finset.card_le_univ Tn).trans_eq this
    simpa using (show (Tn.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  | succ n ih =>
    intro dn hdn mun Tn
    let tail : (Fin (n + 1) → ℤ) → (Fin n → ℤ) := fun c i => c i.succ
    let Ttail : Finset (Fin n → ℤ) := Tn.image tail
    let d' : Fin n → ℝ := fun i => dn i.succ
    let mu' : Fin n → Fin n → ℝ := fun j i => mun j.succ i.succ
    have hgroup :
      ∑ c ∈ Tn, ∏ u : Fin (n + 1),
        Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
          ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) =
      ∑ t ∈ Ttail, ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
        Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
          ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem tail hc)]
    rw [hgroup]
    have hstep : ∀ t ∈ Ttail,
        ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
          Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
            ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) ≤
        HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn 0 / R) *
          ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
            ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
      intro t _
      let sh : ℝ := ∑ j : Fin n, (t j : ℝ) * mun j.succ 0
      have hfactor : ∀ c ∈ Tn.filter (fun c => tail c = t),
          ∏ u : Fin (n + 1), Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
            ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2) =
          Real.exp (-(Real.pi * s ^ 2 * dn 0 / R) * ((c 0 : ℝ) + sh) ^ 2) *
          ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
            ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
        intro c hc
        have hct : tail c = t := (Finset.mem_filter.mp hc).2
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine congrArg Real.exp ?_
          have h0sum : ∑ j : Fin (n + 1), (if (0 : Fin (n + 1)).val < j.val then (c j : ℝ) * mun j 0 else 0) =
              ∑ j : Fin n, (t j : ℝ) * mun j.succ 0 := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpos : 0 < j.succ.val := Nat.succ_pos j.val
            have htj : c j.succ = t j := congrFun hct j
            simp [hpos, htj]
          rw [h0sum]; dsimp only [sh]; ring
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hti : c i.succ = t i := congrFun hct i
          have hisum : ∑ j : Fin (n + 1), (if i.succ.val < j.val then (c j : ℝ) * mun j i.succ else 0) =
              ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0 := by
            rw [Fin.sum_univ_succ]
            have h0 : ¬ i.succ.val < (0 : Fin (n + 1)).val := by simp
            simp only [h0, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have htj : c j.succ = t j := congrFun hct j
            simp [Fin.val_succ, Nat.succ_lt_succ_iff, htj, mu']
          rw [hti, hisum]
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
      have hprod_nn : 0 ≤ ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
          ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      let S0 : Finset ℤ := (Tn.filter (fun c => tail c = t)).image (fun c => c 0)
      have hinj : Set.InjOn (fun c : Fin (n + 1) → ℤ => c 0) (Tn.filter (fun c => tail c = t)) := by
        intro c1 hc1 c2 hc2 heq
        have ht1 : tail c1 = t := (Finset.mem_filter.mp hc1).2
        have ht2 : tail c2 = t := (Finset.mem_filter.mp hc2).2
        funext u
        refine Fin.cases heq (fun i => ?_) u
        have h1 := congrFun ht1 i
        have h2 := congrFun ht2 i
        dsimp only [tail] at h1 h2; linarith
      rw [← Finset.sum_image (f := fun z : ℤ => Real.exp (-(Real.pi * s ^ 2 * dn 0 / R) * ((z : ℝ) + sh) ^ 2)) hinj]
      have ha_pos : 0 < Real.pi * s ^ 2 * dn 0 / R :=
        div_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hs)) (hdn 0)) hR
      exact HermiteSVP.Bkz.Chernoff.finset_sum_exp_neg_sq_le_theta3 ha_pos sh S0
    calc ∑ t ∈ Ttail, ∑ c ∈ Tn.filter (fun c => tail c = t), ∏ u : Fin (n + 1),
            Real.exp (-Real.pi * (s ^ 2 * dn u / R) *
              ((c u : ℝ) + ∑ j : Fin (n + 1), if u.val < j.val then (c j : ℝ) * mun j u else 0) ^ 2)
        ≤ ∑ t ∈ Ttail, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn 0 / R) *
            ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
              ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn 0 / R) *
            ∑ t ∈ Ttail, ∏ i : Fin n, Real.exp (-Real.pi * (s ^ 2 * d' i / R) *
              ((t i : ℝ) + ∑ j : Fin n, if i.val < j.val then (t j : ℝ) * mu' j i else 0) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn 0 / R) *
            ∏ i : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * d' i / R) := by
          have ha0 : 0 < Real.pi * s ^ 2 * dn 0 / R :=
            div_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hs)) (hdn 0)) hR
          exact mul_le_mul_of_nonneg_left (ih d' (fun i => hdn i.succ) mu' Ttail) (theta3_pos ha0).le
      _ = ∏ u : Fin (n + 1), HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * s ^ 2 * dn u / R) := by
          rw [Fin.prod_univ_succ]

end HermiteSVP.FPBkz
