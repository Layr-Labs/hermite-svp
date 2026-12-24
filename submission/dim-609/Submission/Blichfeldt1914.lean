import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# Blichfeldt's 1914 Upper Bound on Hermite's Constant (Real Full-Rank Lattices)

For every `k ≥ 1` and every real matrix `B : Matrix (Fin k) (Fin k) ℝ` with `B.det ≠ 0`,
there exists a nonzero integer vector `c : Fin k → ℤ` such that the lattice vector
`v = B.mulVec (fun i => (c i : ℝ))` satisfies
```
  ‖v‖² ≤ (2 / π) * Γ(k / 2 + 2) ^ (2 / k) * |B.det| ^ (2 / k).
```
Applying this to projected sublattices yields certified Hermite bounds for every
dimension `k ≥ 1` (e.g., `√γ_8 ≤ 1.4516`, `√γ_16 ≤ 1.7759`, `√γ_32 ≤ 2.2733`,
`√γ_40 ≤ 2.4811`, `√γ_64 ≤ 3.0137`).
-/

namespace HermiteSVP.Blichfeldt

open MeasureTheory MeasureTheory.Measure ENNReal Real Set Filter Module
open scoped Pointwise BigOperators

/-- Elementary layer-cake integral of the Blichfeldt bump `max(0, 1 - ‖y‖² / R²)`
over `EuclideanSpace ℝ (Fin k)`. -/
private theorem lintegral_blichfeldt_bump {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2)) =
      ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun y => max 0 (1 - ‖y‖ ^ 2 / R ^ 2)
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun y => le_max_left 0 _
  have hf_cont : Continuous f := by fun_prop
  have hf_mble : AEMeasurable f volume := hf_cont.aemeasurable
  rw [lintegral_eq_lintegral_meas_le volume hf_nn hf_mble]
  have hmeas : ∀ t : ℝ, 0 < t →
      volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
        if t ≤ 1 then
          ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)))
        else 0 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (R * √(1 - t)) := by
        ext a
        simp only [mem_ofPred_eq, f, Metric.mem_closedBall, dist_zero_right, le_max_iff,
          not_le.mpr ht, false_or]
        have hr_nn : 0 ≤ R * √(1 - t) := by positivity
        constructor
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ R ^ 2 * (1 - t) := by
            have := (div_le_iff₀ (sq_pos_of_pos hR)).mp (by linarith : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t)
            linarith
          have hsq : (R * √(1 - t)) ^ 2 = R ^ 2 * (1 - t) := by
            rw [mul_pow, sq_sqrt (by linarith)]
          nlinarith [norm_nonneg a]
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ (R * √(1 - t)) ^ 2 := by nlinarith [norm_nonneg a]
          rw [mul_pow, sq_sqrt (by linarith)] at h1
          have : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
          linarith
      rw [hset, EuclideanSpace.volume_closedBall]
      simp only [Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    · rw [ite_eq_right ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, f, mem_empty_iff_false, iff_false, not_le]
        apply max_lt (by linarith)
        have : 0 ≤ ‖a‖ ^ 2 / R ^ 2 := by positivity
        linarith
      rw [hset, measure_empty]
  have hcongr : ∫⁻ t in Ioi 0, volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
      ∫⁻ t in Ioc 0 1,
        ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases h0 : 0 < t
    · simp only [indicator_of_mem (mem_Ioi.mpr h0), hmeas t h0]
      by_cases h1 : t ≤ 1
      · simp only [ite_eq_left h1, indicator_of_mem (mem_Ioc.mpr ⟨h0, h1⟩)]
      · simp only [ite_eq_right h1, indicator_of_notMem (fun hm => h1 (mem_Ioc.mp hm).2)]
    · simp only [indicator_of_notMem (fun hm => h0 (mem_Ioi.mp hm)),
        indicator_of_notMem (fun hm => h0 (mem_Ioc.mp hm).1)]
  rw [hcongr]
  have hconst_nn : 0 ≤ R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)) := by
    have : 0 < Gamma ((k : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
    positivity
  have hpull : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) =
        ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) *
          ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hconst_nn]
    congr 1
    rw [mul_pow, sqrt_eq_rpow, ← Real.rpow_natCast ((1 - t) ^ (1 / 2)),
      ← Real.rpow_mul (by linarith [ht.2])]
    have hexp : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
    rw [hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpull, lintegral_const_mul _ (by fun_prop)]
  have hint_eq : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ ((k : ℝ) / 2)) (Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun x _ => Or.inr (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        Real.rpow_nonneg (by linarith [ht.2]) _)]
  rw [hint_eq]
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2) = ((k : ℝ) / 2 + 1)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ ((k : ℝ) / 2)) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : (-1 : ℝ) < (k : ℝ) / 2))]
    rw [Real.zero_rpow (by positivity), Real.one_rpow, sub_zero, one_div]
  rw [hcalc, ← ENNReal.ofReal_mul hconst_nn]
  congr 1
  have hgam : Gamma ((k : ℝ) / 2 + 2) = ((k : ℝ) / 2 + 1) * Gamma ((k : ℝ) / 2 + 1) := by
    rw [show (k : ℝ) / 2 + 2 = ((k : ℝ) / 2 + 1) + 1 by ring,
      Gamma_add_one (by positivity)]
  rw [hgam]
  have hgp : Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hkp : (k : ℝ) / 2 + 1 ≠ 0 := by positivity
  field_simp [hgp, hkp]

/-- Pointwise Blichfeldt sum bound: if every distinct pair in `L` has squared distance `≥ 2 * R²`,
then for every `x`, `∑' v ∈ L, max(0, 1 - ‖x + v‖² / R²) ≤ 1`. -/
private theorem blichfeldt_tsum_le_one {k : ℕ} {R : ℝ} (hR : 0 < R)
    (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (hsep : ∀ v ∈ L, v ≠ 0 → 2 * R ^ 2 ≤ ‖v‖ ^ 2)
    (hfin : ∀ x : EuclideanSpace ℝ (Fin k),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite)
    (x : EuclideanSpace ℝ (Fin k)) :
    (∑' v : L, ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2))) ≤ 1 := by
  let S : Finset L := (hfin x).toFinset
  have hsupp : ∀ v : L, v ∉ S →
      ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) = 0 := by
    intro v hv
    have hge : R ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ := by
      simpa [S, Set.Finite.mem_toFinset, not_lt] using hv
    have hsq : R ^ 2 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by nlinarith
    have hle : 1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 ≤ 0 := by
      have : 1 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 :=
        (one_le_div (sq_pos_of_pos hR)).mpr hsq
      linarith
    rw [max_eq_left hle, ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left 0 _)]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases hempty : S = ∅
  · simp [hempty]
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hmax : ∀ v ∈ S,
      max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2) =
        1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 := by
    intro v hv
    have hlt : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R := by
      simpa [S, Set.Finite.mem_toFinset] using hv
    have hsq : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (x + (v : EuclideanSpace ℝ (Fin k)))]
    exact max_eq_right (by have := (div_le_one (sq_pos_of_pos hR)).mpr hsq; linarith)
  rw [Finset.sum_congr rfl hmax]
  let w : L → EuclideanSpace ℝ (Fin k) := fun v => x + (v : EuclideanSpace ℝ (Fin k))
  have hpair : ∀ v ∈ S, ∀ u ∈ S,
      (if v = u then (0 : ℝ) else 2 * R ^ 2) ≤ ‖w v - w u‖ ^ 2 := by
    intro v _ u _
    by_cases hvu : v = u
    · simp [hvu]
    · rw [ite_eq_right hvu]
      have hdiff : w v - w u = ((v - u : L) : EuclideanSpace ℝ (Fin k)) := by
        simp only [w, AddSubgroup.coe_sub]; abel
      rw [hdiff]
      exact hsep _ (v - u).property (by
        intro hz; apply hvu; exact sub_eq_zero.mp (Subtype.ext hz))
  have hsum_lb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
      ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 := by
    calc (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2)
        = ∑ v ∈ S, ∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2) := by
          have hi : ∀ v ∈ S, (∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2)) =
              ((S.card : ℝ) - 1) * (2 * R ^ 2) := by
            intro v hv
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
              Finset.sum_const, nsmul_eq_mul]
            have hfilt : (S.filter (fun u => ¬v = u)).card = S.card - 1 := by
              have h1 : S.filter (fun u => ¬v = u) = S.erase v := by
                ext u; simp [Finset.mem_erase, eq_comm, and_comm]
              rw [h1, Finset.card_erase_of_mem hv]
            rw [hfilt, Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv⟩), Nat.cast_one]
          rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => hpair v hv u hu
  have hsum_ub : ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 ≤
      2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hexpand : ∀ v u : L,
        ‖w v - w u‖ ^ 2 = ‖w v‖ ^ 2 + ‖w u‖ ^ 2 - 2 * @inner ℝ _ _ (w v) (w u) := by
      intro v u; rw [norm_sub_sq_real]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have hinner : ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) =
        2 * ‖∑ v ∈ S, w v‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun v _ => (inner_sum S w (w v)).symm
    have hinner_nn : 0 ≤ ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) := by
      rw [hinner]; positivity
    have hswap : ∑ v ∈ S, ∑ u ∈ S, ‖w u‖ ^ 2 = (S.card : ℝ) * ∑ u ∈ S, ‖w u‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ v ∈ S, ((S.card : ℝ) * ‖w v‖ ^ 2) = (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
      rw [Finset.mul_sum]
    linarith
  have hsum_sq : ((S.card : ℝ) - 1) * R ^ 2 ≤ ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hcomb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
        2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := hsum_lb.trans hsum_ub
    nlinarith
  have hrew : ∑ v ∈ S, (1 - ‖w v‖ ^ 2 / R ^ 2) =
      (S.card : ℝ) - (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  rw [hrew]
  have hdiv : (S.card : ℝ) - 1 ≤ (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mpr hsum_sq
  linarith

/-- **Blichfeldt's 1914 Theorem** for any full-rank real lattice `B ∈ GL_k(ℝ)`. -/
theorem blichfeldt_svp_sq {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
          (|B.det|) ^ ((2 : ℝ) / k) := by
  -- Build a Basis of EuclideanSpace ℝ (Fin k) from the columns of B
  let e : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  have hvol_e : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin k))
  let B_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    Matrix.toLin' B |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  let b_pi : Basis (Fin k) ℝ (Fin k → ℝ) := (Pi.basisFun ℝ (Fin k)).map B_lin
  let b : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := b_pi.map e
  let L : AddSubgroup (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let F : Set (EuclideanSpace ℝ (Fin k)) := ZSpan.fundamentalDomain b
  have : Countable L := by
    refine Function.Surjective.countable (f := fun c : Fin k → ℤ =>
      (⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) ?_
    intro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span ℤ (Set.range b) := hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, hc⟩ := hy'
    exact ⟨c, Subtype.ext hc⟩
  have hfund : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain' b volume
  -- Covolume of L equals |B.det|
  have hdet_eq : |(Matrix.of b_pi).det| = |B.det| := by
    have hmat : Matrix.of b_pi = B.transpose := by
      ext i j
      simp [b_pi, B_lin, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  have hvolF : volume F = ENNReal.ofReal |B.det| := by
    have hF_eq : F = e '' ZSpan.fundamentalDomain b_pi := by
      simpa [F, b] using (ZSpan.map_fundamentalDomain b_pi e).symm
    have hpre : e ⁻¹' F = ZSpan.fundamentalDomain b_pi := by
      rw [hF_eq]; exact Set.preimage_image_eq _ e.injective
    rw [← hvol_e.measure_preimage (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet,
      hpre, ZSpan.volume_fundamentalDomain b_pi, hdet_eq]
  -- Define Blichfeldt threshold R0 with (2 * R0^2) = RHS
  let C : ℝ := (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
      (|B.det|) ^ ((2 : ℝ) / k)
  have hC_pos : 0 < C := by
    have : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have : 0 < |B.det| := abs_pos.mpr hdet
    positivity
  -- Discreteness: every bounded ball contains only finitely many points of L
  have hfin : ∀ (x : EuclideanSpace ℝ (Fin k)) (R : ℝ),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite := by
    intro x R
    have hdisc : DiscreteTopology (L : Set (EuclideanSpace ℝ (Fin k))) :=
      inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
    have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin k))) :=
      AddSubgroup.isClosed_of_discreteTopology
    have hbdd : IsCompact (Metric.closedBall (-x) R) := isCompact_closedBall (-x) R
    have hsub_disc : IsDiscrete (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))) :=
      (isDiscrete_iff_discreteTopology.mpr hdisc).mono Set.inter_subset_right
    have hfin_set : (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))).Finite :=
      (hbdd.inter_right hclosed).finite hsub_disc
    refine (hfin_set.preimage (Subtype.coe_injective.injOn)).subset ?_
    intro v hv
    simp only [mem_ofPred_eq] at hv
    refine ⟨?_, v.property⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hv.le
  -- Prove by contradiction for every R > R0 = √(C/2) that ∃ v ∈ L \ {0} with ‖v‖² < 2 * R²
  have hstep : ∀ R : ℝ, 0 < R → C / 2 < R ^ 2 →
      ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 < 2 * R ^ 2 := by
    intro R hR hRgt
    by_contra hno
    push Not at hno
    let g : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun y => ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2))
    have hg_meas : Measurable g := by fun_prop
    have hint_eq : ∫⁻ y, g y = ∫⁻ x in F, ∑' v : L, g (v +ᵥ x) := by
      rw [hfund.lintegral_eq_tsum'' g]
      exact (lintegral_tsum fun v => (hg_meas.comp (measurable_const_vadd v)).aemeasurable).symm
    have hpt : ∀ x : EuclideanSpace ℝ (Fin k), (∑' v : L, g (v +ᵥ x)) ≤ 1 := by
      intro x
      have hcomm : ∀ v : L, g (v +ᵥ x) =
          ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) := by
        intro v; simp [g, AddSubgroup.vadd_def, add_comm]
      simp_rw [hcomm]
      exact blichfeldt_tsum_le_one hR L hno (fun x' => hfin x' R) x
    have hle : ∫⁻ y, g y ≤ volume F := by
      rw [hint_eq]
      calc ∫⁻ x in F, ∑' v : L, g (v +ᵥ x)
          ≤ ∫⁻ _x in F, (1 : ℝ≥0∞) := lintegral_mono hpt
        _ = volume F := by simp
    rw [lintegral_blichfeldt_bump hk hR, hvolF] at hle
    have hreal : R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2)) ≤ |B.det| := by
      have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hle
    have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have hRk_le : R ^ k ≤ (Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det| := by
      have h1 : R ^ k * √π ^ k ≤ Gamma ((k : ℝ) / 2 + 2) * |B.det| := by
        have := (div_le_iff₀ hgp).mp (by rwa [mul_div_assoc'] at hreal : R ^ k * √π ^ k / Gamma ((k : ℝ) / 2 + 2) ≤ |B.det|)
        linarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity : 0 < √π ^ k)).mpr h1
    have hpow : (R ^ 2) ^ k ≤ (C / 2) ^ k := by
      have hL : (R ^ 2) ^ k = (R ^ k) ^ 2 := by ring
      have hR_eq : (C / 2) ^ k = ((Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det|) ^ 2 := by
        have hC2 : C / 2 = (1 / Real.pi) * (Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
            (|B.det|) ^ ((2 : ℝ) / k) := by dsimp [C]; ring
        rw [hC2, mul_pow, mul_pow, mul_pow, div_pow]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hg_pow : ((Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k)) ^ k =
            Gamma ((k : ℝ) / 2 + 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le, div_mul_cancel₀ _ hk0]; norm_cast
        have hd_pow : ((|B.det|) ^ ((2 : ℝ) / k)) ^ k = |B.det| ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hk0]; norm_cast
        have hpi_pow : (√π ^ k) ^ 2 = Real.pi ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, sq_sqrt pi_nonneg]
        rw [hg_pow, hd_pow, div_pow (Gamma ((k : ℝ) / 2 + 2)) (√π ^ k) 2, hpi_pow, one_pow]; ring
      rw [hL, hR_eq]
      exact pow_le_pow_left₀ (by positivity) hRk_le 2
    have hlt_pow : (C / 2) ^ k < (R ^ 2) ^ k :=
      pow_lt_pow_left₀ hRgt (by positivity) (by omega)
    linarith
  -- Extract a minimizer using finiteness of L in the closed ball of radius √(2 * C)
  obtain ⟨v0, hv0_mem, hv0_ne, hv0_lt⟩ := hstep (√C) (sqrt_pos.mpr hC_pos) (by
    rw [sq_sqrt hC_pos.le]; linarith)
  have hfin_ball : {v : L | v ≠ 0 ∧ ‖(v : EuclideanSpace ℝ (Fin k))‖ < √(2 * C)}.Finite := by
    refine (hfin 0 (√(2 * C))).subset fun v hv => ?_
    simpa [zero_add] using hv.2
  let T : Finset L := hfin_ball.toFinset
  have hv0_in_T : (⟨v0, hv0_mem⟩ : L) ∈ T := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h => hv0_ne (congrArg Subtype.val h), ?_⟩
    have hsq : ‖v0‖ ^ 2 < (√(2 * C)) ^ 2 := by
      rw [sq_sqrt (by positivity)]; rwa [sq_sqrt hC_pos.le] at hv0_lt
    nlinarith [norm_nonneg v0, sqrt_nonneg (2 * C)]
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    T.exists_min_image (fun v : L => ‖(v : EuclideanSpace ℝ (Fin k))‖ ^ 2) ⟨⟨v0, hv0_mem⟩, hv0_in_T⟩
  have hvmin_ne : (vmin : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    have := (hfin_ball.mem_toFinset.mp hvmin_mem).1
    intro hz; exact this (Subtype.ext hz)
  have hvmin_le : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ C := by
    by_contra hgt
    push Not at hgt
    let R := √((C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2)
    have hR_pos : 0 < R := sqrt_pos.mpr (by linarith)
    have hR_sq : R ^ 2 = (C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2 :=
      sq_sqrt (by linarith)
    obtain ⟨w, hw_mem, hw_ne, hw_lt⟩ := hstep R hR_pos (by linarith)
    have hw_lt_min : ‖w‖ ^ 2 < ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by linarith
    have hw_in_T : (⟨w, hw_mem⟩ : L) ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨fun h => hw_ne (congrArg Subtype.val h), ?_⟩
      have : ‖w‖ ^ 2 < (√(2 * C)) ^ 2 := by
        rw [sq_sqrt (by positivity)]
        have hvmin_sq : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 < 2 * C := by
          have h1 := (hfin_ball.mem_toFinset.mp hvmin_mem).2
          have := sq_lt_sq' (by linarith [norm_nonneg (vmin : EuclideanSpace ℝ (Fin k)), sqrt_nonneg (2 * C)]) h1
          rwa [sq_sqrt (by positivity)] at this
        linarith
      nlinarith [norm_nonneg w, sqrt_nonneg (2 * C)]
    have hmin := hvmin_min ⟨w, hw_mem⟩ hw_in_T
    linarith
  -- Extract integer coordinates c in basis b
  have hmem_span : (vmin : EuclideanSpace ℝ (Fin k)) ∈ Submodule.span ℤ (Set.range b) :=
    vmin.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  refine ⟨c, ?_, ?_⟩
  · intro hcz; apply hvmin_ne; rw [← hc, hcz]; simp
  · have hcoord : (vmin : EuclideanSpace ℝ (Fin k)) = e (B.mulVec (fun j => (c j : ℝ))) := by
      rw [← hc]
      ext i
      simp [b, b_pi, B_lin, e, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Matrix.col_apply,
        zsmul_eq_mul, mul_comm]
    have hnorm : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
        ∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
      rw [hcoord, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]; exact hvmin_le

end HermiteSVP.Blichfeldt
