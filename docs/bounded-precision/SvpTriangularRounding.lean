import SvpBoundedPrecision
import Mathlib.Algebra.Order.Round

/-!
# Rounding an LLL-scale triangular basis at the benchmark cap

The rounding is sequential within each row. Earlier errors are compensated before
rounding the next entry. This bounds the relative deformation directly, without
an inverse-norm bound for the triangular basis.
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace HermiteSVP.Precision

private def diagProd (r : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, r i

private noncomputable def diagScale (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  rootDet (diagProd r j) j

/-- In a minimum-geometric-mean prefix, local LLL diagonal decay also bounds
the spread in the opposite direction. -/
private theorem min_prefix_spread {d : ℕ} (hd : 0 < d)
    (r : ℕ → ℝ) (hr : ∀ i < d, 0 < r i) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ i, i + 1 < d → r i ≤ q * r (i + 1)) :
    ∃ k, 0 < k ∧ k ≤ d ∧ diagScale r k ≤ diagScale r d ∧
      ∀ a b, a < k → b < k → r a ≤ q ^ (k - 1) * r b := by
  have hchain (b : ℕ) (hb : b < d) : ∀ a ≤ b, r a ≤ q ^ (b - a) * r b := by
    induction b with
    | zero =>
      intro a ha
      have : a = 0 := by omega
      simp [this]
    | succ b ih =>
      intro a ha
      by_cases hab : a ≤ b
      · calc
          r a ≤ q ^ (b - a) * r b := ih (by omega) a hab
          _ ≤ q ^ (b - a) * (q * r (b + 1)) :=
            mul_le_mul_of_nonneg_left (hstep b hb) (by positivity)
          _ = q ^ (b + 1 - a) * r (b + 1) := by
            rw [show b + 1 - a = b - a + 1 by omega, pow_succ, mul_assoc]
      · have : a = b + 1 := by omega
        simp [this]
  have hprod (j : ℕ) (hj : j ≤ d) : 0 < diagProd r j :=
    Finset.prod_pos fun i hi => hr i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
  have hscale (j : ℕ) (hj : j ≤ d) : 0 < diagScale r j :=
    Real.rpow_pos_of_pos (hprod j hj) _
  have hscalePow (j : ℕ) (hj : j ≤ d) (hj' : 0 < j) :
      diagScale r j ^ j = diagProd r j := by
    change ((diagProd r j) ^ ((j : ℝ)⁻¹)) ^ j = diagProd r j
    exact Real.rpow_inv_natCast_pow (hprod j hj).le hj'.ne'
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 d) (diagScale r)
    ⟨d, Finset.mem_Icc.mpr ⟨hd, le_rfl⟩⟩
  obtain ⟨hk₀, hkd⟩ := Finset.mem_Icc.mp hk
  have hgpos : 0 < diagScale r k := hscale k hkd
  have hprev : diagScale r k ^ (k - 1) ≤ diagProd r (k - 1) := by
    by_cases h : k - 1 = 0
    · simp [h, diagProd]
    · have hh : diagScale r k ≤ diagScale r (k - 1) :=
        hmin _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← hscalePow (k - 1) (by omega) (by omega)]
      exact pow_le_pow_left₀ hgpos.le hh _
  have hlast : r (k - 1) ≤ diagScale r k := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < diagScale r k ^ (k - 1))
    calc
      diagScale r k ^ (k - 1) * r (k - 1) ≤ diagProd r (k - 1) * r (k - 1) :=
        mul_le_mul_of_nonneg_right hprev (hr _ (by omega)).le
      _ = diagProd r k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega]
        exact (Finset.prod_range_succ _ _).symm
      _ = diagScale r k ^ (k - 1) * diagScale r k := by
        rw [← hscalePow k hkd (by omega), ← pow_succ,
          show k - 1 + 1 = k by omega]
  refine ⟨k, hk₀, hkd, hmin d (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩), ?_⟩
  intro a b ha hb
  have hq₀ : 0 ≤ q := by linarith
  have hprefix : diagScale r k ≤ q ^ b * r b := by
    apply (hmin (b + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
    have hp : diagProd r (b + 1) ≤ (q ^ b * r b) ^ (b + 1) := by
      calc
        diagProd r (b + 1) ≤ ∏ _i ∈ Finset.range (b + 1), q ^ b * r b := by
          apply Finset.prod_le_prod₀
          · intro i hi
            exact (hr i (by have := Finset.mem_range.mp hi; omega)).le
          · intro i hi
            have hib : i ≤ b := by have := Finset.mem_range.mp hi; omega
            exact (hchain b (by omega) i hib).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hq (by omega)) (hr b (by omega)).le)
        _ = _ := by rw [Finset.prod_const, Finset.card_range]
    change rootDet (diagProd r (b + 1)) (b + 1) ≤ _
    rw [← rootDet_pow (mul_nonneg (pow_nonneg hq₀ _) (hr b (by omega)).le)
      (Nat.succ_ne_zero b)]
    exact Real.rpow_le_rpow (hprod _ (by omega)).le hp (by positivity)
  by_cases hab : a ≤ b
  · exact (hchain b (by omega) a hab).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (by omega)) (hr b (by omega)).le)
  · calc
      r a ≤ q ^ (k - 1 - a) * r (k - 1) := hchain (k - 1) (by omega) a (by omega)
      _ ≤ q ^ (k - 1 - a) * (q ^ b * r b) :=
        mul_le_mul_of_nonneg_left (hlast.trans hprefix) (pow_nonneg hq₀ _)
      _ = q ^ (k - 1 - a + b) * r b := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega))
        (hr b (by omega)).le

theorem triangular_round_row {k : ℕ} (A : Square k) (htri : A.IsUpperTriangular)
    (hpos : ∀ i, 0 < A i i) (w : Fin k → ℝ) :
    ∃ (e : Fin k → ℝ) (z : Fin k → ℤ),
      (∀ j, |e j| ≤ 1 / (2 * A j j)) ∧
      ∀ j, w j + (∑ i, e i * A i j) = (z j : ℝ) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, (fun j => Fin.elim0 j), (fun j => Fin.elim0 j)⟩
  | succ k ih =>
    let z₀ := round (w 0)
    let e₀ := ((z₀ : ℝ) - w 0) / A 0 0
    let T : Square k := A.submatrix Fin.succ Fin.succ
    have hT : T.IsUpperTriangular := by
      intro i j hij
      exact htri (show j.succ < i.succ from Fin.succ_lt_succ_iff.mpr hij)
    obtain ⟨e, z, he, hz⟩ := ih T hT (fun i => hpos i.succ)
      (fun j => w j.succ + e₀ * A 0 j.succ)
    refine ⟨Fin.cons e₀ e, Fin.cons z₀ z, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · change |e₀| ≤ 1 / (2 * A 0 0)
        have h₀ : |(z₀ : ℝ) - w 0| ≤ 1 / 2 := by
          simpa [z₀, abs_sub_comm] using abs_sub_round (w 0)
        rw [show 1 / (2 * A 0 0) = (1 / 2) / A 0 0 by ring, show |e₀| =
          |(z₀ : ℝ) - w 0| / A 0 0 by
            dsimp only [e₀]
            rw [abs_div, abs_of_pos (hpos 0)]]
        exact div_le_div_of_nonneg_right h₀ (hpos 0).le
      · exact he j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · have hz0 : ∀ i : Fin k, A i.succ 0 = 0 := fun i =>
          htri (show 0 < i.succ from Fin.succ_pos i)
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hz0, mul_zero,
          Finset.sum_const_zero, add_zero]
        change w 0 + (((z₀ : ℝ) - w 0) / A 0 0) * A 0 0 = (z₀ : ℝ)
        rw [div_mul_cancel₀ _ (hpos 0).ne']
        ring
      · simpa [Fin.sum_univ_succ, T, add_assoc] using hz j

/-- The dimension-dependent factor fits in the half-cap used for the scale. -/
theorem spread_budget {k p : ℕ} (hk : k ≤ p) :
    (k : ℝ) * (7 / 6 : ℝ) ^ (k - 1) ≤ 64 * (2 : ℝ) ^ (p ⌈/⌉ 4) := by
  let t := p ⌈/⌉ 4
  have hpt : p ≤ 4 * t := (ceilDiv_le_iff_le_mul (by decide : 0 < (4 : ℕ))).mp le_rfl
  have hkt : k ≤ 4 * t := hk.trans hpt
  have hq (l : ℕ) : (15 / 16 : ℝ) ^ l * (1 + (l : ℝ) / 16) ≤ 1 := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
      have hl : 0 ≤ (l : ℝ) := by positivity
      linarith
  have htg : (t : ℝ) * (15 / 16 : ℝ) ^ t ≤ 16 := by
    have hpos : 0 ≤ (15 / 16 : ℝ) ^ t := by positivity
    linarith [hq t]
  calc
    (k : ℝ) * (7 / 6 : ℝ) ^ (k - 1) ≤
        (4 * (t : ℝ)) * (7 / 6 : ℝ) ^ (4 * t) := by
      apply mul_le_mul (by exact_mod_cast hkt) _ (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (4 * (t : ℝ)) * ((7 / 6 : ℝ) ^ 4) ^ t := by rw [pow_mul]
    _ ≤ (4 * (t : ℝ)) * (2 * (15 / 16 : ℝ)) ^ t := by
      gcongr
      norm_num
    _ = (4 * ((t : ℝ) * (15 / 16 : ℝ) ^ t)) * (2 : ℝ) ^ t := by rw [mul_pow]; ring
    _ ≤ 64 * (2 : ℝ) ^ t := by gcongr; linarith

/-- Round a triangular basis at the exact benchmark cap. The diagonal
spread hypothesis is supplied by the minimum-covolume-root prefix lemma. -/
theorem triangular_round_at_cap {k p : ℕ} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (A : Square k) (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hsize : ∀ i j, |A i j| ≤ A i i)
    (hspread : ∀ i j, A i i ≤ (7 / 6 : ℝ) ^ (k - 1) * A j j) :
    ∃ Z : Basis k, RiscvDimensionInput p Z ∧
      ∀ (x : Space k) (γ : ℝ), 0 ≤ γ →
        ‖action (castBasis Z) x‖ ≤ γ * rootDet |(castBasis Z).det| k →
        ‖action A x‖ ≤ (101 / 100) * γ * rootDet |A.det| k := by
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i => A i i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let M := A imax imax
  let t := p ⌈/⌉ 4
  let H : ℝ := (2 : ℝ) ^ (t + 15)
  let s := H / M
  have hM : 0 < M := hpos imax
  have hH : 0 < H := by dsimp [H]; positivity
  have hs : 0 < s := div_pos hH hM
  have hsM : s * M = H := div_mul_cancel₀ _ hM.ne'
  have hrow : ∀ i : Fin k, ∃ (e : Fin k → ℝ) (z : Fin k → ℤ),
      (∀ j, |e j| ≤ 1 / (2 * A j j)) ∧
      ∀ j, s * A i j + (∑ l, e l * A l j) = (z j : ℝ) :=
    fun i => triangular_round_row A htri hpos (fun j => s * A i j)
  choose e z he hz using hrow
  let Z : Basis k := Matrix.of z
  let R := castBasis Z
  let F : Square k := Matrix.of fun i j => e i j / s
  have hR : R = (1 + F) * (s • A) := by
    ext i j
    rw [add_mul, one_mul]
    change (z i j : ℝ) = s * A i j + ∑ l, (e i l / s) * (s * A l j)
    rw [← hz i j]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    field_simp
  have hA : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
  have hFcoord : ∀ i j, |F i j| ≤ ((7 / 6 : ℝ) ^ (k - 1)) / (2 * H) := by
    intro i j
    change |e i j / s| ≤ _
    rw [abs_div, abs_of_pos hs]
    apply (div_le_div_of_nonneg_right (he i j) hs.le).trans
    rw [div_div]
    have hspread' : M ≤ (7 / 6 : ℝ) ^ (k - 1) * A j j := hspread imax j
    have hterm := mul_le_mul_of_nonneg_left hspread' hs.le
    rw [hsM] at hterm
    apply (div_le_div_iff₀
      (mul_pos (mul_pos (by norm_num) (hpos j)) hs)
      (mul_pos (by norm_num) hH)).2
    nlinarith only [hterm]
  have hF' : ‖action F‖ ≤ 1 / 1024 := by
    have hc : 0 ≤ (7 / 6 : ℝ) ^ (k - 1) / (2 * H) := by positivity
    refine (opNorm_le_of_entry_bound F hc hFcoord).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) hH)]
    have h := spread_budget hkp
    change (k : ℝ) * (7 / 6 : ℝ) ^ (k - 1) ≤ 64 * (2 : ℝ) ^ t at h
    dsimp [H]
    rw [pow_add]
    have ht : 0 ≤ (2 : ℝ) ^ t := by positivity
    have hcoef : (64 : ℝ) ≤ 1 / 1024 * (2 * (2 : ℝ) ^ 15) := by norm_num
    exact h.trans (by
      convert mul_le_mul_of_nonneg_right hcoef ht using 1
      ring)
  have hF : ‖action F‖ ≤ 1 / 201 := hF'.trans (by norm_num)
  have hfit : EntriesFit (riscvDimensionEntryBits p) Z := by
    intro i j
    have h0 : |s * A i j| ≤ H := by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left
        ((hsize i j).trans (hmax i (Finset.mem_univ _))) hs.le).trans_eq hsM
    have hprod (l : Fin k) : |e i l * A l j| ≤ 1 / 2 := by
      rw [abs_mul]
      calc
        |e i l| * |A l j| ≤ (1 / (2 * A l l)) * A l l :=
          mul_le_mul (he i l) (hsize l j) (abs_nonneg _)
            (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (hpos l).le))
        _ = _ := by field_simp [(hpos l).ne']
    have hsum : |∑ l, e i l * A l j| ≤ (k : ℝ) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa [div_eq_mul_inv, mul_comm] using
        (Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin k))) => hprod l)
    have hZ : |(z i j : ℝ)| ≤ H + (k : ℝ) / 2 := by
      rw [← hz i j]
      exact (abs_add_le _ _).trans (add_le_add h0 hsum)
    have hHlarge : (2 : ℝ) ^ 15 ≤ H := pow_le_pow_right₀ (by norm_num) (by omega)
    have hbitseq : (2 : ℝ) ^ riscvDimensionEntryBits p = 2 * H := by
      change (2 : ℝ) ^ (t + 16) = 2 * (2 : ℝ) ^ (t + 15)
      rw [show t + 16 = (t + 15) + 1 by omega, pow_succ, mul_comm]
    have hkc : (k : ℝ) ≤ 1024 := by exact_mod_cast hkp.trans hp
    have hlt : |(z i j : ℝ)| < (2 : ℝ) ^ riscvDimensionEntryBits p := by
      rw [hbitseq]
      norm_num at hHlarge
      linarith
    exact_mod_cast (show ((z i j).natAbs : ℝ) < (2 : ℝ) ^ riscvDimensionEntryBits p by
      simpa using hlt)
  have hRd : R.det ≠ 0 := by
    rw [hR, Matrix.det_mul, Matrix.det_smul]
    exact mul_ne_zero (perturbation_det_ne_zero F hF (by norm_num))
      (mul_ne_zero (pow_ne_zero _ hs.ne') hA)
  have hZd : Z.det ≠ 0 := by
    intro h
    apply hRd
    rw [show R = castBasis Z from rfl, castBasis_det, h, Int.cast_zero]
  exact ⟨Z, ⟨hZd, hfit⟩, fun x γ hγ hx =>
    (transfer_of_relative_error hk.ne' A R F hs hγ hA hR hF x hx).2⟩

/-- The actual prefix certificate yields a nonzero vector for the unrounded
prefix. No cost from the pre- or postprocessing is included in the certificate. -/
theorem lift_triangular_certificate {k p W S a d : ℕ} {image : Riscv.Image}
    (cert : RiscvPrefixCertificate p image W S a d) (hk : 0 < k) (hkp : k ≤ p)
    (hp : p ≤ 1024) (A : Square k) (htri : A.IsUpperTriangular)
    (hpos : ∀ i, 0 < A i i) (hsize : ∀ i j, |A i j| ≤ A i i)
    (hspread : ∀ i j, A i i ≤ (7 / 6 : ℝ) ^ (k - 1) * A j j) :
    ∃ z : Vector k, action A (intCoords z) ≠ 0 ∧
      ‖action A (intCoords z)‖ ≤
        (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |A.det| k := by
  obtain ⟨Z, hZ, hlift⟩ := triangular_round_at_cap hk hkp hp A htri hpos hsize hspread
  obtain ⟨v, hv0, ⟨z, hz⟩, hv⟩ := cert.exists_shortVector hk hkp Z hZ
  have heq := action_of_inLattice_coeff Z v z hz
  have hz0 : intCoords z ≠ 0 := by
    intro e
    rw [e, map_zero] at heq
    exact hv0 (intCoords_injective (heq.symm.trans intCoords_zero.symm))
  have hA : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
  refine ⟨z, ?_, hlift (intCoords z) ((a : ℝ) / (d : ℝ)) (by positivity) ?_⟩
  · simpa only [map_zero] using (action_injective_of_det_ne_zero A hA).ne hz0
  · rw [heq, norm_intCoords, castBasis_det]
    exact hv

private theorem lovasz_ratio {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : |a| ≤ x / 2) (hl : (99 / 100) * x ^ 2 ≤ y ^ 2 + a ^ 2) :
    x ≤ (7 / 6) * y := by
  have ha : a ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) hs _
  apply (sq_le_sq₀ hx.le (by positivity)).mp
  nlinarith only [ha, hl, sq_nonneg y]

private def leading {t k : ℕ} (B : Square t) (h : k ≤ t) : Square k :=
  B.submatrix (Fin.castLE h) (Fin.castLE h)

private def natDiag {t : ℕ} (B : Square t) (i : ℕ) : ℝ :=
  if hi : i < t then B ⟨i, hi⟩ ⟨i, hi⟩ else 0

private theorem leading_tri {t k : ℕ} (B : Square t) (hB : B.IsUpperTriangular)
    (h : k ≤ t) : (leading B h).IsUpperTriangular := by
  intro i j hij
  exact hB (show Fin.castLE h j < Fin.castLE h i from hij)

private theorem leading_diag {t k : ℕ} (B : Square t) (h : k ≤ t) (i : Fin k) :
    (leading B h) i i = natDiag B i := by
  simp [leading, natDiag, i.isLt.trans_le h, Fin.castLE]

private theorem leading_det {t k : ℕ} (B : Square t) (hB : B.IsUpperTriangular)
    (h : k ≤ t) : (leading B h).det = diagProd (natDiag B) k := by
  rw [Matrix.det_of_isUpperTriangular (leading_tri B hB h),
    diagProd, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => leading_diag B h i

private theorem embed_prefix_vector {t k : ℕ} (B : Square t)
    (hB : B.IsUpperTriangular) (h : k ≤ t) (z : Vector k) :
    ∃ v ∈ realColumnLattice B, ‖v‖ = ‖action (leading B h) (intCoords z)‖ := by
  let w := action (leading B h) (intCoords z)
  let v : Space t := ∑ i, z i • column B (Fin.castLE h i)
  refine ⟨v, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE h i, rfl⟩)
  have hv (j : Fin t) : v j = if hj : j.val < k then w ⟨j, hj⟩ else 0 := by
    have hvsum : v j = ∑ i, (z i : ℝ) * B j (Fin.castLE h i) := by
      simp [v, column, Finset.sum_apply, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hvsum]
    split
    · next hj =>
      change (∑ i, (z i : ℝ) * B j (Fin.castLE h i)) =
        ∑ i, B j (Fin.castLE h i) * (z i : ℝ)
      simp only [mul_comm]
    · next hj =>
      apply Finset.sum_eq_zero
      intro i _
      have hzero : B j (Fin.castLE h i) = 0 := hB (show Fin.castLE h i < j from by
        have := i.isLt
        change i.val < j.val
        omega)
      rw [hzero, mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let f (j : ℕ) : ℝ := if hj : j < k then (w ⟨j, hj⟩) ^ 2 else 0
  calc
    ∑ j : Fin t, (v j) ^ 2 = ∑ j : Fin t, f j :=
      Finset.sum_congr rfl (by intro j _; rw [hv]; by_cases hj : j.val < k <;> simp [f, hj])
    _ = ∑ j ∈ Finset.range t, f j := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ j ∈ Finset.range k, f j := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro j _ hj
      simp [f, Finset.mem_range.not.mp hj]
    _ = ∑ j : Fin k, f j := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : Fin k, (w j) ^ 2 := Finset.sum_congr rfl (by intro j _; simp [f, j.isLt])

/-- The bounded-precision certificate transfers to any real triangular
LLL basis with the stated size-reduction and Lovász parameters. Prefix
selection minimizes the covolume root over ranks in the actual input. -/
theorem transfer_lll_triangular {t n W S a d : ℕ} {image : Riscv.Image}
    (cert : RiscvPrefixCertificate n image W S a d)
    (ht : 0 < t) (htn : t ≤ n)
    (B : Square t) (htri : B.IsUpperTriangular)
    (hpos : ∀ i, 0 < B i i)
    (hsize : ∀ i j, i < j → |B i j| ≤ B i i / 2)
    (hlovasz : ∀ (i : ℕ) (hi : i + 1 < t),
      (99 / 100) * (B ⟨i, by omega⟩ ⟨i, by omega⟩) ^ 2 ≤
        (B ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2 + (B ⟨i, by omega⟩ ⟨i + 1, hi⟩) ^ 2) :
    ∃ v ∈ realColumnLattice B, v ≠ 0 ∧
      ‖v‖ ≤ (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |B.det| t := by
  have hr (i : ℕ) (hi : i < t) : 0 < natDiag B i := by
    simpa only [natDiag, dite_eq_left hi] using hpos ⟨i, hi⟩
  have hstep (i : ℕ) (hi : i + 1 < t) :
      natDiag B i ≤ (7 / 6 : ℝ) * natDiag B (i + 1) := by
    have hi' : i < t := by omega
    simp only [natDiag, dite_eq_left hi, dite_eq_left hi']
    exact lovasz_ratio (hpos ⟨i, hi'⟩) (hpos ⟨i + 1, hi⟩)
      (hsize ⟨i, hi'⟩ ⟨i + 1, hi⟩ (show i < i + 1 by omega)) (hlovasz i hi)
  obtain ⟨k, hk, hkt, hg, hspread⟩ :=
    min_prefix_spread ht (natDiag B) hr (by norm_num) hstep
  let A := leading B hkt
  have hApos (i : Fin k) : 0 < A i i := hpos (Fin.castLE hkt i)
  have hAsize (i j : Fin k) : |A i j| ≤ A i i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hsize (Fin.castLE hkt i) (Fin.castLE hkt j) hij).trans
        (by change A i i / 2 ≤ A i i; linarith [hApos i])
    · rw [abs_of_pos (hApos i)]
    · have hzero : A i j = 0 := leading_tri B htri hkt hji
      rw [hzero, abs_zero]
      exact (hApos i).le
  have hAspread (i j : Fin k) : A i i ≤ (7 / 6 : ℝ) ^ (k - 1) * A j j := by
    change (leading B hkt) i i ≤ (7 / 6 : ℝ) ^ (k - 1) * (leading B hkt) j j
    rw [leading_diag, leading_diag]
    exact hspread i j i.isLt j.isLt
  obtain ⟨z, hz, hlen⟩ := lift_triangular_certificate cert hk (hkt.trans htn)
    cert.dimension.2 A (leading_tri B htri hkt) hApos hAsize hAspread
  obtain ⟨v, hvmem, hvnorm⟩ := embed_prefix_vector B htri hkt z
  have hroot : rootDet |A.det| k ≤ rootDet |B.det| t := by
    have hprod (j : ℕ) (hj : j ≤ t) : 0 ≤ diagProd (natDiag B) j :=
      Finset.prod_nonneg fun i hi => (hr i ((Finset.mem_range.mp hi).trans_le hj)).le
    have hfull : B.det = diagProd (natDiag B) t := leading_det B htri le_rfl
    change rootDet |(leading B hkt).det| k ≤ _
    rw [leading_det B htri hkt, hfull, abs_of_nonneg (hprod k hkt),
      abs_of_nonneg (hprod t le_rfl)]
    exact hg
  refine ⟨v, hvmem, ?_, ?_⟩
  · apply norm_pos_iff.mp
    rw [hvnorm]
    exact norm_pos_iff.mpr hz
  · rw [hvnorm]
    exact hlen.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

private theorem orthogonal_norm {t : ℕ} (Q : Square t) (hQ : star Q * Q = 1)
    (x : Space t) : ‖action Q x‖ = ‖x‖ := by
  let ψ := Matrix.toEuclideanCLM (n := Fin t) (𝕜 := ℝ)
  have he : (star (action Q) * action Q) x = x := by
    change (star (ψ Q) * ψ Q) x = x
    rw [← map_star, ← map_mul, hQ, map_one]
    rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  change ⟪(star (action Q) * action Q) x, x⟫ = ⟪x, x⟫
  rw [he]

/-- Transfer to the original column lattice given an LLL preprocessing witness:
an integer unimodular change of basis followed by orthonormal coordinates. -/
theorem transfer_of_lll_factorization {t n W S a d : ℕ} {image : Riscv.Image}
    (cert : RiscvPrefixCertificate n image W S a d) (ht : 0 < t) (htn : t ≤ n)
    (B Q R : Square t) (U : Basis t)
    (hQ : star Q * Q = 1) (hU : |(U.det : ℝ)| = 1)
    (hfac : B * castBasis U = Q * R)
    (htri : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i)
    (hsize : ∀ i j, i < j → |R i j| ≤ R i i / 2)
    (hlovasz : ∀ (i : ℕ) (hi : i + 1 < t),
      (99 / 100) * (R ⟨i, by omega⟩ ⟨i, by omega⟩) ^ 2 ≤
        (R ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2 + (R ⟨i, by omega⟩ ⟨i + 1, hi⟩) ^ 2) :
    ∃ v ∈ realColumnLattice B, v ≠ 0 ∧
      ‖v‖ ≤ (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |B.det| t := by
  obtain ⟨v, hv, hv0, hvlen⟩ :=
    transfer_lll_triangular cert ht htn R htri hpos hsize hlovasz
  let f : Space t →ₗ[ℤ] Space t :=
    (action Q : Space t →ₗ[ℝ] Space t).restrictScalars ℤ
  have hsub : realColumnLattice R ≤ (realColumnLattice B).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hmul (X Y : Square t) : action X (column Y i) = column (X * Y) i := rfl
    change action Q (column R i) ∈ realColumnLattice B
    rw [hmul, ← hfac, ← hmul, show column (castBasis U) i =
      intCoords (fun j => U j i) from rfl, intCoords, action_as_columns]
    apply Submodule.sum_mem
    intro j _
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hQdet : |Q.det| = 1 := by
    have h := congrArg Matrix.det hQ
    change (star Q * Q).det = (1 : Square t).det at h
    rw [show star Q = Qᵀ from Matrix.conjTranspose_eq_transpose_of_trivial Q,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    simpa only [pow_two, mul_one] using h
  have hdet : |R.det| = |B.det| := by
    have h := congrArg (fun X : Square t => |X.det|) hfac
    simpa only [Matrix.det_mul, abs_mul, castBasis_det, hU, hQdet, mul_one, one_mul] using h.symm
  refine ⟨action Q v, hsub hv, ?_, ?_⟩
  · exact norm_pos_iff.mp ((orthogonal_norm Q hQ v).symm ▸ norm_pos_iff.mpr hv0)
  · rw [orthogonal_norm Q hQ, ← hdet]
    exact hvlen

/--
info: 'HermiteSVP.Precision.transfer_of_lll_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms transfer_of_lll_factorization

end HermiteSVP.Precision
