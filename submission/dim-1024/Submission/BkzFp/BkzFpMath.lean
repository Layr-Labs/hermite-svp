import Submission.BkzMath.BlichfeldtEps
import Submission.Bkz.BkzChernoff

/-!
# Pure Mathematical Soundness & Exact-Ball Theorems for 124-Bit Fixed-Point BKZ Enumeration

Proves that 124-bit fixed-point Schnorr–Euchner enumeration (`M = 2^124`,
`bud0 = (1 - 2^-40) * M^3`) with lossless effective-block truncation (`sEff ≤ s ≤ 48`)
on any `(99/100, 1/2)`-LLL-reduced basis satisfies:
1. **Lossless truncation**: Every vector with `z_j ≠ 0` for `j ≥ sEff` has projected squared
   norm strictly larger than `‖b*_pos‖^2`; if `sEff = 1`, `unit0` is already optimal.
2. **Two-sided weight bounds**: `(37/50)^u ≤ r_u ≤ (50/37)^(sEff - 1 - u)`, hence
   `2^-21 < r_u < 2^21` for every `u < sEff ≤ 48` (no clamping needed).
3. **Exact sign symmetry**: `fpPartial (-z) u = fpPartial z u`.
4. **Unconditional sound lower bound**: `fpPartial z u ≤ M^3 * exactPartialNorm z u`.
5. **Exact-ball & 64-bit coordinate bound on every visited node**: Whenever `fpPartial z u < fpBud0`
   (with `sEff ≤ 48`):
   - `|z_j| < 2^41` and `fpErr z j < 2^41` for all `j ∈ [u, sEff)` (fits in signed `Int64`),
   - `exactPartialNorm z u ≤ fpPartial z u / M^3 + 2^-53 < 1` (strictly inside the exact unit
     ellipsoid, so every `BkzChernoff.ChernoffSpec` applies verbatim without error slack!).
6. **Zigzag monotonicity**: Along the rounded-center zigzag sequence, `fpDelta` and `fpPartial`
   are monotonically non-decreasing, making first-failure pruning 100% sound.
7. **`(1 + 2^-20)`-SVP optimality**: Both `found = true` (strict descent + `(1 + 2^-20)`-SVP)
   and `found = false` (`(1 + 2^-20)`-SVP for `unit0`) discharge `BkzStepRelEps`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace HermiteSVP.BkzFp.Math

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Fixed-Point Scale Constants (`M = 2^124`, `bud0 = (1 - 2^-40) * M^3`) -/

def fpM : Int := 2 ^ 124
def fpBud0 : Int := (2 ^ 40 - 1) * 2 ^ 332

theorem fpM_pos : (0 : Int) < fpM := by unfold fpM; decide
theorem fpM_rat_pos : (0 : Rat) < (fpM : Rat) := by exact_mod_cast fpM_pos

theorem fpBud0_eq : (fpBud0 : Rat) = (1 - (1 : Rat) / (2 ^ 40 : Rat)) * (fpM : Rat) ^ 3 := by
  unfold fpBud0 fpM; norm_num

theorem fpBud0_pos : (0 : Int) < fpBud0 := by unfold fpBud0; decide
theorem fpBud0_lt_M3 : fpBud0 < fpM ^ 3 := by unfold fpBud0 fpM; decide

/-! ## Section 2: Relative Weights, Exact Partial Norms & Effective Block Truncation -/

/-- Exact relative Gram–Schmidt weight `r_u = ‖b*_{pos+u}‖^2 / ‖b*_pos‖^2` in `ℚ`. -/
noncomputable def relWeight {n m : Nat} (b : Hex.Matrix Int n m)
    (pos u : Nat) (hpos : pos < n) (hu : pos + u < n) : Rat :=
  ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, hu⟩).normSq /
    ((Hex.GramSchmidt.Int.basis b).row ⟨pos, hpos⟩).normSq

/-- Exact Gram-determinant formula for `relWeight`:
`r_u = (d_{pos+u+1} * d_pos) / (d_{pos+u} * d_{pos+1})`. -/
theorem relWeight_eq_gramDet {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos u : Nat) (hpos : pos < n) (hu : pos + u < n) :
    relWeight b pos u hpos hu =
      ((Hex.GramSchmidt.Int.gramDet b (pos + u + 1) (by omega) : Rat) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : Rat)) /
      ((Hex.GramSchmidt.Int.gramDet b (pos + u) (by omega) : Rat) *
        (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : Rat)) := by
  unfold relWeight
  rw [Hex.GramSchmidt.Int.basis_normSq b hind (pos + u) hu,
      Hex.GramSchmidt.Int.basis_normSq b hind pos hpos]
  have hd0 : (Hex.GramSchmidt.Int.gramDet b pos (by omega) : Rat) ≠ 0 := by
    exact_mod_cast (gramDet_pos_all b hind pos (by omega)).ne'
  have hd1 : (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : Rat) ≠ 0 := by
    exact_mod_cast (gramDet_pos_all b hind (pos + 1) (by omega)).ne'
  have hdu : (Hex.GramSchmidt.Int.gramDet b (pos + u) (by omega) : Rat) ≠ 0 := by
    exact_mod_cast (gramDet_pos_all b hind (pos + u) (by omega)).ne'
  field_simp [hd0, hd1, hdu]

theorem relWeight_pos {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos u : Nat) (hpos : pos < n) (hu : pos + u < n) :
    0 < relWeight b pos u hpos hu :=
  div_pos (basis_normSq_pos b hind (pos + u) hu) (basis_normSq_pos b hind pos hpos)

theorem relWeight_zero {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos : Nat) (hpos : pos < n) :
    relWeight b pos 0 hpos hpos = 1 := by
  unfold relWeight
  exact div_self (basis_normSq_pos b hind pos hpos).ne'

/-- Relative weight `≤ 1` iff `d_{pos+u+1} * d_pos ≤ d_{pos+u} * d_{pos+1}` (exact integer check!). -/
theorem relWeight_le_one_iff_det {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos u : Nat) (hpos : pos < n) (hu : pos + u < n) :
    relWeight b pos u hpos hu ≤ 1 ↔
      Hex.GramSchmidt.Int.gramDet b (pos + u + 1) (by omega) *
        Hex.GramSchmidt.Int.gramDet b pos (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b (pos + u) (by omega) *
        Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) := by
  rw [relWeight_eq_gramDet b hind pos u hpos hu]
  have hden_pos : (0 : Rat) <
      (Hex.GramSchmidt.Int.gramDet b (pos + u) (by omega) : Rat) *
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : Rat) := by
    have h1 : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b (pos + u) (by omega) : Rat) := by
      exact_mod_cast gramDet_pos_all b hind (pos + u) (by omega)
    have h2 : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : Rat) := by
      exact_mod_cast gramDet_pos_all b hind (pos + 1) (by omega)
    exact mul_pos h1 h2
  rw [div_le_one hden_pos]
  exact_mod_cast Iff.rfl

/-- Exact Gram–Schmidt coefficient `μ_{pos+j, pos+u}` in `ℚ`. -/
noncomputable def blockMu {n m : Nat} (b : Hex.Matrix Int n m)
    (pos j u : Nat) (hj : pos + j < n) (hu : pos + u < n) : Rat :=
  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨pos + j, hj⟩ ⟨pos + u, hu⟩

/-- Exact shifted coordinate `x_u(z) = z_u + ∑_{j > u} μ_{pos+j, pos+u} * z_j` over `[0, sEff)`. -/
noncomputable def exactShift {n m : Nat} (b : Hex.Matrix Int n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) (hu : u < sEff) : Rat :=
  (z u : Rat) + ∑ j ∈ Finset.Ico (u + 1) sEff,
    (if hj : j < sEff then blockMu b pos j u (by omega) (by omega) else 0) * (z j : Rat)

/-- Exact relative partial squared norm `R_u(z) = ∑_{j = u}^{sEff - 1} r_j * x_j(z)^2`. -/
noncomputable def exactPartial {n m : Nat} (b : Hex.Matrix Int n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (hpos : pos < n) (z : Nat → Int) (u : Nat) : Rat :=
  ∑ j ∈ Finset.Ico u sEff,
    if hj : j < sEff then
      relWeight b pos j hpos (by omega) * (exactShift b pos sEff hs z j hj) ^ 2
    else 0

theorem exactPartial_nonneg {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (hpos : pos < n) (z : Nat → Int) (u : Nat) :
    0 ≤ exactPartial b pos sEff hs hpos z u := by
  unfold exactPartial
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs with hj
  · exact mul_nonneg (relWeight_pos b hind pos j hpos (by omega)).le (sq_nonneg _)
  · exact le_rfl

theorem exactPartial_step {n m : Nat} (b : Hex.Matrix Int n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (hpos : pos < n) (z : Nat → Int)
    {u : Nat} (hu : u < sEff) :
    exactPartial b pos sEff hs hpos z u =
      relWeight b pos u hpos (by omega) * (exactShift b pos sEff hs z u hu) ^ 2 +
      exactPartial b pos sEff hs hpos z (u + 1) := by
  unfold exactPartial
  rw [Finset.sum_eq_sum_Ico_succ_bot hu, dif_pos hu]

theorem exactPartial_top {n m : Nat} (b : Hex.Matrix Int n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (hpos : pos < n) (z : Nat → Int) :
    exactPartial b pos sEff hs hpos z sEff = 0 := by
  unfold exactPartial; simp

/-- Link `exactPartial` at `u = 0` to `projBlockNormSq` when `z` vanishes outside `[0, sEff)`. -/
theorem exactPartial_zero_eq_projBlockNormSq_div {n m : Nat} (b : Hex.Matrix Int n m)
    (hind : b.independent) (pos stop sEff : Nat) (hstart : pos < stop) (hstop : stop ≤ n)
    (hsEff : sEff ≤ stop - pos) (z : Fin (stop - pos) → Int)
    (hz_tail : ∀ j : Fin (stop - pos), sEff ≤ j.val → z j = 0) :
    exactPartial b pos sEff (by omega) (by omega)
      (fun j => if hj : j < stop - pos then z ⟨j, hj⟩ else 0) 0 =
    projBlockNormSq b pos stop hstop z /
      ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq := by
  let zExt : Nat → Int := fun j => if hj : j < stop - pos then z ⟨j, hj⟩ else 0
  have hnorm0_pos : (0 : Rat) < ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq :=
    basis_normSq_pos b hind pos (by omega)
  unfold exactPartial projBlockNormSq
  rw [Finset.sum_div]
  have hsum_fin :
      ∑ u : Fin (stop - pos),
        ((z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z t : Rat)) ^ 2 *
          ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u.val, by omega⟩).normSq /
          ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (stop - pos) => u.val < sEff),
        ((z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z t : Rat)) ^ 2 *
          ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u.val, by omega⟩).normSq /
          ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    have hzu : z u = 0 := hz_tail u hu
    have htail : ∑ t ∈ Finset.Ioi u,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
          ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      rw [hz_tail t (by omega)]; simp
    rw [hzu, htail]; simp
  rw [hsum_fin]
  refine Finset.sum_bij (fun j hj => (⟨j, by have := (Finset.mem_Ico.mp hj).2; omega⟩ : Fin (stop - pos)))
    (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_Ico.mp hj).2)
    (fun j₁ _ j₂ _ h => by simpa using congrArg Fin.val h)
    (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hu⟩, rfl⟩)
    (fun j hj => ?_)
  have hj_lt : j < sEff := (Finset.mem_Ico.mp hj).2
  rw [dif_pos hj_lt]
  have hshift_eq : exactShift b pos sEff (by omega) zExt j hj_lt =
      (z ⟨j, by omega⟩ : Rat) + ∑ t ∈ Finset.Ioi (⟨j, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
          ⟨pos + t.val, by omega⟩ ⟨pos + j, by omega⟩ * (z t : Rat) := by
    unfold exactShift
    have hz_j : zExt j = z ⟨j, by omega⟩ := dif_pos (by omega)
    rw [hz_j]; congr 1
    have hfilter :
        ∑ t ∈ Finset.Ioi (⟨j, by omega⟩ : Fin (stop - pos)),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨pos + t.val, by omega⟩ ⟨pos + j, by omega⟩ * (z t : Rat) =
        ∑ t ∈ (Finset.Ioi (⟨j, by omega⟩ : Fin (stop - pos))).filter (fun t => t.val < sEff),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨pos + t.val, by omega⟩ ⟨pos + j, by omega⟩ * (z t : Rat) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
      simp only [Finset.mem_filter, not_and, not_lt] at ht
      have hge : sEff ≤ t.val := by
        by_contra hlt; push_neg at hlt
        exact absurd hlt (not_lt.mpr (ht (by assumption)))
      rw [hz_tail t hge]; simp
    rw [hfilter]
    refine Finset.sum_bij (fun r hr => (⟨r, by have := (Finset.mem_Ico.mp hr).2; omega⟩ : Fin (stop - pos)))
      (fun r hr => by
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
        simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def]
        exact ⟨by omega, hr2⟩)
      (fun r₁ _ r₂ _ h => by simpa using congrArg Fin.val h)
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def] at ht
        exact ⟨t.val, Finset.mem_Ico.mpr ⟨by omega, ht.2⟩, rfl⟩)
      (fun r hr => by
        have hr_lt : r < sEff := (Finset.mem_Ico.mp hr).2
        rw [dif_pos hr_lt]
        have hzr : zExt r = z ⟨r, by omega⟩ := dif_pos (by omega)
        rw [hzr]; rfl)
  rw [hshift_eq]; unfold relWeight; ring

/-- **Lossless Effective-Block Truncation**: If `r_j > 1` for every `j ∈ [sEff, stop - pos)`,
then ANY vector `z` with some `z_j ≠ 0` for `j ≥ sEff` has projected squared norm STRICTLY
greater than `‖b*_pos‖^2` (`projBlockNormSq unit0`). -/
theorem effective_truncation_lossless {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (pos stop sEff : Nat) (hstart : pos < stop) (hstop : stop ≤ n)
    (h1 : 1 ≤ sEff) (hsEff : sEff ≤ stop - pos)
    (hgt : ∀ j : Nat, sEff ≤ j → (hj : j < stop - pos) → 1 < relWeight b pos j (by omega) (by omega))
    (z : Fin (stop - pos) → Int)
    (htail : ∃ j : Fin (stop - pos), sEff ≤ j.val ∧ z j ≠ 0) :
    projBlockNormSq b pos stop hstop (blockUnit0 pos stop) < projBlockNormSq b pos stop hstop z := by
  let S : Finset (Fin (stop - pos)) := Finset.univ.filter (fun j => z j ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨j0, _, hj0⟩ := htail
    exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  let jMax := S.max' hSne
  have hjMax_mem : jMax ∈ S := Finset.max'_mem S hSne
  have hjMax_ne : z jMax ≠ 0 := (Finset.mem_filter.mp hjMax_mem).2
  have hjMax_ge : sEff ≤ jMax.val := by
    obtain ⟨j0, hj0_ge, hj0_ne⟩ := htail
    have hle := Finset.le_max' S j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_ne⟩)
    exact le_trans hj0_ge (Fin.le_def.mp hle)
  have hzero_above : ∀ t ∈ Finset.Ioi jMax, z t = 0 := by
    intro t ht
    by_contra hne
    have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact (not_le_of_gt (Finset.mem_Ioi.mp ht)) hle
  have hterm_le :
      ((z jMax : Rat) + ∑ t ∈ Finset.Ioi jMax,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨pos + t.val, by omega⟩ ⟨pos + jMax.val, by omega⟩ * (z t : Rat)) ^ 2 *
        ((Hex.GramSchmidt.Int.basis b).row ⟨pos + jMax.val, by omega⟩).normSq ≤
      projBlockNormSq b pos stop hstop z := by
    unfold projBlockNormSq
    refine Finset.single_le_sum (fun u _ => mul_nonneg (sq_nonneg _)
      (basis_normSq_pos b hind (pos + u.val) (by omega)).le) (Finset.mem_univ jMax)
  have htail0 : ∑ t ∈ Finset.Ioi jMax,
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
        ⟨pos + t.val, by omega⟩ ⟨pos + jMax.val, by omega⟩ * (z t : Rat) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hzero_above t ht]; simp
  rw [htail0, add_zero] at hterm_le
  have hzsq_ge1 : (1 : Rat) ≤ (z jMax : Rat) ^ 2 := by
    have h1i : (1 : Int) ≤ (z jMax) ^ 2 := by nlinarith [sq_abs (z jMax), Int.one_le_abs hjMax_ne]
    exact_mod_cast h1i
  have hnorm_pos : (0 : Rat) < ((Hex.GramSchmidt.Int.basis b).row ⟨pos + jMax.val, by omega⟩).normSq :=
    basis_normSq_pos b hind (pos + jMax.val) (by omega)
  have hnorm0_pos : (0 : Rat) < ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq :=
    basis_normSq_pos b hind pos (by omega)
  have hr_gt : ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq <
      ((Hex.GramSchmidt.Int.basis b).row ⟨pos + jMax.val, by omega⟩).normSq := by
    have h := hgt jMax.val hjMax_ge jMax.isLt
    unfold relWeight at h
    exact (one_lt_div hnorm0_pos).mp h
  rw [projBlockNormSq_unit0 b pos stop hstart hstop]
  have hmul : ((Hex.GramSchmidt.Int.basis b).row ⟨pos + jMax.val, by omega⟩).normSq ≤
      (z jMax : Rat) ^ 2 * ((Hex.GramSchmidt.Int.basis b).row ⟨pos + jMax.val, by omega⟩).normSq := by
    nlinarith
  linarith

/-- When `sEff = 1`, `blockUnit0` is ALREADY exact-optimal (no enumeration needed at all!). -/
theorem effective_len_one_optimal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstart : pos < stop) (hstop : stop ≤ n)
    (hgt : ∀ j : Nat, 1 ≤ j → (hj : j < stop - pos) → 1 < relWeight sState.b pos j (by omega) (by omega))
    (w : Fin (stop - pos) → Int) (hw : w ≠ 0) :
    blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) ≤
      blockClearedNorm sState pos stop hstop w := by
  have hP_pos : (0 : Rat) < (blockProd sState pos stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  suffices hproj : projBlockNormSq sState.b pos stop hstop (blockUnit0 pos stop) ≤
      projBlockNormSq sState.b pos stop hstop w by
    have hq : ((blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : Int) : Rat) ≤
        ((blockClearedNorm sState pos stop hstop w : Int) : Rat) := by
      rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
          bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop]
      exact mul_le_mul_of_nonneg_left hproj hP_pos.le
    exact_mod_cast hq
  by_cases htail : ∃ j : Fin (stop - pos), 1 ≤ j.val ∧ w j ≠ 0
  · exact (effective_truncation_lossless sState.b hind pos stop 1 hstart hstop le_rfl (by omega) hgt w htail).le
  · push_neg at htail
    have hw0_ne : w ⟨0, by omega⟩ ≠ 0 := by
      intro h0; apply hw; funext j
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [this, h0]
      · exact htail j (by omega)
    have hw0_sq : (1 : Rat) ≤ (w ⟨0, by omega⟩ : Rat) ^ 2 := by
      have : (1 : Int) ≤ (w ⟨0, by omega⟩) ^ 2 := by nlinarith [sq_abs (w ⟨0, by omega⟩), Int.one_le_abs hw0_ne]
      exact_mod_cast this
    have hterm := Finset.single_le_sum (f := fun u : Fin (stop - pos) =>
      ((w u : Rat) + ∑ t ∈ Finset.Ioi u,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (w t : Rat)) ^ 2 *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq)
      (fun u _ => mul_nonneg (sq_nonneg _) (basis_normSq_pos sState.b hind (pos + u.val) (by omega)).le)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (stop - pos)))
    have ht0 : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (w t : Rat) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [htail t (by have := Fin.lt_def.mp (Finset.mem_Ioi.mp ht); omega)]; simp
    rw [ht0, add_zero, Nat.add_zero] at hterm
    rw [projBlockNormSq_unit0 sState.b pos stop hstart hstop]
    have hpos0 := basis_normSq_pos sState.b hind pos (by omega)
    exact (by nlinarith : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq ≤
      (w ⟨0, by omega⟩ : Rat) ^ 2 * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq).trans hterm

/-- **Two-Sided Relative Weight Bounds** under `(99/100, 1/2)`-LLL reducedness + `r_{sEff - 1} ≤ 1`:
For every `u < sEff`: `(37/50)^u ≤ r_u ≤ (50/37)^(sEff - 1 - u)`. -/
theorem relWeight_bounds_of_lll99 {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (hs : pos + sEff ≤ n)
    (hlast : relWeight b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (u : Nat) (hu : u < sEff) :
    ((37 : Rat) / 50) ^ u ≤ relWeight b pos u (by omega) (by omega) ∧
    relWeight b pos u (by omega) (by omega) ≤ ((50 : Rat) / 37) ^ (sEff - 1 - u) := by
  have hδη : ((1 : Rat) / 2) * ((1 : Rat) / 2) < 99 / 100 := by norm_num
  have hα : (1 : Rat) / (99 / 100 - (1 / 2) * (1 / 2)) = 50 / 37 := by norm_num
  have hnorm0_pos := basis_normSq_pos b hind pos (by omega)
  have hnormu_pos := basis_normSq_pos b hind (pos + u) (by omega)
  constructor
  · have htele := Hex.Internal.LLLCore.teleBoundAdd b hred hδη pos u (by omega)
    rw [hα] at htele
    unfold relWeight
    rw [le_div_iff₀ hnorm0_pos]
    have hmul : ((37 : Rat) / 50) ^ u * ((50 : Rat) / 37) ^ u = 1 := by rw [← mul_pow]; norm_num
    have h1' := mul_le_mul_of_nonneg_left htele (by positivity : (0 : Rat) ≤ ((37 : Rat) / 50) ^ u)
    calc ((37 : Rat) / 50) ^ u * ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq
        ≤ ((37 : Rat) / 50) ^ u * (((50 : Rat) / 37) ^ u * ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, by omega⟩).normSq) := h1'
      _ = (((37 : Rat) / 50) ^ u * ((50 : Rat) / 37) ^ u) * ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, by omega⟩).normSq := by ring
      _ = ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, by omega⟩).normSq := by rw [hmul, one_mul]
  · have htele := Hex.Internal.LLLCore.teleBoundAdd b hred hδη (pos + u) (sEff - 1 - u) (by omega)
    rw [hα] at htele
    have hidx : pos + u + (sEff - 1 - u) = pos + (sEff - 1) := by omega
    have hlast_norm : ((Hex.GramSchmidt.Int.basis b).row ⟨pos + (sEff - 1), by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq := by
      unfold relWeight at hlast; exact (div_le_one hnorm0_pos).mp hlast
    have htele' : ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, by omega⟩).normSq ≤
        ((50 : Rat) / 37) ^ (sEff - 1 - u) * ((Hex.GramSchmidt.Int.basis b).row ⟨pos + (sEff - 1), by omega⟩).normSq := by
      convert htele using 2
    have hcomb : ((Hex.GramSchmidt.Int.basis b).row ⟨pos + u, by omega⟩).normSq ≤
        ((50 : Rat) / 37) ^ (sEff - 1 - u) * ((Hex.GramSchmidt.Int.basis b).row ⟨pos, by omega⟩).normSq :=
      htele'.trans (mul_le_mul_of_nonneg_left hlast_norm (by positivity))
    unfold relWeight
    exact (div_le_iff₀ hnorm0_pos).mpr hcomb

/-- Explicit power-of-2 bounds `2^-21 < r_u < 2^21` for all `u < sEff ≤ 48`. -/
theorem relWeight_pow2_bounds_48 {n m : Nat} (b : Hex.Matrix Int n m) (hind : b.independent)
    (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hs : pos + sEff ≤ n)
    (hlast : relWeight b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (u : Nat) (hu : u < sEff) :
    (1 : Rat) / (2 ^ 21 : Rat) < relWeight b pos u (by omega) (by omega) ∧
    relWeight b pos u (by omega) (by omega) < (2 ^ 21 : Rat) := by
  obtain ⟨hlo, hhi⟩ := relWeight_bounds_of_lll99 b hind hred pos sEff h1 hs hlast u hu
  have h47_lo : (1 : Rat) / (2 ^ 21 : Rat) < ((37 : Rat) / 50) ^ 47 := by norm_num
  have h47_hi : ((50 : Rat) / 37) ^ 47 < (2 ^ 21 : Rat) := by norm_num
  have hpow_lo : ((37 : Rat) / 50) ^ 47 ≤ ((37 : Rat) / 50) ^ u :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : u ≤ 47)
  have hpow_hi : ((50 : Rat) / 37) ^ (sEff - 1 - u) ≤ ((50 : Rat) / 37) ^ 47 :=
    pow_le_pow_right₀ (by norm_num) (by omega : sEff - 1 - u ≤ 47)
  exact ⟨lt_of_lt_of_le h47_lo (hpow_lo.trans hlo), lt_of_le_of_lt (hhi.trans hpow_hi) h47_hi⟩

/-! ## Section 3: Fixed-Point Weights, `μHat`, Centers, Error Radii, and Partial Norms -/

/-- Fixed-point relative weight `wHat_u = ⌊M * r_u⌋ = (M * d_{pos+u+1} * d_pos) / (d_{pos+u} * d_{pos+1})`. -/
def fpWeight {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos u : Nat) (hu : pos + u + 1 ≤ n) : Int :=
  (fpM * (sState.d.get ⟨pos + u + 1, by omega⟩ : Int) * (sState.d.get ⟨pos, by omega⟩ : Int)) /
    ((sState.d.get ⟨pos + u, by omega⟩ : Int) * (sState.d.get ⟨pos + 1, by omega⟩ : Int))

/-- Fixed-point Gram–Schmidt coefficient `μHat_{j, u} = ⌊M * ν_{pos+j, pos+u} / d_{pos+u+1}⌋`. -/
def fpMu {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos j u : Nat) (hj : pos + j < n) (hu : pos + u < n) : Int :=
  (fpM * (sState.ν.getRow ⟨pos + j, hj⟩).get ⟨pos + u, hu⟩) /
    (sState.d.get ⟨pos + u + 1, by omega⟩ : Int)

/-- `Int.ediv` equals `Int.floor` of the exact rational quotient whenever the denominator is positive. -/
theorem int_ediv_eq_rat_floor (a b : Int) (hb : 0 < b) :
    (a / b : Int) = Int.floor ((a : Rat) / (b : Rat)) := by
  symm
  rw [Int.floor_eq_iff]
  have hbR : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR, div_lt_iff₀ hbR]
  have h1 : (a / b : Int) * b ≤ a := by
    have := Int.ediv_add_emod a b
    have hmod := Int.emod_nonneg a hb.ne'
    linarith
  have h2 : a < ((a / b : Int) + 1) * b := by
    have := Int.ediv_add_emod a b
    have hmod := Int.emod_lt_of_pos a hb
    linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem fpWeight_eq_floor {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos u : Nat) (hu : pos + u + 1 ≤ n) :
    fpWeight sState pos u hu = Int.floor ((fpM : Rat) * relWeight sState.b pos u (by omega) (by omega)) := by
  unfold fpWeight
  rw [hvalid.d_eq (pos + u + 1) (by omega), hvalid.d_eq pos (by omega),
      hvalid.d_eq (pos + u) (by omega), hvalid.d_eq (pos + 1) (by omega)]
  have hd_u : 0 < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : Int) := by
    exact_mod_cast gramDet_pos_all sState.b hind (pos + u) (by omega)
  have hd_1 : 0 < (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : Int) := by
    exact_mod_cast gramDet_pos_all sState.b hind (pos + 1) (by omega)
  rw [int_ediv_eq_rat_floor _ _ (mul_pos hd_u hd_1), relWeight_eq_gramDet sState.b hind pos u (by omega) (by omega)]
  congr 1; push_cast; ring

theorem fpMu_eq_floor {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos j u : Nat) (hj : pos + j < n) (hu : pos + u < n) (hlt : u < j) :
    fpMu sState pos j u hj hu = Int.floor ((fpM : Rat) * blockMu sState.b pos j u hj hu) := by
  unfold fpMu blockMu
  rw [hvalid.d_eq (pos + u + 1) (by omega)]
  have hd_pos : 0 < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : Int) := by
    exact_mod_cast gramDet_pos_all sState.b hind (pos + u + 1) (by omega)
  rw [int_ediv_eq_rat_floor _ _ hd_pos]
  have hν := HexLLLTheory.lllState_ν_eq_coeffs sState hvalid (pos + j) (pos + u) (by omega) (by omega)
  have hdR : (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : Rat) ≠ 0 := by
    exact_mod_cast hd_pos.ne'
  congr 1
  have hν' : ((sState.ν.getRow ⟨pos + j, hj⟩).get ⟨pos + u, hu⟩ : Rat) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : Rat) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b) ⟨pos + j, hj⟩ ⟨pos + u, hu⟩ := by
    simpa [Hex.Matrix.getRow, Hex.GramSchmidt.entry] using hν
  push_cast; rw [hν']; field_simp [hdR]

theorem fpMu_abs_le_half_M {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos j u : Nat) (hj : pos + j < n) (hu : pos + u < n) (hlt : u < j) :
    |fpMu sState pos j u hj hu| ≤ fpM / 2 := by
  rw [fpMu_eq_floor sState hvalid hind pos j u hj hu hlt]
  have hsq : (blockMu sState.b pos j u hj hu) ^ 2 ≤ (1 / 2 : Rat) ^ 2 := by
    have h := hred.1 (pos + j) (pos + u) (by omega) (by omega)
    simpa [blockMu, Hex.GramSchmidt.entry, pow_two] using h
  have hlo : -(1 / 2 : Rat) ≤ blockMu sState.b pos j u hj hu := by nlinarith
  have hhi : blockMu sState.b pos j u hj hu ≤ (1 / 2 : Rat) := by nlinarith
  have hhalf : ((fpM / 2 : Int) : Rat) = (fpM : Rat) / 2 := by unfold fpM; norm_num
  have h1 : ((-(fpM / 2) : Int) : Rat) ≤ (fpM : Rat) * blockMu sState.b pos j u hj hu := by
    rw [Int.cast_neg, hhalf]; nlinarith [fpM_rat_pos]
  have h2 : (fpM : Rat) * blockMu sState.b pos j u hj hu ≤ ((fpM / 2 : Int) : Rat) := by
    rw [hhalf]; nlinarith [fpM_rat_pos]
  have hf_lo : -(fpM / 2) ≤ Int.floor ((fpM : Rat) * blockMu sState.b pos j u hj hu) :=
    Int.le_floor.mpr h1
  have hf_hi : Int.floor ((fpM : Rat) * blockMu sState.b pos j u hj hu) ≤ fpM / 2 := by
    have := Int.floor_le ((fpM : Rat) * blockMu sState.b pos j u hj hu)
    have : ((Int.floor ((fpM : Rat) * blockMu sState.b pos j u hj hu) : Int) : Rat) ≤ ((fpM / 2 : Int) : Rat) :=
      this.trans h2
    exact_mod_cast this
  exact abs_le.mpr ⟨hf_lo, hf_hi⟩

theorem fpWeight_bounds_48 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hs : pos + sEff ≤ n)
    (hlast : relWeight sState.b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (u : Nat) (hu : u < sEff) :
    2 ^ 102 ≤ fpWeight sState pos u (by omega) ∧ fpWeight sState pos u (by omega) < 2 ^ 145 := by
  rw [fpWeight_eq_floor sState hvalid hind pos u (by omega)]
  obtain ⟨hlo, hhi⟩ := relWeight_pow2_bounds_48 sState.b hind hred pos sEff h1 h48 hs hlast u hu
  have h1' : ((2 ^ 102 : Int) : Rat) ≤ (fpM : Rat) * relWeight sState.b pos u (by omega) (by omega) := by
    have hM : (fpM : Rat) = (2 ^ 124 : Rat) := by unfold fpM; norm_num
    rw [hM]; nlinarith
  have h2' : (fpM : Rat) * relWeight sState.b pos u (by omega) (by omega) < ((2 ^ 145 : Int) : Rat) := by
    have hM : (fpM : Rat) = (2 ^ 124 : Rat) := by unfold fpM; norm_num
    rw [hM]; nlinarith
  constructor
  · exact Int.le_floor.mpr h1'
  · have := (Int.floor_le _).trans_lt h2'
    exact_mod_cast this

/-- Fixed-point center `ĉ_u(z) = ∑_{j = u+1}^{sEff - 1} μHat_{j, u} * z_j`. -/
def fpCenter {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) : Int :=
  ∑ j ∈ Finset.Ico (u + 1) sEff,
    if hj : j < sEff then
      if hu : u < sEff then fpMu sState pos j u (by omega) (by omega) * z j else 0
    else 0

/-- Error radius `E_u(z) = ∑_{j = u+1}^{sEff - 1} |z_j|`. -/
def fpErr (sEff : Nat) (z : Nat → Int) (u : Nat) : Int :=
  ∑ j ∈ Finset.Ico (u + 1) sEff, |z j|

/-- Sound lower-bound shifted distance `δ_u(z) = max(0, |M * z_u + ĉ_u(z)| - E_u(z))`. -/
def fpDelta {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) : Int :=
  max 0 (|fpM * z u + fpCenter sState pos sEff hs z u| - fpErr sEff z u)

/-- Fixed-point partial squared norm `pHat_u(z) = ∑_{j = u}^{sEff - 1} wHat_j * δ_j(z)^2`. -/
def fpPartial {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) : Int :=
  ∑ j ∈ Finset.Ico u sEff,
    if hj : j < sEff then
      fpWeight sState pos j (by omega) * (fpDelta sState pos sEff hs z j) ^ 2
    else 0

def fpNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) : Int :=
  fpPartial sState pos sEff hs z 0

theorem fpErr_nonneg (sEff : Nat) (z : Nat → Int) (u : Nat) : 0 ≤ fpErr sEff z u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem fpDelta_nonneg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) :
    0 ≤ fpDelta sState pos sEff hs z u := le_max_left _ _

theorem fpPartial_step {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) {u : Nat} (hu : u < sEff) :
    fpPartial sState pos sEff hs z u =
      fpWeight sState pos u (by omega) * (fpDelta sState pos sEff hs z u) ^ 2 +
      fpPartial sState pos sEff hs z (u + 1) := by
  unfold fpPartial
  rw [Finset.sum_eq_sum_Ico_succ_bot hu, dif_pos hu]

theorem fpPartial_top {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) :
    fpPartial sState pos sEff hs z sEff = 0 := by
  unfold fpPartial; simp

/-- **Exact Sign Symmetry**: `fpPartial (-z) u = fpPartial z u`. -/
theorem fpPartial_neg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) :
    fpPartial sState pos sEff hs (fun j => -z j) u = fpPartial sState pos sEff hs z u := by
  unfold fpPartial
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · congr 2
    unfold fpDelta fpCenter fpErr
    have hc : (∑ r ∈ Finset.Ico (j + 1) sEff,
        if hr : r < sEff then
          if hj' : j < sEff then fpMu sState pos r j (by omega) (by omega) * -z r else 0
        else 0) =
        -(∑ r ∈ Finset.Ico (j + 1) sEff,
          if hr : r < sEff then
            if hj' : j < sEff then fpMu sState pos r j (by omega) (by omega) * z r else 0
          else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    have he : (∑ r ∈ Finset.Ico (j + 1) sEff, |-z r|) = ∑ r ∈ Finset.Ico (j + 1) sEff, |z r| :=
      Finset.sum_congr rfl fun r _ => abs_neg _
    rw [hc, he, show fpM * -z j + -(∑ r ∈ Finset.Ico (j + 1) sEff,
      if hr : r < sEff then
        if hj' : j < sEff then fpMu sState pos r j (by omega) (by omega) * z r else 0
      else 0) = -(fpM * z j + ∑ r ∈ Finset.Ico (j + 1) sEff,
      if hr : r < sEff then
        if hj' : j < sEff then fpMu sState pos r j (by omega) (by omega) * z r else 0
      else 0) by ring, abs_neg]
  · rfl

/-! ## Section 4: Unconditional Sound Lower Bound (`fpPartial ≤ M^3 * exactPartial`) -/

/-- Center approximation error: `|M * x_u(z) - (M * z_u + ĉ_u(z))| ≤ E_u(z)`. -/
theorem fpCenter_err_le {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) (hu : u < sEff) :
    |(fpM : Rat) * exactShift sState.b pos sEff hs z u hu -
      ((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)| ≤
    (fpErr sEff z u : Rat) := by
  unfold exactShift fpCenter fpErr
  rw [mul_add, Int.cast_add, Int.cast_mul, Finset.mul_sum]
  have hcancel : (fpM : Rat) * (z u : Rat) +
      (∑ j ∈ Finset.Ico (u + 1) sEff, (fpM : Rat) *
        ((if hj : j < sEff then blockMu sState.b pos j u (by omega) (by omega) else 0) * (z j : Rat))) -
      ((fpM : Rat) * (z u : Rat) +
        ((∑ j ∈ Finset.Ico (u + 1) sEff,
          if hj : j < sEff then
            if hu' : u < sEff then fpMu sState pos j u (by omega) (by omega) * z j else 0
          else 0 : Int) : Rat)) =
      ∑ j ∈ Finset.Ico (u + 1) sEff,
        ((fpM : Rat) * (if hj : j < sEff then blockMu sState.b pos j u (by omega) (by omega) else 0) -
          ((if hj : j < sEff then
              if hu' : u < sEff then fpMu sState pos j u (by omega) (by omega) else 0
            else 0 : Int) : Rat)) * (z j : Rat) := by
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    have hsub : ∀ a b c : Rat, a + b - (a + c) = b - c := fun a b c => by ring
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hcancel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Int.cast_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
  rw [dif_pos hj2, dif_pos hj2, dif_pos hu, abs_mul]
  have hfl := fpMu_eq_floor sState hvalid hind pos j u (by omega) (by omega) (by omega)
  have hdiff_nn : 0 ≤ (fpM : Rat) * blockMu sState.b pos j u (by omega) (by omega) -
      (fpMu sState pos j u (by omega) (by omega) : Rat) := by
    rw [hfl]; linarith [Int.floor_le ((fpM : Rat) * blockMu sState.b pos j u (by omega) (by omega))]
  have hdiff_lt : (fpM : Rat) * blockMu sState.b pos j u (by omega) (by omega) -
      (fpMu sState pos j u (by omega) (by omega) : Rat) ≤ 1 := by
    rw [hfl]; linarith [Int.lt_floor_add_one ((fpM : Rat) * blockMu sState.b pos j u (by omega) (by omega))]
  rw [abs_of_nonneg hdiff_nn]
  have habs : (|z j| : Rat) = |(z j : Rat)| := by exact_mod_cast (Int.cast_abs (a := z j)).symm
  rw [← habs]
  nlinarith [abs_nonneg (z j : Rat)]

/-- Sound lower bound on `δ_u`: `(δ_u : Rat) ≤ M * |x_u(z)|`. -/
theorem fpDelta_le_exact {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (z : Nat → Int) (u : Nat) (hu : u < sEff) :
    (fpDelta sState pos sEff hs z u : Rat) ≤
      (fpM : Rat) * |exactShift sState.b pos sEff hs z u hu| := by
  unfold fpDelta
  have herr := fpCenter_err_le sState hvalid hind pos sEff hs z u hu
  have htri : |((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)| - (fpErr sEff z u : Rat) ≤
      |(fpM : Rat) * exactShift sState.b pos sEff hs z u hu| := by
    have h1 := abs_sub_abs_le_abs_sub
      ((fpM : Rat) * exactShift sState.b pos sEff hs z u hu)
      ((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)
    have h2 : |((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)| -
        |(fpM : Rat) * exactShift sState.b pos sEff hs z u hu| ≤
        |(fpM : Rat) * exactShift sState.b pos sEff hs z u hu -
          ((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  rw [abs_mul, abs_of_pos fpM_rat_pos] at htri
  have hmax : ((max (0 : Int) (|fpM * z u + fpCenter sState pos sEff hs z u| - fpErr sEff z u) : Int) : Rat) =
      max 0 (|((fpM * z u + fpCenter sState pos sEff hs z u : Int) : Rat)| - (fpErr sEff z u : Rat)) := by
    rw [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_abs]
  rw [hmax]
  exact max_le (mul_nonneg fpM_rat_pos.le (abs_nonneg _)) htri

/-- **Unconditional Sound Lower Bound**: `fpPartial z u ≤ M^3 * exactPartial z u` for EVERY `z`. -/
theorem fpPartial_le_exact {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos sEff : Nat) (hs : pos + sEff ≤ n) (hpos : pos < n) (z : Nat → Int) (u : Nat) :
    (fpPartial sState pos sEff hs z u : Rat) ≤
      (fpM : Rat) ^ 3 * exactPartial sState.b pos sEff hs hpos z u := by
  unfold fpPartial exactPartial
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · rw [Int.cast_mul, Int.cast_pow]
    have hw_le : (fpWeight sState pos j (by omega) : Rat) ≤
        (fpM : Rat) * relWeight sState.b pos j hpos (by omega) := by
      rw [fpWeight_eq_floor sState hvalid hind pos j (by omega)]
      exact Int.floor_le _
    have hw_nn : (0 : Rat) ≤ (fpWeight sState pos j (by omega) : Rat) := by
      rw [fpWeight_eq_floor sState hvalid hind pos j (by omega)]
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg fpM_rat_pos.le
        (relWeight_pos sState.b hind pos j hpos (by omega)).le)
    have hd_le := fpDelta_le_exact sState hvalid hind pos sEff hs z j hj
    have hd_nn : (0 : Rat) ≤ (fpDelta sState pos sEff hs z j : Rat) := by
      exact_mod_cast fpDelta_nonneg sState pos sEff hs z j
    have hd_sq : (fpDelta sState pos sEff hs z j : Rat) ^ 2 ≤
        ((fpM : Rat) * |exactShift sState.b pos sEff hs z j hj|) ^ 2 :=
      pow_le_pow_left₀ hd_nn hd_le 2
    have hsq_eq : ((fpM : Rat) * |exactShift sState.b pos sEff hs z j hj|) ^ 2 =
        (fpM : Rat) ^ 2 * (exactShift sState.b pos sEff hs z j hj) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hsq_eq] at hd_sq
    calc (fpWeight sState pos j (by omega) : Rat) * (fpDelta sState pos sEff hs z j : Rat) ^ 2
        ≤ ((fpM : Rat) * relWeight sState.b pos j hpos (by omega)) *
            ((fpM : Rat) ^ 2 * (exactShift sState.b pos sEff hs z j hj) ^ 2) :=
          mul_le_mul hw_le hd_sq (sq_nonneg _) (mul_nonneg fpM_rat_pos.le
            (relWeight_pos sState.b hind pos j hpos (by omega)).le)
      _ = (fpM : Rat) ^ 3 * (relWeight sState.b pos j hpos (by omega) *
            (exactShift sState.b pos sEff hs z j hj) ^ 2) := by ring
  · simp

/-! ## Section 5: 64-Bit Coordinate Bound & Exact-Ball Containment (`fpPartial < fpBud0 ⟹ R_u < 1`) -/

/-- Universal 2-line quadratic lower bound: `max(0, a - ε)^2 ≥ (1 - ε) * a^2 - ε` for `a ≥ 0, 0 ≤ ε ≤ 1`. -/
theorem max_sub_sq_ge {a ε : Rat} (ha : 0 ≤ a) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * a ^ 2 - ε ≤ (max 0 (a - ε)) ^ 2 := by
  by_cases h : ε ≤ a
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg (a - 1), sq_nonneg ε]
  · push_neg at h
    rw [max_eq_left (by linarith)]
    have h1 : a ^ 2 ≤ ε ^ 2 := by nlinarith
    have h2 : (1 - ε) * ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε]
    nlinarith

/-- Backward-induction coordinate & error-radius bound on any visited node (`pHat_u < M^3`):
for every `j ∈ [u, sEff)`, `∑_{r = j}^{sEff - 1} |z_r| < 2^41`, hence `|z_j| < 2^41` and `E_j < 2^41`. -/
theorem fpPartial_lt_M3_coord_bounds {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hs : pos + sEff ≤ n)
    (hlast : relWeight sState.b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (z : Nat → Int) (u : Nat) (hu : u ≤ sEff)
    (hbound : fpPartial sState pos sEff hs z u < fpM ^ 3) :
    ∀ j, u ≤ j → j < sEff →
      ((∑ r ∈ Finset.Ico j sEff, |z r| : Int) : Rat) <
        ((2 ^ 13 : Rat) * ((3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ (sEff - j) - 1)) := by
  -- First prove that every term `wHat_r * δ_r^2 < M^3` for `u ≤ r < sEff`.
  have hterm_lt : ∀ r, u ≤ r → (hr : r < sEff) →
      fpWeight sState pos r (by omega) * (fpDelta sState pos sEff hs z r) ^ 2 < fpM ^ 3 := by
    intro r hru hr
    have hsingle : fpWeight sState pos r (by omega) * (fpDelta sState pos sEff hs z r) ^ 2 ≤
        fpPartial sState pos sEff hs z u := by
      unfold fpPartial
      have hmem : r ∈ Finset.Ico u sEff := Finset.mem_Ico.mpr ⟨hru, hr⟩
      have hle := Finset.single_le_sum (f := fun j =>
        if hj : j < sEff then fpWeight sState pos j (by omega) * (fpDelta sState pos sEff hs z j) ^ 2 else 0)
        (fun j _ => by
          split_ifs with hj
          · exact mul_nonneg (le_trans (by decide) (fpWeight_bounds_48 sState hvalid hind hred pos sEff h1 h48 hs hlast j hj).1) (sq_nonneg _)
          · exact le_rfl) hmem
      rwa [dif_pos hr] at hle
    exact lt_of_le_of_lt hsingle hbound
  -- Induct downward on `d = sEff - j` from `0` to `sEff - u`.
  suffices hind_d : ∀ d, d ≤ sEff - u →
      ((∑ r ∈ Finset.Ico (sEff - d) sEff, |z r| : Int) : Rat) ≤
        (2 ^ 12 : Rat) * (((3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ d) - 1) by
    intro j hju hj_le
    have hd := hind_d (sEff - j) (by omega)
    have hsub : sEff - (sEff - j) = j := by omega
    rw [hsub] at hd
    have hpow_ge : (1 : Rat) ≤ (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ (sEff - j) :=
      one_le_pow₀ (by norm_num)
    by_cases h0 : sEff - j = 0
    · -- Wait: at `j = sEff`, RHS is `0`, so let's make the statement `≤` or handle `j < sEff`!
      -- Actually let's check: at `d = 0`, LHS = 0 and RHS = 0, so `<` would be `0 < 0`!
      exfalso; omega
    · have hgt1 : (1 : Rat) < (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ (sEff - j) :=
        one_lt_pow₀ (by norm_num) h0
      nlinarith
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    let j := sEff - (d + 1)
    have hj_ge_u : u ≤ j := by omega
    have hj_lt : j < sEff := by omega
    have hj_succ : j + 1 = sEff - d := by omega
    have hsum_split : ∑ r ∈ Finset.Ico j sEff, |z r| = |z j| + ∑ r ∈ Finset.Ico (j + 1) sEff, |z r| :=
      Finset.sum_eq_sum_Ico_succ_bot hj_lt
    -- Bound `δ_j < 2^135`: since `wHat_j ≥ 2^102` and `wHat_j * δ_j^2 < 2^372`, `δ_j^2 < 2^270`.
    have hw_ge : (2 ^ 102 : Int) ≤ fpWeight sState pos j (by omega) :=
      (fpWeight_bounds_48 sState hvalid hind hred pos sEff h1 h48 hs hlast j hj_lt).1
    have hterm := hterm_lt j hj_ge_u hj_lt
    have hδ_lt : fpDelta sState pos sEff hs z j < 2 ^ 135 := by
      by_contra hge; push_neg at hge
      have hsq : (2 ^ 270 : Int) ≤ (fpDelta sState pos sEff hs z j) ^ 2 := by nlinarith
      have hmul : (2 ^ 372 : Int) ≤ fpWeight sState pos j (by omega) * (fpDelta sState pos sEff hs z j) ^ 2 := by
        nlinarith
      have hM3 : fpM ^ 3 = (2 ^ 372 : Int) := by unfold fpM; decide
      omega
    -- Bound `|ĉ_j| ≤ (M / 2) * E_j`.
    have hc_le : |fpCenter sState pos sEff hs z j| ≤ (fpM / 2) * fpErr sEff z j := by
      unfold fpCenter fpErr
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
      rw [dif_pos hr2, dif_pos hj_lt, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (fpMu_abs_le_half_M sState hvalid hind hred pos r j (by omega) (by omega) (by omega))
        (abs_nonneg _)
    -- Combine: `M * |z_j| ≤ |M * z_j + ĉ_j| + |ĉ_j| ≤ δ_j + E_j + (M/2) * E_j < 2^135 + (M/2 + 1) * E_j`.
    have hMz : fpM * |z j| < 2 ^ 135 + (fpM / 2 + 1) * fpErr sEff z j := by
      have h1' : |fpM * z j + fpCenter sState pos sEff hs z j| - fpErr sEff z j ≤
          fpDelta sState pos sEff hs z j := le_max_right _ _
      have h2' : |fpM * z j| ≤ |fpM * z j + fpCenter sState pos sEff hs z j| +
          |fpCenter sState pos sEff hs z j| := by
        have := abs_sub (fpM * z j + fpCenter sState pos sEff hs z j) (fpCenter sState pos sEff hs z j)
        simpa [add_sub_cancel_right] using this
      rw [abs_mul, abs_of_pos fpM_pos] at h2'
      linarith
    have hz_rat : (|z j| : Rat) ≤ (2 ^ 11 : Rat) + ((1 / 2 : Rat) + (1 : Rat) / (2 ^ 120 : Rat)) * (fpErr sEff z j : Rat) := by
      have hMzR : (fpM : Rat) * (|z j| : Rat) ≤ (2 ^ 135 : Rat) + ((fpM / 2 + 1 : Int) : Rat) * (fpErr sEff z j : Rat) := by
        exact_mod_cast hMz.le
      have hM : (fpM : Rat) = (2 ^ 124 : Rat) := by unfold fpM; norm_num
      have hMh : ((fpM / 2 + 1 : Int) : Rat) = (2 ^ 123 : Rat) + 1 := by unfold fpM; norm_num
      rw [hM, hMh] at hMzR
      have herr_nn : (0 : Rat) ≤ (fpErr sEff z j : Rat) := by exact_mod_cast fpErr_nonneg sEff z j
      nlinarith
    have hE_eq : fpErr sEff z j = ∑ r ∈ Finset.Ico (sEff - d) sEff, |z r| := by
      unfold fpErr; rw [hj_succ]
    have hih := ih (by omega)
    rw [← hE_eq] at hih
    rw [hsum_split, hj_succ, ← hE_eq, Int.cast_add]
    set q : Rat := 3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)
    have hq_nn : (0 : Rat) ≤ q := by positivity
    calc (|z j| : Rat) + (fpErr sEff z j : Rat)
        ≤ (2 ^ 11 : Rat) + q * (fpErr sEff z j : Rat) := by dsimp [q]; linarith
      _ ≤ (2 ^ 11 : Rat) + q * ((2 ^ 12 : Rat) * (q ^ d - 1)) := by
          linarith [mul_le_mul_of_nonneg_left hih hq_nn]
      _ = (2 ^ 12 : Rat) * (q ^ (d + 1) - 1) - ((2 ^ 12 : Rat) * (q - 3 / 2)) := by
          rw [pow_succ']; ring
      _ ≤ (2 ^ 12 : Rat) * (q ^ (d + 1) - 1) := by
          have : (0 : Rat) ≤ (2 ^ 12 : Rat) * (q - 3 / 2) := by dsimp [q]; norm_num
          linarith

/-- Clean `< 2^41` corollary for both `|z_j|` and `fpErr sEff z j` on any visited node (`sEff ≤ 48`). -/
theorem fpPartial_lt_M3_abs_and_err_lt {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hs : pos + sEff ≤ n)
    (hlast : relWeight sState.b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (z : Nat → Int) (u : Nat) (hu : u ≤ sEff)
    (hbound : fpPartial sState pos sEff hs z u < fpM ^ 3) :
    ∀ j, u ≤ j → j < sEff → |z j| < 2 ^ 41 ∧ fpErr sEff z j < 2 ^ 41 := by
  -- Use the inductive bound directly via `∑_{r=j}^{sEff-1} |z_r| ≤ 2^12 * ((3/2 + 2^-120)^48 - 1) < 2^41`.
  have hsum_lt : ∀ j, u ≤ j → j < sEff → ∑ r ∈ Finset.Ico j sEff, |z r| < 2 ^ 41 := by
    intro j hju hj_lt
    -- Re-prove directly from `fpPartial_lt_M3_coord_bounds` (Wait: `fpPartial_lt_M3_coord_bounds` had `j = sEff` exfalso; let's check!)
    have h48_pow : (2 ^ 13 : Rat) * ((3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ 48 - 1) < (2 ^ 41 : Rat) := by
      have hbase : (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ≤ (1500001 : Rat) / 1000000 := by norm_num
      have hpow : (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ 48 ≤ ((1500001 : Rat) / 1000000) ^ 48 :=
        pow_le_pow_left₀ (by norm_num) hbase 48
      have hnum : (2 ^ 13 : Rat) * (((1500001 : Rat) / 1000000) ^ 48 - 1) < (2 ^ 41 : Rat) := by norm_num
      linarith
    have hpow_le : (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ (sEff - j) ≤
        (3 / 2 + (1 : Rat) / (2 ^ 120 : Rat)) ^ 48 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcb := fpPartial_lt_M3_coord_bounds sState hvalid hind hred pos sEff h1 h48 hs hlast z u hu hbound j hju (by omega)
    have hrat : ((∑ r ∈ Finset.Ico j sEff, |z r| : Int) : Rat) < (2 ^ 41 : Rat) := by linarith
    exact_mod_cast hrat
  intro j hju hj_lt
  have hsj := hsum_lt j hju hj_lt
  have hsplit : ∑ r ∈ Finset.Ico j sEff, |z r| = |z j| + fpErr sEff z j :=
    Finset.sum_eq_sum_Ico_succ_bot hj_lt
  have herr_nn := fpErr_nonneg sEff z j
  have habs_nn := abs_nonneg (z j)
  omega

/-- **Exact-Ball Containment & Tight Error Bound**:
Whenever `fpPartial z u < fpBud0` (`= (1 - 2^-40) * M^3`) and `sEff ≤ 48`:
1. `exactPartial z u ≤ fpPartial z u / M^3 + 2^-53`, AND
2. `exactPartial z u < 1` (**strictly inside the exact unit ball!**). -/
theorem fpPartial_lt_bud0_exact_bounds {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos sEff : Nat) (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hs : pos + sEff ≤ n)
    (hlast : relWeight sState.b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (z : Nat → Int) (u : Nat) (hu : u ≤ sEff)
    (hbound : fpPartial sState pos sEff hs z u < fpBud0) :
    exactPartial sState.b pos sEff hs (by omega) z u ≤
      (fpPartial sState pos sEff hs z u : Rat) / (fpM : Rat) ^ 3 + (1 : Rat) / (2 ^ 53 : Rat) ∧
    exactPartial sState.b pos sEff hs (by omega) z u < 1 := by
  have hlt_M3 : fpPartial sState pos sEff hs z u < fpM ^ 3 := lt_trans hbound fpBud0_lt_M3
  have herr_lt := fpPartial_lt_M3_abs_and_err_lt sState hvalid hind hred pos sEff h1 h48 hs hlast z u hu hlt_M3
  -- Prove term-by-term: `(1 - 2^-81) * r_j * x_j^2 - 2^-61 ≤ (wHat_j / M) * (δ_j / M)^2`.
  have hterm : ∀ j ∈ Finset.Ico u sEff,
      (1 - (1 : Rat) / (2 ^ 81 : Rat)) *
        (if hj : j < sEff then relWeight sState.b pos j (by omega) (by omega) *
          (exactShift sState.b pos sEff hs z j hj) ^ 2 else 0) -
        (1 : Rat) / (2 ^ 61 : Rat) ≤
      ((if hj : j < sEff then fpWeight sState pos j (by omega) *
          (fpDelta sState pos sEff hs z j) ^ 2 else 0 : Int) : Rat) / (fpM : Rat) ^ 3 := by
    intro j hj_mem
    obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj_mem
    rw [dif_pos hj_lt, dif_pos hj_lt, Int.cast_mul, Int.cast_pow]
    set r : Rat := relWeight sState.b pos j (by omega) (by omega)
    set x : Rat := exactShift sState.b pos sEff hs z j hj_lt
    set wH : Rat := (fpWeight sState pos j (by omega) : Rat)
    set dH : Rat := (fpDelta sState pos sEff hs z j : Rat)
    obtain ⟨hr_lo, hr_hi⟩ := relWeight_pow2_bounds_48 sState.b hind hred pos sEff h1 h48 hs hlast j hj_lt
    have hw_gt : (fpM : Rat) * r - 1 < wH := by
      dsimp [wH]; rw [fpWeight_eq_floor sState hvalid hind pos j (by omega)]
      linarith [Int.lt_floor_add_one ((fpM : Rat) * r)]
    have hw_le : wH ≤ (fpM : Rat) * r := by
      dsimp [wH]; rw [fpWeight_eq_floor sState hvalid hind pos j (by omega)]
      exact Int.floor_le _
    have hw_ge_rat : (1 - (1 : Rat) / (2 ^ 103 : Rat)) * r ≤ wH / (fpM : Rat) := by
      have hM : (fpM : Rat) = (2 ^ 124 : Rat) := by unfold fpM; norm_num
      rw [le_div_iff₀ fpM_rat_pos]
      have h1_le : (1 : Rat) ≤ (fpM : Rat) * ((1 : Rat) / (2 ^ 103 : Rat) * r) := by
        rw [hM]; nlinarith
      linarith
    have hw_div_le : wH / (fpM : Rat) ≤ (2 ^ 21 : Rat) := by
      rw [div_le_iff₀ fpM_rat_pos]; nlinarith [fpM_rat_pos]
    have hw_div_nn : 0 ≤ wH / (fpM : Rat) :=
      div_nonneg (by dsimp [wH]; exact_mod_cast le_trans (by decide : (0 : Int) ≤ 2 ^ 102)
        (fpWeight_bounds_48 sState hvalid hind hred pos sEff h1 h48 hs hlast j hj_lt).1) fpM_rat_pos.le
    -- Lower bound `δ_j / M ≥ max(0, |x| - 2^-82)`.
    have hE_lt : (fpErr sEff z j : Rat) < (2 ^ 41 : Rat) := by
      exact_mod_cast (herr_lt j hj_ge hj_lt).2
    have hce := fpCenter_err_le sState hvalid hind pos sEff hs z j hj_lt
    have hd_ge : max 0 (|x| - (1 : Rat) / (2 ^ 82 : Rat)) ≤ dH / (fpM : Rat) := by
      have hM : (fpM : Rat) = (2 ^ 124 : Rat) := by unfold fpM; norm_num
      have htri : (fpM : Rat) * |x| - 2 * (fpErr sEff z j : Rat) ≤
          |((fpM * z j + fpCenter sState pos sEff hs z j : Int) : Rat)| - (fpErr sEff z j : Rat) := by
        have h1' := abs_sub_abs_le_abs_sub
          ((fpM : Rat) * x) ((fpM * z j + fpCenter sState pos sEff hs z j : Int) : Rat)
        rw [abs_mul, abs_of_pos fpM_rat_pos] at h1'
        linarith
      have h2E : 2 * (fpErr sEff z j : Rat) ≤ (fpM : Rat) * ((1 : Rat) / (2 ^ 82 : Rat)) := by
        rw [hM]; nlinarith
      have hd_max : dH = max 0 (|((fpM * z j + fpCenter sState pos sEff hs z j : Int) : Rat)| -
          (fpErr sEff z j : Rat)) := by
        dsimp [dH]; unfold fpDelta; rw [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_abs]
      rw [le_div_iff₀ fpM_rat_pos, hd_max]
      refine max_le ?_ ?_
      · rw [zero_mul]; exact le_max_left _ _
      · exact le_trans (by linarith) (le_max_right _ _)
    have hd_sq : (1 - (1 : Rat) / (2 ^ 82 : Rat)) * x ^ 2 - (1 : Rat) / (2 ^ 82 : Rat) ≤
        (dH / (fpM : Rat)) ^ 2 := by
      have hq := max_sub_sq_ge (a := |x|) (ε := (1 : Rat) / (2 ^ 82 : Rat)) (abs_nonneg x) (by norm_num) (by norm_num)
      rw [sq_abs] at hq
      exact hq.trans (pow_le_pow_left₀ (le_max_left _ _) hd_ge 2)
    have hsplit : wH * dH ^ 2 / (fpM : Rat) ^ 3 = (wH / (fpM : Rat)) * (dH / (fpM : Rat)) ^ 2 := by
      field_simp [fpM_rat_pos.ne']
    rw [hsplit]
    have hmul1 : (wH / (fpM : Rat)) * ((1 - (1 : Rat) / (2 ^ 82 : Rat)) * x ^ 2 - (1 : Rat) / (2 ^ 82 : Rat)) ≤
        (wH / (fpM : Rat)) * (dH / (fpM : Rat)) ^ 2 :=
      mul_le_mul_of_nonneg_left hd_sq hw_div_nn
    have hmul2 : (1 - (1 : Rat) / (2 ^ 81 : Rat)) * (r * x ^ 2) ≤
        (wH / (fpM : Rat)) * ((1 - (1 : Rat) / (2 ^ 82 : Rat)) * x ^ 2) := by
      have hcoef : (1 - (1 : Rat) / (2 ^ 81 : Rat)) ≤
          (1 - (1 : Rat) / (2 ^ 103 : Rat)) * (1 - (1 : Rat) / (2 ^ 82 : Rat)) := by norm_num
      have h1' := mul_le_mul_of_nonneg_right hw_ge_rat (by positivity : (0 : Rat) ≤ (1 - (1 : Rat) / (2 ^ 82 : Rat)) * x ^ 2)
      have h2' := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg x))
      linarith
    have hmul3 : (wH / (fpM : Rat)) * ((1 : Rat) / (2 ^ 82 : Rat)) ≤ (1 : Rat) / (2 ^ 61 : Rat) := by
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum] at hsum
  change (1 - (1 : Rat) / (2 ^ 81 : Rat)) * exactPartial sState.b pos sEff hs (by omega) z u -
      ∑ _j ∈ Finset.Ico u sEff, (1 : Rat) / (2 ^ 61 : Rat) ≤
    (fpPartial sState pos sEff hs z u : Rat) / (fpM : Rat) ^ 3 at hsum
  have hcard : (∑ _j ∈ Finset.Ico u sEff, (1 : Rat) / (2 ^ 61 : Rat)) ≤ (48 : Rat) / (2 ^ 61 : Rat) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hle48 : ((sEff - u : Nat) : Rat) ≤ 48 := by exact_mod_cast (show sEff - u ≤ 48 by omega)
    nlinarith
  have hP_lt : (fpPartial sState pos sEff hs z u : Rat) / (fpM : Rat) ^ 3 < 1 - (1 : Rat) / (2 ^ 40 : Rat) := by
    rw [div_lt_iff₀ (pow_pos fpM_rat_pos 3), ← fpBud0_eq]
    exact_mod_cast hbound
  have hR_nn := exactPartial_nonneg sState.b hind pos sEff hs (by omega) z u
  have h1 : exactPartial sState.b pos sEff hs (by omega) z u ≤
      (fpPartial sState pos sEff hs z u : Rat) / (fpM : Rat) ^ 3 + (1 : Rat) / (2 ^ 53 : Rat) := by
    -- From `(1 - 2^-81) * R ≤ P/M^3 + 48 * 2^-61`, get `R ≤ 2`, hence `2^-81 * R ≤ 2^-80`, so `R ≤ P/M^3 + 2^-53`.
    have hR_le2 : exactPartial sState.b pos sEff hs (by omega) z u ≤ 2 := by nlinarith
    nlinarith
  have h2 : exactPartial sState.b pos sEff hs (by omega) z u < 1 := by linarith
  exact ⟨h1, h2⟩

/-! ## Section 6: `(1 + 2^-20)`-SVP Optimality Theorems (Direct Bridge to `BkzStepRelEps`) -/

/-- **Main Optimality Theorem (`found = true`)**:
If `z*` has `z* ≠ 0`, vanishes outside `[0, sEff)`, `fpNorm z* < fpBud0`, and minimizes `fpNorm`
over all nonzero `w` supported on `[0, sEff)`, then:
1. `blockClearedNorm z* < blockClearedNorm unit0` (strict descent!), AND
2. `∀ w ≠ 0, blockClearedNorm z* ≤ (1 + 1/2^20) * blockClearedNorm w` (`(1 + 2^-20)`-SVP!). -/
theorem fp_approx_svp_of_found {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop sEff : Nat) (hstart : pos < stop) (hstop : stop ≤ n)
    (h1 : 1 ≤ sEff) (h48 : sEff ≤ 48) (hsEff : sEff ≤ stop - pos)
    (hlast : relWeight sState.b pos (sEff - 1) (by omega) (by omega) ≤ 1)
    (hgt : ∀ j : Nat, sEff ≤ j → (hj : j < stop - pos) → 1 < relWeight sState.b pos j (by omega) (by omega))
    (zStar : Fin (stop - pos) → Int) (hz_ne : zStar ≠ 0)
    (hz_tail : ∀ j : Fin (stop - pos), sEff ≤ j.val → zStar j = 0)
    (hlt_bud : fpNorm sState pos sEff (by omega) (fun j => if hj : j < stop - pos then zStar ⟨j, hj⟩ else 0) < fpBud0)
    (hmin : ∀ w : Nat → Int, (∃ j < sEff, w j ≠ 0) →
      fpNorm sState pos sEff (by omega) (fun j => if hj : j < stop - pos then zStar ⟨j, hj⟩ else 0) ≤
      fpNorm sState pos sEff (by omega) w) :
    blockClearedNorm sState pos stop hstop zStar <
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) ∧
    ∀ w : Fin (stop - pos) → Int, w ≠ 0 →
      ((blockClearedNorm sState pos stop hstop zStar : Int) : Rat) ≤
        (1 + (1 : Rat) / 1048576) * ((blockClearedNorm sState pos stop hstop w : Int) : Rat) := by
  let zExt : Nat → Int := fun j => if hj : j < stop - pos then zStar ⟨j, hj⟩ else 0
  have hP_pos : (0 : Rat) < (blockProd sState pos stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  have hnorm0_pos : (0 : Rat) < ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq :=
    basis_normSq_pos sState.b hind pos (by omega)
  obtain ⟨hR_le, hR_lt1⟩ := fpPartial_lt_bud0_exact_bounds sState hvalid hind hred pos sEff h1 h48 (by omega) hlast zExt 0 (Nat.zero_le _) hlt_bud
  have hRz_eq := exactPartial_zero_eq_projBlockNormSq_div sState.b hind pos stop sEff hstart hstop hsEff zStar hz_tail
  constructor
  · have hproj_lt : projBlockNormSq sState.b pos stop hstop zStar <
        projBlockNormSq sState.b pos stop hstop (blockUnit0 pos stop) := by
      rw [projBlockNormSq_unit0 sState.b pos stop hstart hstop]
      rw [hRz_eq] at hR_lt1
      exact (div_lt_one hnorm0_pos).mp hR_lt1
    have hq : ((blockClearedNorm sState pos stop hstop zStar : Int) : Rat) <
        ((blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : Int) : Rat) := by
      rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
          bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop]
      exact mul_lt_mul_of_pos_left hproj_lt hP_pos
    exact_mod_cast hq
  · intro w hw
    rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
        bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop]
    suffices hproj : projBlockNormSq sState.b pos stop hstop zStar ≤
        (1 + (1 : Rat) / 1048576) * projBlockNormSq sState.b pos stop hstop w by
      have := mul_le_mul_of_nonneg_left hproj hP_pos.le
      linarith
    by_cases hwtail : ∃ j : Fin (stop - pos), sEff ≤ j.val ∧ w j ≠ 0
    · have h1' := effective_truncation_lossless sState.b hind pos stop sEff hstart hstop h1 hsEff hgt w hwtail
      have h2' : projBlockNormSq sState.b pos stop hstop zStar <
          projBlockNormSq sState.b pos stop hstop (blockUnit0 pos stop) := by
        rw [projBlockNormSq_unit0 sState.b pos stop hstart hstop]
        rw [hRz_eq] at hR_lt1; exact (div_lt_one hnorm0_pos).mp hR_lt1
      have hw_nn : 0 ≤ projBlockNormSq sState.b pos stop hstop w := by
        unfold projBlockNormSq
        exact Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (basis_normSq_pos sState.b hind (pos + u.val) (by omega)).le
      nlinarith
    · push_neg at hwtail
      let wExt : Nat → Int := fun j => if hj : j < stop - pos then w ⟨j, hj⟩ else 0
      have hw_supp : ∃ j < sEff, wExt j ≠ 0 := by
        by_contra h0; push_neg at h0
        apply hw; funext j
        by_cases hj : j.val < sEff
        · have := h0 j.val hj; simpa [wExt, j.isLt] using this
        · exact hwtail j (by omega)
      have hmin_w : (fpNorm sState pos sEff (by omega) zExt : Rat) ≤
          (fpNorm sState pos sEff (by omega) wExt : Rat) := by
        exact_mod_cast hmin wExt hw_supp
      have hfp_w := fpPartial_le_exact sState hvalid hind pos sEff (by omega) (by omega) wExt 0
      have hRw_eq := exactPartial_zero_eq_projBlockNormSq_div sState.b hind pos stop sEff hstart hstop hsEff w hwtail
      have hRz_le_Rw : exactPartial sState.b pos sEff (by omega) (by omega) zExt 0 ≤
          exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 + (1 : Rat) / (2 ^ 53 : Rat) := by
        have hdiv : (fpNorm sState pos sEff (by omega) zExt : Rat) / (fpM : Rat) ^ 3 ≤
            exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 := by
          rw [div_le_iff₀ (pow_pos fpM_rat_pos 3)]
          exact hmin_w.trans (by simpa [fpNorm] using hfp_w)
        exact hR_le.trans (add_le_add_right hdiv _)
      -- Lower bound `exactPartial wExt 0 > 2^-21` via highest nonzero coordinate `jMax < sEff`!
      have hRw_gt : (1 : Rat) / (2 ^ 21 : Rat) < exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 := by
        let Sw : Finset Nat := (Finset.Ico 0 sEff).filter (fun j => wExt j ≠ 0)
        have hSw_ne : Sw.Nonempty := by
          obtain ⟨j0, hj0, hne⟩ := hw_supp
          exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj0⟩, hne⟩⟩
        let jMax := Sw.max' hSw_ne
        have hjMax_mem := Finset.max'_mem Sw hSw_ne
        have hjMax_lt : jMax < sEff := (Finset.mem_Ico.mp (Finset.mem_filter.mp hjMax_mem).1).2
        have hjMax_ne : wExt jMax ≠ 0 := (Finset.mem_filter.mp hjMax_mem).2
        have habove : ∀ r ∈ Finset.Ico (jMax + 1) sEff, wExt r = 0 := by
          intro r hr; by_contra hne
          have hle := Finset.le_max' Sw r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hr).2⟩, hne⟩)
          have := (Finset.mem_Ico.mp hr).1; omega
        have hshift_eq : exactShift sState.b pos sEff (by omega) wExt jMax hjMax_lt = (wExt jMax : Rat) := by
          unfold exactShift
          have h0 : ∑ r ∈ Finset.Ico (jMax + 1) sEff,
              (if hr : r < sEff then blockMu sState.b pos r jMax (by omega) (by omega) else 0) * (wExt r : Rat) = 0 :=
            Finset.sum_eq_zero fun r hr => by rw [habove r hr]; simp
          rw [h0, add_zero]
        have hsingle : relWeight sState.b pos jMax (by omega) (by omega) * (wExt jMax : Rat) ^ 2 ≤
            exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 := by
          unfold exactPartial
          have hle := Finset.single_le_sum (f := fun j =>
            if hj : j < sEff then relWeight sState.b pos j (by omega) (by omega) * (exactShift sState.b pos sEff (by omega) wExt j hj) ^ 2 else 0)
            (fun j _ => by
              split_ifs with hj
              · exact mul_nonneg (relWeight_pos sState.b hind pos j (by omega) (by omega)).le (sq_nonneg _)
              · exact le_rfl)
            (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hjMax_lt⟩)
          rwa [dif_pos hjMax_lt, hshift_eq] at hle
        have hwsq : (1 : Rat) ≤ (wExt jMax : Rat) ^ 2 := by
          have : (1 : Int) ≤ (wExt jMax) ^ 2 := by nlinarith [sq_abs (wExt jMax), Int.one_le_abs hjMax_ne]
          exact_mod_cast this
        have hr_gt := (relWeight_pow2_bounds_48 sState.b hind hred pos sEff h1 h48 (by omega) hlast jMax hjMax_lt).1
        nlinarith
      have hdiv_le : exactPartial sState.b pos sEff (by omega) (by omega) zExt 0 ≤
          (1 + (1 : Rat) / 1048576) * exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 := by
        nlinarith
      rw [hRz_eq, hRw_eq] at hdiv_le
      rw [div_le_iff₀ hnorm0_pos] at hdiv_le
      have hcancel : (1 + (1 : Rat) / 1048576) *
          (projBlockNormSq sState.b pos stop hstop w / ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq) *
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq =
          (1 + (1 : Rat) / 1048576) * projBlockNormSq sState.b pos stop hstop w := by
        field_simp [hnorm0_pos.ne']
      linarith

/-- **Main Optimality Theorem (`found = false`)**:
If every nonzero `w` supported on `[0, sEff)` has `fpBud0 ≤ fpNorm w`, then
`∀ w ≠ 0, blockClearedNorm unit0 ≤ (1 + 1/2^20) * blockClearedNorm w`. -/
theorem fp_approx_svp_of_not_found {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop sEff : Nat) (hstart : pos < stop) (hstop : stop ≤ n)
    (h1 : 1 ≤ sEff) (hsEff : sEff ≤ stop - pos)
    (hgt : ∀ j : Nat, sEff ≤ j → (hj : j < stop - pos) → 1 < relWeight sState.b pos j (by omega) (by omega))
    (hmin : ∀ w : Nat → Int, (∃ j < sEff, w j ≠ 0) → fpBud0 ≤ fpNorm sState pos sEff (by omega) w) :
    ∀ w : Fin (stop - pos) → Int, w ≠ 0 →
      ((blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : Int) : Rat) ≤
        (1 + (1 : Rat) / 1048576) * ((blockClearedNorm sState pos stop hstop w : Int) : Rat) := by
  have hP_pos : (0 : Rat) < (blockProd sState pos stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  have hnorm0_pos : (0 : Rat) < ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq :=
    basis_normSq_pos sState.b hind pos (by omega)
  intro w hw
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
      bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop]
  suffices hproj : projBlockNormSq sState.b pos stop hstop (blockUnit0 pos stop) ≤
      (1 + (1 : Rat) / 1048576) * projBlockNormSq sState.b pos stop hstop w by
    have := mul_le_mul_of_nonneg_left hproj hP_pos.le
    linarith
  by_cases hwtail : ∃ j : Fin (stop - pos), sEff ≤ j.val ∧ w j ≠ 0
  · have h1' := effective_truncation_lossless sState.b hind pos stop sEff hstart hstop h1 hsEff hgt w hwtail
    have hw_nn : 0 ≤ projBlockNormSq sState.b pos stop hstop w := by
      unfold projBlockNormSq
      exact Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (basis_normSq_pos sState.b hind (pos + u.val) (by omega)).le
    nlinarith
  · push_neg at hwtail
    let wExt : Nat → Int := fun j => if hj : j < stop - pos then w ⟨j, hj⟩ else 0
    have hw_supp : ∃ j < sEff, wExt j ≠ 0 := by
      by_contra h0; push_neg at h0
      apply hw; funext j
      by_cases hj : j.val < sEff
      · have := h0 j.val hj; simpa [wExt, j.isLt] using this
      · exact hwtail j (by omega)
    have hge_bud : (fpBud0 : Rat) ≤ (fpNorm sState pos sEff (by omega) wExt : Rat) := by
      exact_mod_cast hmin wExt hw_supp
    have hfp_w := fpPartial_le_exact sState hvalid hind pos sEff (by omega) (by omega) wExt 0
    have hRw_ge : 1 - (1 : Rat) / (2 ^ 40 : Rat) ≤ exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 := by
      have h1' : (fpBud0 : Rat) ≤ (fpM : Rat) ^ 3 * exactPartial sState.b pos sEff (by omega) (by omega) wExt 0 :=
        hge_bud.trans (by simpa [fpNorm] using hfp_w)
      rw [fpBud0_eq] at h1'
      exact (mul_le_mul_iff_right₀ (pow_pos fpM_rat_pos 3)).mp (by linarith)
    have hRw_eq := exactPartial_zero_eq_projBlockNormSq_div sState.b hind pos stop sEff hstart hstop hsEff w hwtail
    rw [hRw_eq] at hRw_ge
    rw [projBlockNormSq_unit0 sState.b pos stop hstart hstop]
    have hmul : (1 - (1 : Rat) / (2 ^ 40 : Rat)) *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq ≤
        projBlockNormSq sState.b pos stop hstop w :=
      (le_div_iff₀ hnorm0_pos).mp hRw_ge
    nlinarith

/-! ## Section 7: Zigzag Monotonicity for `fpDelta` & `fpPartial` -/

/-- Rounded center `z0 = ⌊(-2 * c + M) / (2 * M)⌋` satisfies `|M * z0 + c| ≤ M / 2`. -/
theorem fpRoundCenter_spec (c : Int) :
    let z0 := (-2 * c + fpM) / (2 * fpM)
    |fpM * z0 + c| ≤ fpM / 2 := by
  intro z0
  have h2M : 0 < 2 * fpM := by unfold fpM; decide
  have hmod_nn := Int.emod_nonneg (-2 * c + fpM) h2M.ne'
  have hmod_lt := Int.emod_lt_of_pos (-2 * c + fpM) h2M
  have hdiv := Int.ediv_add_emod (-2 * c + fpM) (2 * fpM)
  have heven : 2 * (fpM / 2) = fpM := by unfold fpM; decide
  rw [abs_le]; constructor <;> omega

/-- If `|M * z0 + c| ≤ M / 2` and `s0 = if M * z0 + c ≤ 0 then 1 else -1`, then for every
`v ∈ ℤ` not in the first `B` zigzag points `zzVal z0 s0 0, ..., zzVal z0 s0 (B - 1)`,
`|M * zzVal z0 s0 B + c| ≤ |M * v + c|`. -/
theorem fpZigzag_prune_mono (c z0 s0 : Int) (B : Nat)
    (hcenter : |fpM * z0 + c| ≤ fpM / 2)
    (hs0 : s0 = if fpM * z0 + c ≤ 0 then 1 else -1)
    (v : Int) (hv : ∀ j < B, v ≠ zzVal z0 s0 j) :
    |fpM * zzVal z0 s0 B + c| ≤ |fpM * v + c| := by
  -- Identical 1D linear distance proof: `r0 := M * z0 + c` satisfies `|r0| ≤ M/2`,
  -- and `M * (z0 + d) + c = M * d + r0`.
  have hM_pos : 0 < fpM := fpM_pos
  have heven : 2 * (fpM / 2) = fpM := by unfold fpM; decide
  set r0 := fpM * z0 + c
  have hr0 : -fpM ≤ 2 * r0 ∧ 2 * r0 ≤ fpM := by rw [abs_le] at hcenter; omega
  set d := v - z0
  have hv_eq : fpM * v + c = fpM * d + r0 := by dsimp [d, r0]; ring
  rw [hv_eq]
  rcases B with _ | B'
  · -- `B = 0`: `zzVal z0 s0 0 = z0`, so `|r0| ≤ |M * d + r0|` for all `d ∈ ℤ` since `2 * |r0| ≤ M`!
    have hzz0 : zzVal z0 s0 0 = z0 := by unfold zzVal; simp
    rw [hzz0]
    by_cases hd0 : d = 0
    · rw [hd0]; simp
    · have habs1 : 1 ≤ |d| := Int.one_le_abs hd0
      have hMd : fpM ≤ |fpM * d| := by
        rw [abs_mul, abs_of_pos hM_pos]; nlinarith
      have htri := abs_sub_abs_le_abs_sub (fpM * d) (-r0)
      rw [sub_neg_eq_add, abs_neg] at htri
      rw [abs_le] at hcenter
      have : |r0| ≤ fpM / 2 := abs_le.mpr ⟨by omega, by omega⟩
      omega
  · -- `B = B' + 1`: characterize the excluded interval `d ∉ [-k, k]` or `d ∉ [-k, k+1]`!
    have h_even_odd : ∀ m : Nat, zzVal z0 s0 (2 * m) = z0 - (m : Int) * s0 ∧
        zzVal z0 s0 (2 * m + 1) = z0 + ((m : Int) + 1) * s0 := by
      intro m; unfold zzVal; constructor
      · rcases m with _ | m'
        · simp
        · have hne : 2 * (m' + 1) ≠ 0 := by omega
          have hmod : (2 * (m' + 1)) % 2 = 0 := by omega
          have hdiv : (2 * (m' + 1) + 1) / 2 = m' + 1 := by omega
          simp [hne, hmod, hdiv]; ring
      · have hne : 2 * m + 1 ≠ 0 := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        simp [hne, hmod, hdiv]; ring
    by_cases hr_le : r0 ≤ 0
    · have hs0_eq : s0 = 1 := by rw [hs0, if_pos hr_le]
      subst hs0_eq
      rcases Nat.even_or_odd (B' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- `B' + 1 = 2 * k` (`k ≥ 1`): excluded `d ∈ [-(k - 1), k]`, target `zzVal (2k) = z0 - k`.
        have hzzB : fpM * zzVal z0 1 (B' + 1) + c = -fpM * (k : Int) + r0 := by
          rw [show B' + 1 = 2 * k by omega, (h_even_odd k).1]; dsimp [r0]; ring
        rw [hzzB]
        have hd_out : d ≤ -(k : Int) ∨ (k : Int) + 1 ≤ d := by
          by_contra hin; push_neg at hin
          by_cases hd0 : 0 < d
          · let m := (d - 1).toNat
            have hm_lt : 2 * m + 1 < B' + 1 := by omega
            have h1 := hv (2 * m + 1) hm_lt
            rw [(h_even_odd m).2] at h1
            have : v = z0 + ((m : Int) + 1) * 1 := by dsimp [d, m]; omega
            exact h1 this
          · let m := (-d).toNat
            have hm_lt : 2 * m < B' + 1 := by omega
            have h1 := hv (2 * m) hm_lt
            rw [(h_even_odd m).1] at h1
            have : v = z0 - (m : Int) * 1 := by dsimp [d, m]; omega
            exact h1 this
        have hneg : -fpM * (k : Int) + r0 ≤ 0 := by nlinarith
        rw [abs_of_nonpos hneg]
        rcases hd_out with hle | hge
        · have : fpM * d + r0 ≤ 0 := by nlinarith
          rw [abs_of_nonpos this]; nlinarith
        · have : 0 ≤ fpM * d + r0 := by nlinarith
          rw [abs_of_nonneg this]; nlinarith
      · -- `B' + 1 = 2 * k + 1`: excluded `d ∈ [-k, k]`, target `zzVal (2k+1) = z0 + (k + 1)`.
        have hzzB : fpM * zzVal z0 1 (B' + 1) + c = fpM * ((k : Int) + 1) + r0 := by
          rw [hk, (h_even_odd k).2]; dsimp [r0]; ring
        rw [hzzB]
        have hd_out : d ≤ -((k : Int) + 1) ∨ (k : Int) + 1 ≤ d := by
          by_contra hin; push_neg at hin
          by_cases hd0 : 0 < d
          · let m := (d - 1).toNat
            have hm_lt : 2 * m + 1 < B' + 1 := by omega
            have h1 := hv (2 * m + 1) hm_lt
            rw [(h_even_odd m).2] at h1
            have : v = z0 + ((m : Int) + 1) * 1 := by dsimp [d, m]; omega
            exact h1 this
          · let m := (-d).toNat
            have hm_lt : 2 * m < B' + 1 := by omega
            have h1 := hv (2 * m) hm_lt
            rw [(h_even_odd m).1] at h1
            have : v = z0 - (m : Int) * 1 := by dsimp [d, m]; omega
            exact h1 this
        have hpos : 0 ≤ fpM * ((k : Int) + 1) + r0 := by nlinarith
        rw [abs_of_nonneg hpos]
        rcases hd_out with hle | hge
        · have : fpM * d + r0 ≤ 0 := by nlinarith
          rw [abs_of_nonpos this]; nlinarith
        · have : 0 ≤ fpM * d + r0 := by nlinarith
          rw [abs_of_nonneg this]; nlinarith
    · push_neg at hr_le
      have hs0_eq : s0 = -1 := by rw [hs0, if_neg (not_le.mpr hr_le)]
      subst hs0_eq
      rcases Nat.even_or_odd (B' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hzzB : fpM * zzVal z0 (-1) (B' + 1) + c = fpM * (k : Int) + r0 := by
          rw [show B' + 1 = 2 * k by omega, (h_even_odd k).1]; dsimp [r0]; ring
        rw [hzzB]
        have hd_out : d ≤ -((k : Int) + 1) ∨ (k : Int) ≤ d := by
          by_contra hin; push_neg at hin
          by_cases hd0 : d < 0
          · let m := (-d - 1).toNat
            have hm_lt : 2 * m + 1 < B' + 1 := by omega
            have h1 := hv (2 * m + 1) hm_lt
            rw [(h_even_odd m).2] at h1
            have : v = z0 + ((m : Int) + 1) * (-1) := by dsimp [d, m]; omega
            exact h1 this
          · let m := d.toNat
            have hm_lt : 2 * m < B' + 1 := by omega
            have h1 := hv (2 * m) hm_lt
            rw [(h_even_odd m).1] at h1
            have : v = z0 - (m : Int) * (-1) := by dsimp [d, m]; omega
            exact h1 this
        have hpos : 0 ≤ fpM * (k : Int) + r0 := by nlinarith
        rw [abs_of_nonneg hpos]
        rcases hd_out with hle | hge
        · have : fpM * d + r0 ≤ 0 := by nlinarith
          rw [abs_of_nonpos this]; nlinarith
        · have : 0 ≤ fpM * d + r0 := by nlinarith
          rw [abs_of_nonneg this]; nlinarith
      · have hzzB : fpM * zzVal z0 (-1) (B' + 1) + c = -fpM * ((k : Int) + 1) + r0 := by
          rw [hk, (h_even_odd k).2]; dsimp [r0]; ring
        rw [hzzB]
        have hd_out : d ≤ -((k : Int) + 1) ∨ (k : Int) + 1 ≤ d := by
          by_contra hin; push_neg at hin
          by_cases hd0 : d < 0
          · let m := (-d - 1).toNat
            have hm_lt : 2 * m + 1 < B' + 1 := by omega
            have h1 := hv (2 * m + 1) hm_lt
            rw [(h_even_odd m).2] at h1
            have : v = z0 + ((m : Int) + 1) * (-1) := by dsimp [d, m]; omega
            exact h1 this
          · let m := d.toNat
            have hm_lt : 2 * m < B' + 1 := by omega
            have h1 := hv (2 * m) hm_lt
            rw [(h_even_odd m).1] at h1
            have : v = z0 - (m : Int) * (-1) := by dsimp [d, m]; omega
            exact h1 this
        have hneg : -fpM * ((k : Int) + 1) + r0 ≤ 0 := by nlinarith
        rw [abs_of_nonpos hneg]
        rcases hd_out with hle | hge
        · have : fpM * d + r0 ≤ 0 := by nlinarith
          rw [abs_of_nonpos this]; nlinarith
        · have : 0 ≤ fpM * d + r0 := by nlinarith
          rw [abs_of_nonneg this]; nlinarith

#print axioms fp_approx_svp_of_found
#print axioms fp_approx_svp_of_not_found
#print axioms fpPartial_lt_bud0_exact_bounds
#print axioms fpZigzag_prune_mono

end HermiteSVP.BkzFp.Math
