import Submission.Tower.FullProgramProbPsi
import Submission.Tower.FullProgramProbLattice

/-!
# Flag-Tower Sublattice Identification, `GoodAlphas` Markov Bound & Smoothing (`FullProgramProbFlag`)

Proves the `drawFlagPairs` half of the single-trial probability reduction:
1. **`s12InvMod2Matrix` & `towerLvlMem_iff_scaled_cycleSublattice`**:
   Identifies `FlagBridge.towerLvlMem m isHeavy alphas (l + 1)` with the scaled cycle sublattice
   `2^{d.cShift} • cycleSublattice (s12InvMod2Matrix α_{d.cycIdx}) (m - d.loBits)` for EVERY
   `40 ≤ m ≤ 65`, both Light (`L_f = 11`) and Heavy (`L_f = 13`), and EVERY `1 ≤ l ≤ L_f`
   (both interior and cycle boundary!).
2. **`dualGaussianMassNonzero_smul`, `cycleExtraDualMass_smul`, `cycleSublattice_dual_le_half`**:
   Exact scaling and deterministic `2 ℤ^m` upper bound (`detB`).
3. **`s12_branch1_markov_le` & `s12_branch2_markov_le`**:
   Exact Markov failure bounds for Branch 1 (`rc2 = 1`, via Poisson summation) and Branch 2
   (`rc2 ≥ 2`, `2 ∣ rc2`, via `rho_dual_mono_rpow` — 100% sound because `χ ≥ 1.415 > √2`!).
4. **`GoodAlphas` & `prEvent_drawFlagPairs_good_miss_le`**:
   5-subspace union bound + nonzero-alpha check yielding
   `Pr[drawFlagPairs nCyc misses GoodAlphas] ≤ ENNReal.ofReal (d2_e9 / FP_SCALE + 46 / 10000)`.
5. **`goodAlphas_eps_sound`**:
   Lifts `GoodPsi` + `GoodAlphas` directly to `eps1FifoParam` upper bounds on
   `dualGaussianMassNonzero + cycleExtraDualMass` for EVERY `(m_sub, r2)` queried by
   `evalTower1FifoNatParam`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators ENNReal
open Matrix Real OracleComp MeasureTheory ProbabilityTheory
open Submission.Math.GaussianPoisson Submission.Math.FlagHom Submission.Math.TowerDistortion

-- =====================================================================
-- Section 1: `s12InvMod2Matrix` & `towerLvlMem` ↔ `cycleSublattice`
-- =====================================================================

/-- Construct the `InvMod2Matrix m` corresponding to `s12MatrixZ m (s12PolyLow m) α` for any
`40 ≤ m ≤ 65` and `0 < α < 2^m`. -/
noncomputable def s12InvMod2Matrix {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {α : Nat} (hα0 : 0 < α) (hα : α < 2 ^ m) : InvMod2Matrix m := by
  have hpoly_eq : s12PolyLow m = s12LowU32 m := by
    have h := s12PolyLow_eq_flagHom ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt : s12PolyLow m < 2 ^ m :=
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))
  have hirr : Irreducible (gf2Poly m (s12PolyLow m)) := by
    rw [hpoly_eq]; exact (s12_poly_irreducible m hm40 hm65).1
  have hinv := s12MatrixF2_invertible hirr hpoly_lt (by omega) hα
  classical
  let Q := Classical.choose hinv
  have hQ := Classical.choose_spec hinv
  exact
    { P := s12MatrixZ m (s12PolyLow m) α
      Q := Q.map (fun x => (x.val : ℤ))
      hPQ := by
        have hmap : Q.map (fun x : ZMod 2 => ((x.val : ℤ) : ZMod 2)) = Q := by
          ext i j; simp only [Matrix.map_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
        change (s12MatrixZ m (s12PolyLow m) α).map (Int.cast : ℤ → ZMod 2) *
          Q.map (fun x : ZMod 2 => ((x.val : ℤ) : ZMod 2)) = 1
        rw [hmap]; exact hQ.1
      hQP := by
        have hmap : Q.map (fun x : ZMod 2 => ((x.val : ℤ) : ZMod 2)) = Q := by
          ext i j; simp only [Matrix.map_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
        change Q.map (fun x : ZMod 2 => ((x.val : ℤ) : ZMod 2)) *
          (s12MatrixZ m (s12PolyLow m) α).map (Int.cast : ℤ → ZMod 2) = 1
        rw [hmap]; exact hQ.2 }

private theorem int_dvd_two_iff_zmod2 (x : ℤ) : (2 : ℤ) ∣ x ↔ (x : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_cast

private theorem mulVec_map_intCast {m : Nat} (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (b : Fin m) :
    ((A.mulVec v b : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2)).mulVec (fun i => (v i : ZMod 2)) b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

theorem s12InvMod2Matrix_P_map {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {α : Nat} (hα0 : 0 < α) (hα : α < 2 ^ m) :
    (s12InvMod2Matrix hm40 hm65 hα0 hα).P.map (Int.cast : ℤ → ZMod 2) =
      s12MatrixF2 m (s12PolyLow m) α := rfl

/-- Exact identification of `towerLvlMem m isHeavy alphas (l + 1)` with the scaled `cycleSublattice`
for EVERY `40 ≤ m ≤ 65`, `isHeavy : Bool`, and `1 ≤ l ≤ towerLevels isHeavy`! -/
theorem towerLvlMem_iff_scaled_cycleSublattice {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (alphas : Fin 3 → Nat)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (l : Nat) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) (w : Fin m → ℤ) :
    let d := towerLevelDesc m isHeavy l
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    have hc_lt : cFin.val < (if isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at ht
      have hci : d.cycIdx < (if isHeavy then 3 else 2) := ht.2.2.2.1
      have hci3 : d.cycIdx < 3 := by
        cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hci <;> omega
      have hmod : d.cycIdx % 3 = d.cycIdx := Nat.mod_eq_of_lt hci3
      dsimp only [cFin]; rw [hmod]; exact hci
    let M := s12InvMod2Matrix hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2
    towerLvlMem m isHeavy alphas (l + 1) w ↔
      ∃ v : Fin m → ℤ, v ∈ cycleSublattice M (m - d.loBits) ∧ w = (2 ^ d.cShift : ℤ) • v := by
  intro d cFin hc_lt M
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at htr
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt : s12PolyLow m < 2 ^ m :=
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))
  have hα_lt : alphas cFin < 2 ^ m := (hAlpha cFin hc_lt).2
  have hd_lo_le : d.loBits ≤ m := by
    cases isHeavy
    · have hl11 : l ≤ 11 := by unfold towerLevels at hlL; exact hlL
      have hv := lightLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at hv
      exact hv.2.2.2.2.2.2.2.2.2.1
    · have hl13 : l ≤ 13 := by unfold towerLevels at hlL; exact hlL
      have hv := heavyLevelDesc_all_valid ⟨m - 40, by omega⟩ ⟨l - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at hv
      exact hv.2.2.2.2.2.2.2.2.2.1
  have hsh_cases : (d.shift = d.cShift) ∨ (d.shift = d.cShift + 1 ∧ d.loBits = 0) := by
    have hall : ∀ kIdx : Fin 26, ∀ ih : Bool, ∀ lIdx : Fin (towerLevels ih),
        let dd := towerLevelDesc (40 + kIdx.val) ih (lIdx.val + 1)
        dd.shift = dd.cShift ∨ (dd.shift = dd.cShift + 1 ∧ dd.loBits = 0) := by decide
    have h := hall ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] using h
  have hnot_gt : ¬(towerLevels isHeavy < l + 1) ∨ l = towerLevels isHeavy := by omega
  have h2_le : 2 ≤ l + 1 := by omega
  have h2c_ne : ((2 ^ d.cShift : ℤ)) ≠ 0 := by positivity
  -- Simplify `towerLvlMem` at `l + 1`:
  -- Case `l = towerLevels isHeavy`: `towerLvlMem (L_f + 1) w ↔ ∀ j, 2^topShift ∣ w j`, AND `d.shift = topShift, d.cShift + 1 = d.shift, d.loBits = 0`!
  -- Case `l < towerLevels isHeavy`: `towerLvlMem (l + 1) w` uses the `else if 2 ≤ l + 1` branch!
  have hmod2_iff : ∀ (v : Fin m → ℤ) (b : Fin m),
      flagMatVec m (gf2kTable m (s12PolyLow m) (alphas cFin)) v b.val % 2 = 0 ↔
        (2 : ℤ) ∣ (M.P.mulVec v) b := fun v b => by
    have h1 := flagMatVec_zmod2_eq_s12 (by omega) hpoly_lt hα_lt v b
    have h2 : (M.P.mulVec v) b = (M.P.mulVec v) b := rfl
    rw [int_dvd_two_iff_zmod2]
    have h3 : (((M.P.mulVec v) b : ℤ) : ZMod 2) =
        (s12MatrixF2 m (s12PolyLow m) (alphas cFin)).mulVec (fun i => (v i : ZMod 2)) b := by
      rw [← s12InvMod2Matrix_P_map hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2]
      exact mulVec_map_intCast M.P v b
    rw [h3, ← h1, ← int_dvd_two_iff_zmod2]
    exact Int.dvd_iff_emod_eq_zero.symm
  by_cases hlTop : l = towerLevels isHeavy
  · have htop_d := htr.2.2.2.2.2.1 hlTop
    have hgt : towerLevels isHeavy < l + 1 := by omega
    unfold towerLvlMem; simp only [hgt, ↓reduceIte]
    have hC_eq : m - d.loBits = m := by rw [htop_d.2.2, Nat.sub_zero]
    rw [hC_eq, ← htop_d.1, ← htop_d.2.1]
    constructor
    · intro hdiv
      refine ⟨fun j => w j / (2 ^ d.cShift : ℤ), ?_, funext fun j => ?_⟩
      · rw [cycleSublattice_full]
        refine ⟨fun j => w j / (2 ^ (d.cShift + 1) : ℤ), funext fun j => ?_⟩
        obtain ⟨q, hq⟩ := hdiv j
        simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
        have h2c1_ne : ((2 ^ (d.cShift + 1) : ℤ)) ≠ 0 := by positivity
        rw [hq, Int.mul_ediv_cancel_left _ h2c1_ne, pow_succ,
            show (2 : ℤ) ^ d.cShift * 2 * q = (2 : ℤ) ^ d.cShift * (2 * q) by ring,
            Int.mul_ediv_cancel_left _ h2c_ne]
      · obtain ⟨q, hq⟩ := hdiv j
        rw [pow_succ] at hq
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hq, show (2 : ℤ) ^ d.cShift * 2 * q = (2 : ℤ) ^ d.cShift * (2 * q) by ring,
            Int.mul_ediv_cancel_left _ h2c_ne]
    · rintro ⟨v, hv, rfl⟩ j
      rw [cycleSublattice_full] at hv
      obtain ⟨u, rfl⟩ := hv
      refine ⟨u j, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, two_smul, Pi.add_apply, pow_succ]; ring
  · have hnot : ¬(towerLevels isHeavy < l + 1) := by omega
    unfold towerLvlMem; simp only [hnot, h2_le, ↓reduceIte, Nat.add_sub_cancel]
    rcases hsh_cases with hsame | ⟨hstep, hlo0⟩
    · -- Interior of cycle: `d.shift = d.cShift`
      rw [hsame]
      constructor
      · rintro ⟨hdiv, hflag⟩
        refine ⟨fun j => w j / (2 ^ d.cShift : ℤ), ?_, funext fun j => ?_⟩
        · change ∀ b : Fin m, m - (m - d.loBits) ≤ b.val → (2 : ℤ) ∣ (M.P.mulVec _) b
          intro b hb
          rw [← hmod2_iff _ b]
          have hbl : (towerLevelDesc m isHeavy l).loBits ≤ b.val := by dsimp only [d] at hd_lo_le hb; omega
          exact hflag b.val hbl b.isLt
        · obtain ⟨q, hq⟩ := hdiv j
          simp only [Pi.smul_apply, smul_eq_mul, hq, Int.mul_ediv_cancel_left _ h2c_ne]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun j => ⟨v j, by simp only [Pi.smul_apply, smul_eq_mul]⟩, fun b hbl hbm => ?_⟩
        have hdiv_v : (fun j => (((2 ^ d.cShift : ℤ) • v) j) / (2 ^ d.cShift : ℤ)) = v := funext fun j => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h2c_ne]
        rw [hdiv_v, hmod2_iff v ⟨b, hbm⟩]
        exact hv ⟨b, hbm⟩ (by dsimp only [d] at hd_lo_le ⊢; omega)
    · -- Cycle boundary: `d.shift = d.cShift + 1` and `d.loBits = 0` (`C = m`)
      have hC_eq : m - d.loBits = m := by rw [hlo0, Nat.sub_zero]
      rw [hC_eq, hstep]
      constructor
      · rintro ⟨hdiv, _⟩
        refine ⟨fun j => w j / (2 ^ d.cShift : ℤ), ?_, funext fun j => ?_⟩
        · rw [cycleSublattice_full]
          refine ⟨fun j => w j / (2 ^ (d.cShift + 1) : ℤ), funext fun j => ?_⟩
          obtain ⟨q, hq⟩ := hdiv j
          simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
          have h2c1_ne : ((2 ^ (d.cShift + 1) : ℤ)) ≠ 0 := by positivity
          rw [hq, Int.mul_ediv_cancel_left _ h2c1_ne, pow_succ,
              show (2 : ℤ) ^ d.cShift * 2 * q = (2 : ℤ) ^ d.cShift * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ h2c_ne]
        · obtain ⟨q, hq⟩ := hdiv j
          rw [pow_succ] at hq
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hq, show (2 : ℤ) ^ d.cShift * 2 * q = (2 : ℤ) ^ d.cShift * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ h2c_ne]
      · rintro ⟨v, hv, rfl⟩
        rw [cycleSublattice_full] at hv
        obtain ⟨u, hu⟩ := hv
        refine ⟨fun j => ?_, fun b _ hbm => ?_⟩
        · refine ⟨u j, ?_⟩; rw [hu]; simp only [Pi.smul_apply, smul_eq_mul, two_smul, Pi.add_apply, pow_succ]; ring
        · have hdiv_v : (fun j => (((2 ^ d.cShift : ℤ) • v) j) / (2 ^ d.cShift : ℤ)) = v := funext fun j => by
            simp only [Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h2c_ne]
          rw [hdiv_v, hmod2_iff v ⟨b, hbm⟩]
          have hv' : v ∈ cycleSublattice M m := (cycleSublattice_full M v).mpr ⟨u, hu⟩
          exact hv' ⟨b, hbm⟩ (by omega)

-- =====================================================================
-- Section 2: Scaling, Monotonicity & Deterministic `detB` Bound
-- =====================================================================

theorem dualGaussianMassNonzero_smul {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {c s : ℝ} (hc : 0 < c) :
    dualGaussianMassNonzero (c • B) s = dualGaussianMassNonzero B (s / c) := by
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    have hmul : (c • B) * (c⁻¹ • B⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    have hdetc : (c • B).det ≠ 0 := by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero m hc.ne') hdet
    calc (c • B)⁻¹ = (c • B)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (c • B)⁻¹ * ((c • B) * (c⁻¹ • B⁻¹)) := by rw [hmul]
      _ = ((c • B)⁻¹ * (c • B)) * (c⁻¹ • B⁻¹) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ • B⁻¹ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetc), Matrix.one_mul]
  unfold dualGaussianMassNonzero
  refine tsum_congr fun w => ?_
  split_ifs
  · rfl
  · rw [hinv, Matrix.transpose_smul, Matrix.smul_mulVec]
    unfold gaussianRho; rw [vecSqNorm_smul]; congr 1
    field_simp [hc.ne']

theorem cycleExtraDualMass_smul {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) (C : Nat) {c s : ℝ} (hc : 0 < c) :
    cycleExtraDualMass (c • B) M C s = cycleExtraDualMass B M C (s / c) := by
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    have hmul : (c • B) * (c⁻¹ • B⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    have hdetc : (c • B).det ≠ 0 := by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero m hc.ne') hdet
    calc (c • B)⁻¹ = (c • B)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (c • B)⁻¹ * ((c • B) * (c⁻¹ • B⁻¹)) := by rw [hmul]
      _ = ((c • B)⁻¹ * (c • B)) * (c⁻¹ • B⁻¹) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ • B⁻¹ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetc), Matrix.one_mul]
  unfold cycleExtraDualMass
  refine tsum_congr fun y => ?_
  split_ifs
  · rw [hinv, Matrix.transpose_smul, Matrix.smul_mulVec]
    unfold gaussianRho; rw [vecSqNorm_smul]; congr 1
    field_simp [hc.ne']
  · rfl

/-- Deterministic monotonicity (`rho_dual_mono_rpow` specialized to `dualGaussianMassNonzero`):
for `0 < t0 ≤ s`, `dualGaussianMassNonzero B s ≤ (dualGaussianMassNonzero B t0) ^ ((s / t0)^2)`. -/
theorem dualGaussianMassNonzero_rpow_le {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {t0 s : ℝ} (ht0 : 0 < t0) (hle : t0 ≤ s) :
    dualGaussianMassNonzero B s ≤ (dualGaussianMassNonzero B t0) ^ ((s / t0) ^ 2) := by
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have hsum0 : Summable (fun w : Fin m → ℤ => gaussianRho (1 / t0) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (one_div_pos.mpr ht0) 0
  have heq : ∀ r : ℝ, 0 < r → dualGaussianMassNonzero B r = dualRhoNonzero (B⁻¹)ᵀ Set.univ r := fun r hr => by
    unfold dualGaussianMassNonzero dualRhoNonzero
    refine tsum_congr fun w => ?_
    by_cases hw : w = 0
    · simp only [hw, Set.mem_univ, true_and, ne_eq, not_true_eq_false, ↓reduceIte]
    · simp only [hw, Set.mem_univ, and_true, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold gaussianRho; congr 1
      have hsq_eq : Submission.Math.GaussianPoisson.vecSqNorm (B⁻¹ᵀ *ᵥ liftZ w) =
          Submission.Math.FlagHom.vecSqNorm (B⁻¹ᵀ *ᵥ fun j => (w j : ℝ)) := rfl
      rw [hsq_eq]; field_simp [hr.ne']
  have hs : 0 < s := lt_of_lt_of_le ht0 hle
  rw [heq s hs, heq t0 ht0]
  refine rho_dual_mono_rpow (B⁻¹)ᵀ Set.univ ht0 hle ?_
  refine Summable.of_nonneg_of_le (fun w => by split_ifs <;> positivity) (fun w => ?_) hsum0
  split_ifs
  · refine le_of_eq ?_; unfold gaussianRho; congr 1
    have hsq_eq : Submission.Math.FlagHom.vecSqNorm (B⁻¹ᵀ *ᵥ fun j => (w j : ℝ)) =
        Submission.Math.GaussianPoisson.vecSqNorm (B⁻¹ᵀ *ᵥ liftZ w) := rfl
    rw [hsq_eq]; field_simp [ht0.ne']
  · exact (gaussianRho_pos _ _).le

/-- Deterministic `detB` bound: for ANY `M : InvMod2Matrix m` and `C ≤ m`,
`dualGaussianMassNonzero B s + cycleExtraDualMass B M C s ≤ dualGaussianMassNonzero B (s / 2)`! -/
theorem cycleSublattice_dual_le_half {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) (C : Nat) {s : ℝ} (hs : 0 < s) :
    dualGaussianMassNonzero B s + cycleExtraDualMass B M C s ≤ dualGaussianMassNonzero B (s / 2) := by
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have hsum_2s : Summable (fun y : Fin m → ℤ => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num) hs) 0
  -- Even part `y ∈ 2ℤ^m \ {0}` equals `dualGaussianMassNonzero B s`
  let fEven : (Fin m → ℤ) → ℝ := fun y =>
    if y ≠ 0 ∧ (fun i => (y i : ZMod 2)) = 0 then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
  let fOdd : (Fin m → ℤ) → ℝ := fun y =>
    if (fun i => (y i : ZMod 2)) ≠ 0 ∧
       (∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
    then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
  let fAll : (Fin m → ℤ) → ℝ := fun y =>
    if y ≠ 0 then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
  have hsum_even : Summable fEven :=
    Summable.of_nonneg_of_le (fun y => by dsimp only [fEven]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun y => by dsimp only [fEven]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
  have hsum_odd : Summable fOdd :=
    Summable.of_nonneg_of_le (fun y => by dsimp only [fOdd]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun y => by dsimp only [fOdd]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
  have hsum_all : Summable fAll :=
    Summable.of_nonneg_of_le (fun y => by dsimp only [fAll]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun y => by dsimp only [fAll]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
  -- Bijection `w ↦ 2w` shows `dualGaussianMassNonzero B s = ∑' y, fEven y`
  have heven_eq : dualGaussianMassNonzero B s = ∑' y : Fin m → ℤ, fEven y := by
    let s1 : Set (Fin m → ℤ) := {w | w ≠ 0}
    let s2 : Set (Fin m → ℤ) := {y | y ≠ 0 ∧ (fun i => (y i : ZMod 2)) = 0}
    let e : s1 ≃ s2 :=
      { toFun := fun w => ⟨fun i => 2 * w.val i,
          fun h0 => w.property (funext fun i => by
            have hi : 2 * w.val i = 0 := by simpa only [Pi.zero_apply] using congrFun h0 i
            simp only [Pi.zero_apply]; omega),
          funext fun i => by
            simp only [Pi.zero_apply, Int.cast_mul]
            rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]⟩
        invFun := fun y => ⟨fun i => y.val i / 2, fun h0 => y.property.1 (funext fun i => by
          have h2 : (2 : ℤ) ∣ y.val i := (int_dvd_two_iff_zmod2 (y.val i)).mpr (congrFun y.property.2 i)
          obtain ⟨q, hq⟩ := h2
          have hi : y.val i / 2 = 0 := by simpa only [Pi.zero_apply] using congrFun h0 i
          rw [hq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] at hi
          simp only [Pi.zero_apply, hq, hi, mul_zero])⟩
        left_inv := fun w => Subtype.ext <| funext fun i => Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)
        right_inv := fun y => Subtype.ext <| funext fun i => by
          have h2 : (2 : ℤ) ∣ y.val i := (int_dvd_two_iff_zmod2 (y.val i)).mpr (congrFun y.property.2 i)
          obtain ⟨q, hq⟩ := h2
          dsimp only
          rw [hq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] }
    unfold dualGaussianMassNonzero
    rw [← tsum_subtype_eq_of_support_subset (s := s1)
          (fun w hw => by
            simp only [Function.mem_support, ne_eq] at hw
            by_contra h0
            simp only [s1, Set.mem_ofPred_eq, ne_eq, not_not] at h0
            exact hw (ite_eq_left h0)),
        ← tsum_subtype_eq_of_support_subset (s := s2)
          (fun y hy => by
            simp only [Function.mem_support, ne_eq, fEven] at hy
            by_contra h0
            exact hy (ite_eq_right h0)),
        ← e.tsum_eq]
    refine tsum_congr fun w => ?_
    dsimp only [fEven]
    have hew : (e w).val ≠ 0 ∧ (fun i => ((e w).val i : ZMod 2)) = 0 := (e w).property
    rw [ite_eq_right w.property, ite_eq_left hew]
    change gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w.val)) =
      gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ (fun i => 2 * w.val i)))
    have h2l : liftZ (fun i => 2 * w.val i) = (2 : ℝ) • liftZ w.val := funext fun i => by
      simp only [liftZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    rw [h2l, Matrix.mulVec_smul]; unfold gaussianRho; rw [vecSqNorm_smul]; congr 1
    field_simp [hs.ne']
  have hall_eq : dualGaussianMassNonzero B (s / 2) = ∑' y : Fin m → ℤ, fAll y := by
    unfold dualGaussianMassNonzero; refine tsum_congr fun y => ?_
    dsimp only [fAll]; by_cases hy : y = 0
    · simp only [hy, ne_eq, not_true_eq_false, ↓reduceIte]
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte, one_div_div]
  rw [heven_eq, hall_eq]; change (∑' y, fEven y) + (∑' y, fOdd y) ≤ ∑' y, fAll y
  rw [← hsum_even.tsum_add hsum_odd]
  refine (hsum_even.add hsum_odd).tsum_le_tsum (fun y => ?_) hsum_all
  dsimp only [fEven, fOdd, fAll]
  by_cases hy0 : y = 0
  · subst hy0
    have hz : (fun i : Fin m => (((0 : Fin m → ℤ) i : ℤ) : ZMod 2)) = 0 :=
      funext fun _ => by simp only [Pi.zero_apply, Int.cast_zero]
    simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero, le_refl]
  · rw [ite_eq_left hy0]
    by_cases hmod : (fun i => (y i : ZMod 2)) = 0
    · simp only [hy0, hmod, ne_eq, not_false_eq_true, not_true_eq_false, and_self, false_and, ↓reduceIte, add_zero, le_refl]
    · simp only [hy0, hmod, ne_eq, not_false_eq_true, and_false, true_and, ↓reduceIte, zero_add]
      split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]

-- =====================================================================
-- Section 3: Branch 1 & Branch 2 Markov Bounds for `S12` Extra Dual Mass
-- =====================================================================

/-- Helper: `latticeGaussianMass (B⁻¹)ᵀ (1 / r) 0 = 1 + dualGaussianMassNonzero B r`. -/
private theorem latticeGaussianMass_dual_eq {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    latticeGaussianMass (B⁻¹)ᵀ (1 / r) 0 = 1 + dualGaussianMassNonzero B r := by
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  unfold latticeGaussianMass dualGaussianMassNonzero
  have hsum := summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (one_div_pos.mpr hr) 0
  rw [hsum.tsum_eq_add_tsum_ite 0]
  have hl0 : liftZ (0 : Fin m → ℤ) = 0 := funext fun _ => by simp only [liftZ, Pi.zero_apply, Int.cast_zero]
  simp only [add_zero, hl0, Matrix.mulVec_zero, gaussianRho_zero]

/-- **Branch 1 (`rc2 = 1`) S12 Markov Bound:**
At `s = chi * t_real` (`1415/1000 ≤ chi ≤ 2`), the fraction of nonzero `α ∈ Fin (2^m)` whose
`cycleExtraDualMass B (s12InvMod2Matrix α) C s` exceeds `eVal_e9 / FP_SCALE` is `≤ δ_m / FP_SCALE`! -/
theorem s12_branch1_markov_le {m C chiNum e0_e9 deltaM : Nat}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hC : C ≤ m)
    (hchi_pos : 0 < chiNum) (hchi_le2 : chiNum ≤ 2000) (hdm_pos : 0 < deltaM)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {t_real : ℝ} (ht_pos : 0 < t_real)
    (hdual0 : dualGaussianMassNonzero B t_real ≤ (e0_e9 : ℝ) / (FP_SCALE : ℝ)) :
    let s := ((chiNum : ℝ) / 1000) * t_real
    let num := (2 ^ C) * (1000 ^ m) * (FP_SCALE + e0_e9) * FP_SCALE
    let den := (chiNum ^ m) * deltaM
    let eVal := (num + den - 1) / den
    let Bad : Fin (2 ^ m) → Prop := fun α =>
      ∃ h0 : 0 < α.val, (eVal : ℝ) / (FP_SCALE : ℝ) <
        cycleExtraDualMass B (s12InvMod2Matrix hm40 hm65 h0 α.isLt) C s
    (((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad α)).card : ℝ) /
      ((2 ^ m - 1 : Nat) : ℝ) ≤ (deltaM : ℝ) / (FP_SCALE : ℝ) := by
  intro s num den eVal Bad
  have hpoly_eq : s12PolyLow m = s12LowU32 m := by
    have h := s12PolyLow_eq_flagHom ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt : s12PolyLow m < 2 ^ m :=
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))
  have hirr : Irreducible (gf2Poly m (s12PolyLow m)) := by
    rw [hpoly_eq]; exact (s12_poly_irreducible m hm40 hm65).1
  have hs_pos : 0 < s := mul_pos (div_pos (by exact_mod_cast hchi_pos) (by norm_num)) ht_pos
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  let f : (Fin m → ℤ) → ℝ := fun y => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))
  have hf_nn : ∀ y, 0 ≤ f y := fun y => (gaussianRho_pos _ _).le
  have hf_sum : Summable f := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num) hs_pos) 0
  -- Poisson bound on `∑' y, f y = latticeGaussianMass (B⁻¹)ᵀ (2 / s) 0 ≤ (2 / chi)^m * (1 + e0)`
  have hsum_le : (∑' y : Fin m → ℤ, f y) ≤ (2 / ((chiNum : ℝ) / 1000)) ^ m * (1 + (e0_e9 : ℝ) / (FP_SCALE : ℝ)) := by
    have hs2_pos : 0 < s / 2 := half_pos hs_pos
    have hs2_le : s / 2 ≤ t_real := by
      have hchiR : (chiNum : ℝ) ≤ 2000 := by exact_mod_cast hchi_le2
      dsimp only [s]; nlinarith only [hchiR, ht_pos]
    have hmono : latticeGaussianMass B (s / 2) 0 ≤ latticeGaussianMass B t_real 0 := by
      refine (summable_latticeGaussian B hdet hs2_pos 0).tsum_le_tsum (fun z => ?_)
        (summable_latticeGaussian B hdet ht_pos 0)
      simp only [add_zero]; unfold gaussianRho; apply Real.exp_le_exp.mpr
      have h1 := div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (Submission.Math.GaussianPoisson.vecSqNorm_nonneg (B.mulVec (liftZ z))))
        (pow_pos hs2_pos 2) (pow_le_pow_left₀ hs2_pos.le hs2_le 2)
      have hL : -Real.pi * Submission.Math.GaussianPoisson.vecSqNorm (B.mulVec (liftZ z)) / (s / 2) ^ 2 =
          -(Real.pi * Submission.Math.GaussianPoisson.vecSqNorm (B.mulVec (liftZ z)) / (s / 2) ^ 2) := by ring
      have hR' : -Real.pi * Submission.Math.GaussianPoisson.vecSqNorm (B.mulVec (liftZ z)) / t_real ^ 2 =
          -(Real.pi * Submission.Math.GaussianPoisson.vecSqNorm (B.mulVec (liftZ z)) / t_real ^ 2) := by ring
      rw [hL, hR']; linarith only [h1]
    have hp1 := poisson_lattice_unshifted_nonzero B hdet hs2_pos
    have hp2 := poisson_lattice_unshifted_nonzero B hdet ht_pos
    have h1s : 1 / (s / 2) = 2 / s := one_div_div s 2
    have hlat_eq : (∑' y : Fin m → ℤ, f y) = 1 + dualGaussianMassNonzero B (s / 2) := by
      rw [← latticeGaussianMass_dual_eq B hdet hs2_pos, h1s]
      unfold latticeGaussianMass; exact tsum_congr fun y => by simp only [add_zero, f]
    rw [hlat_eq]
    have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
    have hs2m_pos : 0 < (s / 2) ^ m := pow_pos hs2_pos m
    have hstep1 : (s / 2) ^ m * (1 + dualGaussianMassNonzero B (s / 2)) ≤
        t_real ^ m * (1 + dualGaussianMassNonzero B t_real) := by
      rw [hp1, hp2] at hmono
      have h := mul_le_mul_of_nonneg_right hmono hdet_pos.le
      have hL : (s / 2) ^ m / |B.det| * (1 + dualGaussianMassNonzero B (s / 2)) * |B.det| =
          (s / 2) ^ m * (1 + dualGaussianMassNonzero B (s / 2)) := by field_simp [hdet_pos.ne']
      have hR : t_real ^ m / |B.det| * (1 + dualGaussianMassNonzero B t_real) * |B.det| =
          t_real ^ m * (1 + dualGaussianMassNonzero B t_real) := by field_simp [hdet_pos.ne']
      linarith only [h, hL, hR]
    have hstep2 : 1 + dualGaussianMassNonzero B (s / 2) ≤ (t_real / (s / 2)) ^ m * (1 + dualGaussianMassNonzero B t_real) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hs2m_pos]; linarith only [hstep1]
    have hrat : t_real / (s / 2) = 2 / ((chiNum : ℝ) / 1000) := by
      dsimp only [s]; field_simp [ht_pos.ne', (by exact_mod_cast hchi_pos.ne' : (chiNum : ℝ) ≠ 0)]
    rw [hrat] at hstep2
    exact hstep2.trans (mul_le_mul_of_nonneg_left (by linarith only [hdual0]) (by positivity))
  -- Apply `s12_expected_extra_dual_mass` + `finite_markov_bound`!
  have hexp := s12_expected_extra_dual_mass hirr hpoly_lt hC f hf_nn hf_sum
  set nonZero := (Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0)
  have hcard_nz : nonZero.card = 2 ^ m - 1 := by
    have h1 : nonZero = Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) := by
      ext α; simp only [nonZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hnz_ne : nonZero.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have hc := hcard_nz; rw [he, Finset.card_empty] at hc
    have h2 : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 40) (Nat.pow_le_pow_right (by decide) hm40)
    omega
  let X : Fin (2 ^ m) → ℝ := fun α =>
    ∑' y : Fin m → ℤ,
      if (fun i => (y i : ZMod 2)) ≠ 0 ∧
         (∃ u ∈ dualSubspace m C, (s12MatrixF2 m (s12PolyLow m) α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
      then f y else 0
  set E : ℝ := ((eVal : ℝ) / (FP_SCALE : ℝ)) * ((deltaM : ℝ) / (FP_SCALE : ℝ))
  have havg : (∑ α ∈ nonZero, X α) / (nonZero.card : ℝ) ≤ E := by
    rw [hcard_nz, div_eq_inv_mul, ← one_div]
    refine hexp.trans ?_
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
    have hden_pos : 0 < den := Nat.mul_pos (Nat.pow_pos hchi_pos) hdm_pos
    have hceil : num ≤ eVal * den := by
      dsimp only [eVal]; have hdm := Nat.div_add_mod (num + den - 1) den
      have hml := Nat.mod_lt (num + den - 1) hden_pos; rw [Nat.mul_comm] at hdm; omega
    have hR : (num : ℝ) ≤ (eVal : ℝ) * (den : ℝ) := by exact_mod_cast hceil
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    have hchiR_pos : (0 : ℝ) < (chiNum : ℝ) := by exact_mod_cast hchi_pos
    have hrewL : (2 : ℝ) ^ C / (2 : ℝ) ^ m * ((2 / ((chiNum : ℝ) / 1000)) ^ m * (1 + (e0_e9 : ℝ) / (FP_SCALE : ℝ))) =
        (num : ℝ) / ((chiNum : ℝ) ^ m * (FP_SCALE : ℝ) ^ 2) := by
      dsimp only [num]; push_cast
      rw [div_pow, div_pow, show (2 : ℝ) ^ m / ((chiNum : ℝ) ^ m / 1000 ^ m) = (2 : ℝ) ^ m * 1000 ^ m / (chiNum : ℝ) ^ m by
        field_simp [hchiR_pos.ne']]
      field_simp [hchiR_pos.ne', hFP.ne', (by positivity : (2 : ℝ) ^ m ≠ 0)]
    have hrewR : E = ((eVal : ℝ) * (den : ℝ)) / ((chiNum : ℝ) ^ m * (FP_SCALE : ℝ) ^ 2) := by
      dsimp only [E, den]; push_cast; field_simp [hchiR_pos.ne', hFP.ne']
    rw [hrewL, hrewR]; exact div_le_div_of_nonneg_right hR (by positivity)
  have hdm_Rpos : (0 : ℝ) < (deltaM : ℝ) / (FP_SCALE : ℝ) := div_pos (by exact_mod_cast hdm_pos) (by unfold FP_SCALE; positivity)
  have hmk := finite_markov_bound nonZero hnz_ne X (fun α _ => tsum_nonneg fun y => by split_ifs <;> [exact hf_nn y; exact le_rfl]) hdm_Rpos havg
  have hED_eq : E / ((deltaM : ℝ) / (FP_SCALE : ℝ)) = (eVal : ℝ) / (FP_SCALE : ℝ) := by
    dsimp only [E]; exact mul_div_cancel_right₀ _ hdm_Rpos.ne'
  rw [hcard_nz, hED_eq] at hmk
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)) hmk
  intro α hα
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonZero, Bad] at hα ⊢
  rcases hα with ⟨hnz, h0, hgt⟩
  refine ⟨hnz, ?_⟩
  have hXeq : X α = cycleExtraDualMass B (s12InvMod2Matrix hm40 hm65 h0 α.isLt) C s := rfl
  rw [hXeq]; exact hgt

/-- **Branch 2 (`rc2 ≥ 2`, `2 ∣ rc2`) S12 Markov Bound:**
At `s = √rc2 * (chiNum/1000) * t_real` with `ValidChiNum chiNum` (`chi ≥ 1.415 > √2`),
`t_real ≤ s / 2` ALWAYS holds, so `dual_B(s / 2) ≤ e0 ^ ((rc2 / 2) * (chi^2 / 2)) ≤ powUp eh (rc2 / 2) / FP_SCALE`,
yielding Markov failure `≤ δ_m / FP_SCALE`! -/
theorem s12_branch2_markov_le {m C chiNum e0_e9 deltaM rc2 : Nat}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hC : C ≤ m)
    (hvalid : ValidChiNum chiNum) (he0 : e0_e9 ≤ FP_SCALE) (hdm_pos : 0 < deltaM)
    (hrc2_ge2 : 2 ≤ rc2) (hrc2_even : rc2 % 2 = 0) (hrc2_lt : rc2 / 2 < 4096)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {t_real : ℝ} (ht_pos : 0 < t_real)
    (hdual0 : dualGaussianMassNonzero B t_real ≤ (e0_e9 : ℝ) / (FP_SCALE : ℝ)) :
    let s := Real.sqrt (rc2 : ℝ) * ((chiNum : ℝ) / 1000) * t_real
    let eh := ehFor e0_e9 chiNum
    let num := (2 ^ C) * (FP_SCALE + powUp eh (rc2 / 2)) * FP_SCALE
    let den := (2 ^ m) * deltaM
    let eVal := (num + den - 1) / den
    let Bad : Fin (2 ^ m) → Prop := fun α =>
      ∃ h0 : 0 < α.val, (eVal : ℝ) / (FP_SCALE : ℝ) <
        cycleExtraDualMass B (s12InvMod2Matrix hm40 hm65 h0 α.isLt) C s
    (((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad α)).card : ℝ) /
      ((2 ^ m - 1 : Nat) : ℝ) ≤ (deltaM : ℝ) / (FP_SCALE : ℝ) := by
  intro s eh num den eVal Bad
  have hpoly_eq : s12PolyLow m = s12LowU32 m := by
    have h := s12PolyLow_eq_flagHom ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt : s12PolyLow m < 2 ^ m :=
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))
  have hirr : Irreducible (gf2Poly m (s12PolyLow m)) := by
    rw [hpoly_eq]; exact (s12_poly_irreducible m hm40 hm65).1
  have hchi_pos : 0 < chiNum := lt_of_lt_of_le (by decide) (validChiNum_ge_1415 hvalid)
  have hs_pos : 0 < s := by
    dsimp only [s]; exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < rc2 by omega)))
      (div_pos (by exact_mod_cast hchi_pos) (by norm_num))) ht_pos
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  let f : (Fin m → ℤ) → ℝ := fun y => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))
  have hf_nn : ∀ y, 0 ≤ f y := fun y => (gaussianRho_pos _ _).le
  have hf_sum : Summable f := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num) hs_pos) 0
  -- Key `rpow` monotonicity: `s / 2 ≥ t_real` because `rc2 ≥ 2` and `chi ≥ 1.415 > √2`!
  have hs2_ge : t_real ≤ s / 2 := by
    have hchi2 : (1 : ℝ) ≤ ((chiNum : ℝ) / 1000) ^ 2 / 2 := validChiNum_sq_ge_two hvalid le_rfl
    have hrc2R : (2 : ℝ) ≤ (rc2 : ℝ) := by exact_mod_cast hrc2_ge2
    have hsq : t_real ^ 2 ≤ (s / 2) ^ 2 := by
      dsimp only [s]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (1 : ℝ) ≤ (rc2 : ℝ) * ((chiNum : ℝ) / 1000) ^ 2 / 4 := by nlinarith only [hchi2, hrc2R]
      nlinarith only [h1, sq_nonneg t_real]
    exact le_of_sq_le_sq hsq (half_pos hs_pos).le
  have hexp_eq : ((s / 2) / t_real) ^ 2 = ((rc2 / 2 : Nat) : ℝ) * (((chiNum : ℝ) / 1000) ^ 2 / 2) := by
    have hrc2_eq : (rc2 : ℝ) = 2 * ((rc2 / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : rc2 = 2 * (rc2 / 2))
    dsimp only [s]
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrc2_eq]
    field_simp [ht_pos.ne']
  have hsum_le : (∑' y : Fin m → ℤ, f y) ≤ 1 + (powUp eh (rc2 / 2) : ℝ) / (FP_SCALE : ℝ) := by
    have hs2_pos : 0 < s / 2 := half_pos hs_pos
    have h1s : 1 / (s / 2) = 2 / s := one_div_div s 2
    have hlat_eq : (∑' y : Fin m → ℤ, f y) = 1 + dualGaussianMassNonzero B (s / 2) := by
      rw [← latticeGaussianMass_dual_eq B hdet hs2_pos, h1s]
      unfold latticeGaussianMass; exact tsum_congr fun y => by simp only [add_zero, f]
    rw [hlat_eq]
    have hrp := dualGaussianMassNonzero_rpow_le B hdet ht_pos hs2_ge
    rw [hexp_eq] at hrp
    have hnn : 0 ≤ dualGaussianMassNonzero B t_real := dualGaussianMassNonzero_nonneg B t_real
    have hmono := Real.rpow_le_rpow hnn hdual0 (by positivity : (0 : ℝ) ≤ ((rc2 / 2 : Nat) : ℝ) * (((chiNum : ℝ) / 1000) ^ 2 / 2))
    have heh := ehFor_powUp_sound (n := rc2 / 2) he0 hvalid le_rfl hrc2_lt
    linarith only [hrp, hmono, heh]
  -- Apply `s12_expected_extra_dual_mass` + `finite_markov_bound`!
  have hexp := s12_expected_extra_dual_mass hirr hpoly_lt hC f hf_nn hf_sum
  set nonZero := (Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0)
  have hcard_nz : nonZero.card = 2 ^ m - 1 := by
    have h1 : nonZero = Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) := by
      ext α; simp only [nonZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hnz_ne : nonZero.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have hc := hcard_nz; rw [he, Finset.card_empty] at hc
    have h2 : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 40) (Nat.pow_le_pow_right (by decide) hm40)
    omega
  let X : Fin (2 ^ m) → ℝ := fun α =>
    ∑' y : Fin m → ℤ,
      if (fun i => (y i : ZMod 2)) ≠ 0 ∧
         (∃ u ∈ dualSubspace m C, (s12MatrixF2 m (s12PolyLow m) α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
      then f y else 0
  set E : ℝ := ((eVal : ℝ) / (FP_SCALE : ℝ)) * ((deltaM : ℝ) / (FP_SCALE : ℝ))
  have havg : (∑ α ∈ nonZero, X α) / (nonZero.card : ℝ) ≤ E := by
    rw [hcard_nz, div_eq_inv_mul, ← one_div]
    refine hexp.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_)
    have hden_pos : 0 < den := Nat.mul_pos (Nat.two_pow_pos m) hdm_pos
    have hceil : num ≤ eVal * den := by
      dsimp only [eVal]; have hdm := Nat.div_add_mod (num + den - 1) den
      have hml := Nat.mod_lt (num + den - 1) hden_pos; rw [Nat.mul_comm] at hdm; omega
    have hR : (num : ℝ) ≤ (eVal : ℝ) * (den : ℝ) := by exact_mod_cast hceil
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    have hrewL : (2 : ℝ) ^ C / (2 : ℝ) ^ m * (1 + (powUp eh (rc2 / 2) : ℝ) / (FP_SCALE : ℝ)) =
        (num : ℝ) / ((2 : ℝ) ^ m * (FP_SCALE : ℝ) ^ 2) := by
      dsimp only [num]; push_cast; field_simp [hFP.ne', (by positivity : (2 : ℝ) ^ m ≠ 0)]
    have hrewR : E = ((eVal : ℝ) * (den : ℝ)) / ((2 : ℝ) ^ m * (FP_SCALE : ℝ) ^ 2) := by
      dsimp only [E, den]; push_cast; field_simp [hFP.ne', (by positivity : (2 : ℝ) ^ m ≠ 0)]
    rw [hrewL, hrewR]; exact div_le_div_of_nonneg_right hR (by positivity)
  have hdm_Rpos : (0 : ℝ) < (deltaM : ℝ) / (FP_SCALE : ℝ) := div_pos (by exact_mod_cast hdm_pos) (by unfold FP_SCALE; positivity)
  have hmk := finite_markov_bound nonZero hnz_ne X (fun α _ => tsum_nonneg fun y => by split_ifs <;> [exact hf_nn y; exact le_rfl]) hdm_Rpos havg
  have hED_eq : E / ((deltaM : ℝ) / (FP_SCALE : ℝ)) = (eVal : ℝ) / (FP_SCALE : ℝ) := by
    dsimp only [E]; exact mul_div_cancel_right₀ _ hdm_Rpos.ne'
  rw [hcard_nz, hED_eq] at hmk
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)) hmk
  intro α hα
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonZero, Bad] at hα ⊢
  rcases hα with ⟨hnz, h0, hgt⟩
  refine ⟨hnz, ?_⟩
  have hXeq : X α = cycleExtraDualMass B (s12InvMod2Matrix hm40 hm65 h0 α.isLt) C s := rfl
  rw [hXeq]; exact hgt

-- =====================================================================
-- Section 4: `GoodAlphas`, 5-Subspace Markov Union Bound & `eps1FifoParam` Soundness
-- =====================================================================

/-- Exact 5 primary `(m_sub, r2)` pairs checked by `evalTower1FifoNatParam` for Light vs Heavy. -/
def prim5List (isHeavy : Bool) : List (Nat × Nat) :=
  if isHeavy then [(1, 1), (2, 1), (3, 2), (5, 8), (9, 128)]
  else [(1, 1), (2, 1), (3, 2), (4, 4), (6, 16)]

/-- Helper: integer `eVal` (extra dual mass Markov bound `× 10^9`) for primary subspace `(m_sub, r2)`. -/
def primEValNat (m : Nat) (isHeavy : Bool) (chiNum e0_e9 d2_e9 mSub r2 : Nat) : Nat :=
  let d := towerLevelDesc m isHeavy mSub
  let C := m - d.loBits
  let rc2 := r2 / (4 ^ d.cShift)
  let deltaM := deltaM1FifoParam d2_e9 mSub
  let eh := ehFor e0_e9 chiNum
  if rc2 == 1 then
    let num := (2 ^ C) * (1000 ^ m) * (FP_SCALE + e0_e9) * FP_SCALE
    let den := (chiNum ^ m) * deltaM
    (num + den - 1) / den
  else
    let num := (2 ^ C) * (FP_SCALE + powUp eh (rc2 / 2)) * FP_SCALE
    let den := (2 ^ m) * deltaM
    (num + den - 1) / den

/-- Exact `GoodAlphas` event on `ps : List (BitVec 64 × BitVec 64)` for `B_sup` at `(t_real, chiNum, e0_e9, d2_e9)`:
1. Every cycle draws a nonzero `α_c ∈ (0, 2^m)`, AND
2. Each of the 5 primary subspaces satisfies its exact `primEValNat` Markov bound! -/
def GoodAlphas {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (B_sup : Matrix (Fin m) (Fin m) ℝ)
    (t_real : ℝ) (chiNum e0_e9 d2_e9 : Nat) (ps : List (BitVec 64 × BitVec 64)) : Prop :=
  let nCyc := if isHeavy then 3 else 2
  let alphas := ps.map (flagPairAlpha m)
  (∀ c, c < nCyc → 0 < alphas.getD c 0 ∧ alphas.getD c 0 < 2 ^ m) ∧
  (∀ pair ∈ prim5List isHeavy,
    let mSub := pair.1
    let r2 := pair.2
    let d := towerLevelDesc m isHeavy mSub
    ∃ (h0 : 0 < alphas.getD d.cycIdx 0) (hlt : alphas.getD d.cycIdx 0 < 2 ^ m),
      cycleExtraDualMass B_sup (s12InvMod2Matrix hm40 hm65 h0 hlt) (m - d.loBits)
        (Real.sqrt ((r2 / 4 ^ d.cShift : Nat) : ℝ) * ((chiNum : ℝ) / 1000) * t_real) ≤
        (primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub r2 : ℝ) / (FP_SCALE : ℝ))

/-- Kernel-checked descriptor properties for the 5 primary subspaces across ALL `40 ≤ m ≤ 65`. -/
private theorem prim5_desc_valid :
    ∀ kIdx : Fin 26, ∀ isHeavy : Bool,
      let m := 40 + kIdx.val
      let nCyc := if isHeavy then 3 else 2
      (prim5List isHeavy).all fun p =>
        let d := towerLevelDesc m isHeavy p.1
        let rc2 := p.2 / 4 ^ d.cShift
        decide (1 ≤ p.1 ∧ p.1 ≤ towerLevels isHeavy ∧ d.cycIdx < nCyc ∧
          d.loBits ≤ m ∧ 4 ^ d.cShift ≤ p.2 ∧ p.2 % (4 ^ d.cShift) = 0 ∧
          (rc2 = 1 ∨ (2 ≤ rc2 ∧ rc2 % 2 = 0 ∧ 2 * rc2 < 4096))) := by
  decide

/-- **Master `drawFlagPairs` Failure Bound (`prEvent_drawFlagPairs_good_miss_le`):**
For ANY `40 ≤ m ≤ 65`, `ValidChiNum chiNum`, `e0_e9 ≤ FP_SCALE`, `0 < d2_e9 ≤ FP_SCALE`,
and `B_sup` with `dualGaussianMassNonzero B_sup t_real ≤ e0_e9 / FP_SCALE`,
`Pr[drawFlagPairs nCyc misses GoodAlphas] ≤ ENNReal.ofReal (d2_e9 / FP_SCALE + 46 / 10000)`! -/
theorem prEvent_drawFlagPairs_good_miss_le {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (B_sup : Matrix (Fin m) (Fin m) ℝ) (hdet : B_sup.det ≠ 0)
    {t_real : ℝ} (ht_pos : 0 < t_real)
    {chiNum e0_e9 d2_e9 : Nat} (hvalid : ValidChiNum chiNum)
    (he0 : e0_e9 ≤ FP_SCALE) (hd2_pos : 0 < d2_e9)
    (hdual0 : dualGaussianMassNonzero B_sup t_real ≤ (e0_e9 : ℝ) / (FP_SCALE : ℝ)) :
    let nCyc := if isHeavy then 3 else 2
    Pr{let ps ← drawFlagPairs nCyc}[¬GoodAlphas hm40 hm65 isHeavy B_sup t_real chiNum e0_e9 d2_e9 ps] ≤
      ENNReal.ofReal ((d2_e9 : ℝ) / (FP_SCALE : ℝ) + 451 / 100000) := by
  intro nCyc
  have hchi_pos : 0 < chiNum := lt_of_lt_of_le (by decide) (validChiNum_ge_1415 hvalid)
  have hchi_le2 : chiNum ≤ 2000 := by rcases hvalid with rfl | rfl | rfl | rfl <;> decide
  have hp5 := List.all_eq_true.mp (prim5_desc_valid ⟨m - 40, by omega⟩ isHeavy)
  simp only [show 40 + (m - 40) = m by omega, decide_eq_true_eq] at hp5
  -- Helper: single-primary Markov bound for any `pair ∈ prim5List isHeavy`!
  have hprim_mk : ∀ pair ∈ prim5List isHeavy,
      let d := towerLevelDesc m isHeavy pair.1
      let rc2 := pair.2 / 4 ^ d.cShift
      let Bad : Fin (2 ^ m) → Prop := fun α =>
        ∃ h0 : 0 < α.val, (primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 : ℝ) / (FP_SCALE : ℝ) <
          cycleExtraDualMass B_sup (s12InvMod2Matrix hm40 hm65 h0 α.isLt) (m - d.loBits)
            (Real.sqrt (rc2 : ℝ) * ((chiNum : ℝ) / 1000) * t_real)
      (((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad α)).card : ℝ) /
        ((2 ^ m - 1 : Nat) : ℝ) ≤ (deltaM1FifoParam d2_e9 pair.1 : ℝ) / (FP_SCALE : ℝ) := fun pair hmem => by
    have hv := hp5 pair hmem
    have hdm_pos : 0 < deltaM1FifoParam d2_e9 pair.1 := by
      unfold deltaM1FifoParam; split_ifs <;> omega
    rcases hv.2.2.2.2.2.2 with hrc1 | ⟨hrc2, hrc_ev, hrc_lt⟩
    · have hmk := s12_branch1_markov_le hm40 hm65 (by omega : m - (towerLevelDesc m isHeavy pair.1).loBits ≤ m)
        hchi_pos hchi_le2 hdm_pos B_sup hdet ht_pos hdual0
      have hbeq : (pair.2 / 4 ^ (towerLevelDesc m isHeavy pair.1).cShift == 1) = true := beq_iff_eq.mpr hrc1
      have heval_eq : primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 =
          ((2 ^ (m - (towerLevelDesc m isHeavy pair.1).loBits) * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE +
            chiNum ^ m * deltaM1FifoParam d2_e9 pair.1 - 1) / (chiNum ^ m * deltaM1FifoParam d2_e9 pair.1)) := by
        unfold primEValNat; dsimp only; rw [hbeq]; rfl
      have hsq1 : Real.sqrt ((pair.2 / 4 ^ (towerLevelDesc m isHeavy pair.1).cShift : Nat) : ℝ) *
          ((chiNum : ℝ) / 1000) * t_real = ((chiNum : ℝ) / 1000) * t_real := by
        rw [hrc1]; simp only [Nat.cast_one, Real.sqrt_one, one_mul]
      simpa only [heval_eq, hsq1] using hmk
    · have hmk := s12_branch2_markov_le hm40 hm65 (by omega : m - (towerLevelDesc m isHeavy pair.1).loBits ≤ m)
        hvalid he0 hdm_pos hrc2 hrc_ev (by omega) B_sup hdet ht_pos hdual0
      have hbeq : (pair.2 / 4 ^ (towerLevelDesc m isHeavy pair.1).cShift == 1) = false := beq_false_of_ne (by omega)
      have heval_eq : primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 =
          ((2 ^ (m - (towerLevelDesc m isHeavy pair.1).loBits) *
              (FP_SCALE + powUp (ehFor e0_e9 chiNum) (pair.2 / 4 ^ (towerLevelDesc m isHeavy pair.1).cShift / 2)) * FP_SCALE +
            2 ^ m * deltaM1FifoParam d2_e9 pair.1 - 1) / (2 ^ m * deltaM1FifoParam d2_e9 pair.1)) := by
        unfold primEValNat; dsimp only; rw [hbeq]; rfl
      simpa only [heval_eq] using hmk
  -- Instantiate `prEvent_drawFlagPairs_five_bad_le` on the 5 elements of `prim5List isHeavy`!
  set p1 := (prim5List isHeavy).getD 0 (1, 1)
  set p2 := (prim5List isHeavy).getD 1 (2, 1)
  set p3 := (prim5List isHeavy).getD 2 (3, 2)
  set p4 := (prim5List isHeavy).getD 3 (4, 4)
  set p5 := (prim5List isHeavy).getD 4 (6, 16)
  have hm1 : p1 ∈ prim5List isHeavy := by cases isHeavy <;> decide
  have hm2 : p2 ∈ prim5List isHeavy := by cases isHeavy <;> decide
  have hm3 : p3 ∈ prim5List isHeavy := by cases isHeavy <;> decide
  have hm4 : p4 ∈ prim5List isHeavy := by cases isHeavy <;> decide
  have hm5 : p5 ∈ prim5List isHeavy := by cases isHeavy <;> decide
  let mkBad : Nat × Nat → Fin (2 ^ m) → Prop := fun pair α =>
    let d := towerLevelDesc m isHeavy pair.1
    ∃ h0 : 0 < α.val, (primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 : ℝ) / (FP_SCALE : ℝ) <
      cycleExtraDualMass B_sup (s12InvMod2Matrix hm40 hm65 h0 α.isLt) (m - d.loBits)
        (Real.sqrt ((pair.2 / 4 ^ d.cShift : Nat) : ℝ) * ((chiNum : ℝ) / 1000) * t_real)
  have h5 := prEvent_drawFlagPairs_five_bad_le (n := nCyc) (by omega) (by omega)
    (towerLevelDesc m isHeavy p1.1).cycIdx (towerLevelDesc m isHeavy p2.1).cycIdx
    (towerLevelDesc m isHeavy p3.1).cycIdx (towerLevelDesc m isHeavy p4.1).cycIdx
    (towerLevelDesc m isHeavy p5.1).cycIdx
    (hp5 p1 hm1).2.2.1 (hp5 p2 hm2).2.2.1 (hp5 p3 hm3).2.2.1 (hp5 p4 hm4).2.2.1 (hp5 p5 hm5).2.2.1
    (mkBad p1) (mkBad p2) (mkBad p3) (mkBad p4) (mkBad p5)
    (δ1 := (deltaM1FifoParam d2_e9 p1.1 : ℝ) / (FP_SCALE : ℝ))
    (δ2 := (deltaM1FifoParam d2_e9 p2.1 : ℝ) / (FP_SCALE : ℝ))
    (δ3 := (deltaM1FifoParam d2_e9 p3.1 : ℝ) / (FP_SCALE : ℝ))
    (δ4 := (deltaM1FifoParam d2_e9 p4.1 : ℝ) / (FP_SCALE : ℝ))
    (δ5 := (deltaM1FifoParam d2_e9 p5.1 : ℝ) / (FP_SCALE : ℝ))
    (by unfold FP_SCALE; positivity) (by unfold FP_SCALE; positivity) (by unfold FP_SCALE; positivity)
    (by unfold FP_SCALE; positivity) (by unfold FP_SCALE; positivity)
    (by convert hprim_mk p1 hm1) (by convert hprim_mk p2 hm2) (by convert hprim_mk p3 hm3)
    (by convert hprim_mk p4 hm4) (by convert hprim_mk p5 hm5)
  -- Relate `¬GoodAlphas` on support of `drawFlagPairs nCyc` to the 5-bad union event!
  let _ : MeasurableSpace (List (BitVec 64 × BitVec 64)) := ⊤
  have : DiscreteMeasurableSpace (List (BitVec 64 × BitVec 64)) := ⟨fun _ => trivial⟩
  have hmono_ev : Pr{let ps ← drawFlagPairs nCyc}[¬GoodAlphas hm40 hm65 isHeavy B_sup t_real chiNum e0_e9 d2_e9 ps] ≤
      Pr{let ps ← drawFlagPairs nCyc}[
        let as := ps.map (flagPairAlpha m)
        (∃ c < nCyc, as.getD c 0 = 0) ∨
        (∃ h : as.getD (towerLevelDesc m isHeavy p1.1).cycIdx 0 < 2 ^ m, as.getD (towerLevelDesc m isHeavy p1.1).cycIdx 0 ≠ 0 ∧ mkBad p1 ⟨as.getD (towerLevelDesc m isHeavy p1.1).cycIdx 0, h⟩) ∨
        (∃ h : as.getD (towerLevelDesc m isHeavy p2.1).cycIdx 0 < 2 ^ m, as.getD (towerLevelDesc m isHeavy p2.1).cycIdx 0 ≠ 0 ∧ mkBad p2 ⟨as.getD (towerLevelDesc m isHeavy p2.1).cycIdx 0, h⟩) ∨
        (∃ h : as.getD (towerLevelDesc m isHeavy p3.1).cycIdx 0 < 2 ^ m, as.getD (towerLevelDesc m isHeavy p3.1).cycIdx 0 ≠ 0 ∧ mkBad p3 ⟨as.getD (towerLevelDesc m isHeavy p3.1).cycIdx 0, h⟩) ∨
        (∃ h : as.getD (towerLevelDesc m isHeavy p4.1).cycIdx 0 < 2 ^ m, as.getD (towerLevelDesc m isHeavy p4.1).cycIdx 0 ≠ 0 ∧ mkBad p4 ⟨as.getD (towerLevelDesc m isHeavy p4.1).cycIdx 0, h⟩) ∨
        (∃ h : as.getD (towerLevelDesc m isHeavy p5.1).cycIdx 0 < 2 ^ m, as.getD (towerLevelDesc m isHeavy p5.1).cycIdx 0 ≠ 0 ∧ mkBad p5 ⟨as.getD (towerLevelDesc m isHeavy p5.1).cycIdx 0, h⟩)] := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    refine MeasureTheory.measure_mono fun ps hnot => ?_
    simp only [Set.mem_ofPred_eq] at hnot ⊢
    set as := ps.map (flagPairAlpha m)
    have halt : ∀ c, as.getD c 0 < 2 ^ m := fun c => by
      dsimp only [as]; rw [List.getD_eq_getElem?_getD]
      cases hget : (ps.map (flagPairAlpha m))[c]? with
      | none => simp only [Option.getD_none]; exact Nat.two_pow_pos m
      | some v =>
        simp only [Option.getD_some]
        have hmem : v ∈ ps.map (flagPairAlpha m) := List.mem_of_getElem? hget
        rcases List.mem_map.mp hmem with ⟨q, _, rfl⟩
        exact Nat.mod_lt _ (Nat.two_pow_pos m)
    by_cases hzero : ∃ c < nCyc, as.getD c 0 = 0
    · exact Or.inl hzero
    · push Not at hzero
      right
      have hpos_all : ∀ c < nCyc, 0 < as.getD c 0 ∧ as.getD c 0 < 2 ^ m := fun c hc =>
        ⟨Nat.pos_of_ne_zero (hzero c hc), halt c⟩
      have hnot5 : ¬(∀ pair ∈ prim5List isHeavy,
          let d := towerLevelDesc m isHeavy pair.1
          ∃ (h0 : 0 < as.getD d.cycIdx 0) (hlt : as.getD d.cycIdx 0 < 2 ^ m),
            cycleExtraDualMass B_sup (s12InvMod2Matrix hm40 hm65 h0 hlt) (m - d.loBits)
              (Real.sqrt ((pair.2 / 4 ^ d.cShift : Nat) : ℝ) * ((chiNum : ℝ) / 1000) * t_real) ≤
              (primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 : ℝ) / (FP_SCALE : ℝ)) :=
        fun h => hnot ⟨hpos_all, h⟩
      push Not at hnot5
      obtain ⟨pair, hpair_mem, hpair_bad⟩ := hnot5
      have hcases : pair = p1 ∨ pair = p2 ∨ pair = p3 ∨ pair = p4 ∨ pair = p5 := by
        cases isHeavy
        · dsimp only [prim5List, p1, p2, p3, p4, p5, List.getD] at hpair_mem ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hpair_mem ⊢
          exact hpair_mem
        · dsimp only [prim5List, p1, p2, p3, p4, p5, List.getD] at hpair_mem ⊢
          simp only [↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hpair_mem ⊢
          exact hpair_mem
      have mk_bad_of : ∀ q ∈ prim5List isHeavy, pair = q →
          ∃ h : as.getD (towerLevelDesc m isHeavy q.1).cycIdx 0 < 2 ^ m,
            as.getD (towerLevelDesc m isHeavy q.1).cycIdx 0 ≠ 0 ∧
            mkBad q ⟨as.getD (towerLevelDesc m isHeavy q.1).cycIdx 0, h⟩ := fun q hqm heq => by
        subst heq
        have hc := (hp5 pair hqm).2.2.1
        have hp := hpos_all _ hc
        have hbad : ∀ (h0 : 0 < as.getD (towerLevelDesc m isHeavy pair.1).cycIdx 0)
            (hlt : as.getD (towerLevelDesc m isHeavy pair.1).cycIdx 0 < 2 ^ m),
            (primEValNat m isHeavy chiNum e0_e9 d2_e9 pair.1 pair.2 : ℝ) / (FP_SCALE : ℝ) <
              cycleExtraDualMass B_sup (s12InvMod2Matrix hm40 hm65 h0 hlt) (m - (towerLevelDesc m isHeavy pair.1).loBits)
                (Real.sqrt ((pair.2 / 4 ^ (towerLevelDesc m isHeavy pair.1).cShift : Nat) : ℝ) * ((chiNum : ℝ) / 1000) * t_real) := by
          intro h0 hlt; by_contra hle; push Not at hle; exact hpair_bad ⟨h0, hlt, hle⟩
        exact ⟨hp.2, hp.1.ne', hp.1, hbad hp.1 hp.2⟩
      rcases hcases with h | h | h | h | h
      · exact Or.inl (mk_bad_of p1 hm1 h)
      · exact Or.inr (Or.inl (mk_bad_of p2 hm2 h))
      · exact Or.inr (Or.inr (Or.inl (mk_bad_of p3 hm3 h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mk_bad_of p4 hm4 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mk_bad_of p5 hm5 h))))
  refine hmono_ev.trans (h5.trans ?_)
  -- Bound `nCyc / 2^m ≤ 1 / 10000` and sum of 5 `deltaM1FifoParam` = `d2_e9 / FP_SCALE + 45 / 10000`!
  have hsum5 : (deltaM1FifoParam d2_e9 p1.1 : ℝ) / (FP_SCALE : ℝ) +
      (deltaM1FifoParam d2_e9 p2.1 : ℝ) / (FP_SCALE : ℝ) +
      (deltaM1FifoParam d2_e9 p3.1 : ℝ) / (FP_SCALE : ℝ) +
      (deltaM1FifoParam d2_e9 p4.1 : ℝ) / (FP_SCALE : ℝ) +
      (deltaM1FifoParam d2_e9 p5.1 : ℝ) / (FP_SCALE : ℝ) =
      (d2_e9 : ℝ) / (FP_SCALE : ℝ) + 45 / 10000 := by
    cases isHeavy <;> (dsimp only [p1, p2, p3, p4, p5, prim5List, deltaM1FifoParam, FP_SCALE]; norm_num; ring)
  have hnc_le : (nCyc : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (1 / 100000 : ℝ) := by
    have hnat : nCyc * 100000 ≤ 2 ^ m := by
      have h2 : 2 ^ 40 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm40
      have h3 : nCyc * 100000 ≤ 2 ^ 40 := by cases isHeavy <;> decide
      omega
    have hR : (nCyc : ℝ) * 100000 ≤ ((2 ^ m : Nat) : ℝ) := by exact_mod_cast hnat
    have hdiv : (nCyc : ℝ) / ((2 ^ m : Nat) : ℝ) ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.two_pow_pos m) (by norm_num)]; linarith only [hR]
    have heq : (nCyc : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((nCyc : ℝ) / ((2 ^ m : Nat) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.two_pow_pos m), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [heq]; exact ENNReal.ofReal_le_ofReal hdiv
  rw [hsum5]
  refine (add_le_add hnc_le le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

-- =====================================================================
-- Section 5: Lifting `GoodPsi` + `GoodAlphas` to `eps1FifoParam` Soundness!
-- =====================================================================

/-- Kernel check that `(towerLevelDesc m isHeavy mSub)` matches the `(cycIdx, j, C)` extracted by
`eps1FifoDirectParam` / `eps1FifoParam` across ALL `40 ≤ m ≤ 65`, Light & Heavy, and all `1 ≤ mSub ≤ L_f`! -/
private theorem towerDesc_matches_buildCLists :
    ∀ kIdx : Fin 26, ∀ isHeavy : Bool, ∀ lIdx : Fin (towerLevels isHeavy),
      let m := 40 + kIdx.val
      let mSub := lIdx.val + 1
      let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
      let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
      let CLists := buildCLists m cycLens aList
      let d := towerLevelDesc m isHeavy mSub
      let off := if d.cycIdx == 0 then 0 else if d.cycIdx == 1 then cycLens.getD 0 0 else cycLens.getD 0 0 + cycLens.getD 1 0
      d.cShift = d.cycIdx ∧
      off < mSub ∧
      m - d.loBits = (CLists.getD d.cycIdx []).getD (mSub - off - 1) 0 := by
  decide

private theorem buildCLists_light_eq (m : Nat) :
    ∃ cl0 cl1 : List Nat, buildCLists m [5, 6] (aLight1Fifo m) = [cl0, cl1] :=
  ⟨_, _, rfl⟩

private theorem buildCLists_heavy_eq (m : Nat) :
    ∃ cl0 cl1 cl2 : List Nat, buildCLists m [4, 4, 5] (aHeavy1Fifo m) = [cl0, cl1, cl2] :=
  ⟨_, _, _, rfl⟩

private abbrev eps1FifoParam_findCycle_eq := @eps1FifoParam.findCycle.eq_def
private abbrev eps1FifoDirectParam_findCycle_eq := @eps1FifoDirectParam.findCycle.eq_def

/-- Fast step-by-step evaluation of `eps1FifoParam` on concrete `(mSub, r2)` without ever unfolding `powUp`/`ehFor`. -/
local macro "eval_eps_step" : tactic => `(tactic| (
  unfold Submission.Tower.eps1FifoParam
  try simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, List.cons_append, List.nil_append, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]
  rw [eps1FifoParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil, beq_self_eq_true,
    decide_true, decide_false]
  try rw [eps1FifoParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil, beq_self_eq_true,
    decide_true, decide_false]
  try rw [eps1FifoParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil, beq_self_eq_true,
    decide_true, decide_false]
  try unfold Submission.Tower.eps1FifoDirectParam
  try simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  try rw [eps1FifoDirectParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true, decide_false]
  try rw [eps1FifoDirectParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true, decide_false]
  try rw [eps1FifoDirectParam_findCycle_eq]
  try simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceBEq, Nat.reduceLT, Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true, decide_false]))

/-- **Master `eps1FifoParam` Soundness (`goodAlphas_eps_sound`):**
Under `GoodPsi` (`dual_B_sup(t_real) ≤ e0_e9 / FP_SCALE`) and `GoodAlphas`, for EVERY query
`(mSub, r2)` used in `evalTower1FifoNatParam` (`(1, 1), (1, 2), (2, 2)`, and `(j - 1, 2^(j - 3))`
for `3 ≤ j ≤ L_f`), whenever `eps1FifoParam ... mSub r2 < 10 ^ 18` (guaranteed by `cert.ok = true`),
the exact smoothing error of `M_{mSub} = 2^{d.cShift} • cycleSublattice M_ci C`
at scale `s = √r2 * s0_real` is bounded by `eps1FifoParam ... mSub r2 / FP_SCALE`! -/
theorem goodAlphas_eps_sound {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (B_sup : Matrix (Fin m) (Fin m) ℝ) (hdet : B_sup.det ≠ 0)
    {t_real s0_real : ℝ} (ht_pos : 0 < t_real)
    {chiNum e0_e9 d2_e9 : Nat} (hvalid : ValidChiNum chiNum)
    (hchi_eq : s0_real = ((chiNum : ℝ) / 1000) * t_real)
    (he0 : e0_e9 ≤ FP_SCALE)
    (hdual0 : dualGaussianMassNonzero B_sup t_real ≤ (e0_e9 : ℝ) / (FP_SCALE : ℝ))
    {ps : List (BitVec 64 × BitVec 64)}
    (hGA : GoodAlphas hm40 hm65 isHeavy B_sup t_real chiNum e0_e9 d2_e9 ps)
    (mSub r2 : Nat) (hmSub1 : 1 ≤ mSub) (hmSubL : mSub ≤ towerLevels isHeavy)
    (hr2_query : (mSub = 1 ∧ r2 = 1) ∨ (mSub = 1 ∧ r2 = 2) ∨ (mSub = 2 ∧ r2 = 2) ∨
      (2 ≤ mSub ∧ r2 = 2 ^ (mSub - 2)))
    (hlt_inf :
      let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
      let rRands := if isHeavy then [3, 1, 1] else [4, 1]
      let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
      let CLists := buildCLists m cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9 mSub r2 < 10 ^ 18) :
    let d := towerLevelDesc m isHeavy mSub
    let alphas := ps.map (flagPairAlpha m)
    let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
    let rRands := if isHeavy then [3, 1, 1] else [4, 1]
    let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
    let CLists := buildCLists m cycLens aList
    let c1 := cycLens.getD 0 0
    let c2 := cycLens.getD 1 0
    let primR2 : List (Nat × Nat) :=
      [(1, 1), (2, 1), (3, 2)] ++
      (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
      (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
      (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
    have hc_lt : d.cycIdx < (if isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨mSub - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show mSub - 1 + 1 = mSub by omega] at ht
      exact ht.2.2.2.1
    let M := s12InvMod2Matrix hm40 hm65 (hGA.1 d.cycIdx hc_lt).1 (hGA.1 d.cycIdx hc_lt).2
    let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
    let s := Real.sqrt (r2 : ℝ) * s0_real
    dualGaussianMassNonzero B_lvl s + cycleExtraDualMass B_lvl M (m - d.loBits) s ≤
      (eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9 mSub r2 : ℝ) / (FP_SCALE : ℝ) := by
  intro d alphas cycLens rRands aList CLists c1 c2 primR2 hc_lt M B_lvl s
  have hchi_pos : 0 < chiNum := lt_of_lt_of_le (by decide) (validChiNum_ge_1415 hvalid)
  have hs0_pos : 0 < s0_real := by rw [hchi_eq]; exact mul_pos (div_pos (by exact_mod_cast hchi_pos) (by norm_num)) ht_pos
  have hr2_pos : 0 < r2 := by rcases hr2_query with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> positivity
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr2_pos)) hs0_pos
  have h2c_pos : (0 : ℝ) < ((2 ^ d.cShift : Nat) : ℝ) := by positivity
  -- Rewrite `B_lvl = (2^d.cShift) • B_sup` via scaling lemmas!
  have hscale_eq : dualGaussianMassNonzero B_lvl s + cycleExtraDualMass B_lvl M (m - d.loBits) s =
      dualGaussianMassNonzero B_sup (s / ((2 ^ d.cShift : Nat) : ℝ)) +
      cycleExtraDualMass B_sup M (m - d.loBits) (s / ((2 ^ d.cShift : Nat) : ℝ)) := by
    rw [dualGaussianMassNonzero_smul B_sup hdet h2c_pos, cycleExtraDualMass_smul B_sup hdet M (m - d.loBits) h2c_pos]
  rw [hscale_eq]
  -- Helper A: deterministic `detB` bound whenever `4^(ci + 1) ≤ 2 * r2 ∧ 4^(ci + 1) ∣ 2 * r2`!
  have hdetB_sound : ∀ (kExp : Nat),
      4 ^ (d.cShift + 1) ≤ 2 * r2 → (2 * r2) % (4 ^ (d.cShift + 1)) = 0 →
      kExp = (2 * r2) / (4 ^ (d.cShift + 1)) → kExp < 4096 →
      dualGaussianMassNonzero B_sup (s / ((2 ^ d.cShift : Nat) : ℝ)) +
        cycleExtraDualMass B_sup M (m - d.loBits) (s / ((2 ^ d.cShift : Nat) : ℝ)) ≤
        (powUp (ehFor e0_e9 chiNum) kExp : ℝ) / (FP_SCALE : ℝ) := fun kExp hle hmod hkEq hkLt => by
    have hhalf := cycleSublattice_dual_le_half B_sup hdet M (m - d.loBits) (div_pos hs_pos h2c_pos)
    refine hhalf.trans ?_
    set sH : ℝ := s / ((2 ^ d.cShift : Nat) : ℝ) / 2
    have hdiv_eq : (2 * r2 : ℝ) = ((4 ^ (d.cShift + 1) : Nat) : ℝ) * (kExp : ℝ) := by
      have hnat : 2 * r2 = 4 ^ (d.cShift + 1) * kExp := by
        rw [hkEq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
      exact_mod_cast hnat
    have hk_pos : 1 ≤ kExp := by
      rw [hkEq]; exact Nat.div_pos hle (by positivity)
    have hsH_sq : (sH / t_real) ^ 2 = (kExp : ℝ) * (((chiNum : ℝ) / 1000) ^ 2 / 2) := by
      dsimp only [sH, s]; rw [hchi_eq, div_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h4p : ((4 ^ (d.cShift + 1) : Nat) : ℝ) = ((2 ^ d.cShift : Nat) : ℝ) ^ 2 * 4 := by
        push_cast
        rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 d.cShift]
      rw [h4p] at hdiv_eq
      have hr2_R : (r2 : ℝ) = ((2 ^ d.cShift : Nat) : ℝ) ^ 2 * 2 * (kExp : ℝ) := by linarith only [hdiv_eq]
      rw [hr2_R]; field_simp [ht_pos.ne', h2c_pos.ne']
    have hsH_ge : t_real ≤ sH := by
      have hchi2 : (1 : ℝ) ≤ ((chiNum : ℝ) / 1000) ^ 2 / 2 := validChiNum_sq_ge_two hvalid le_rfl
      have hkR : (1 : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast hk_pos
      have h1 : (1 : ℝ) ≤ (sH / t_real) ^ 2 := by rw [hsH_sq]; nlinarith only [hchi2, hkR]
      have hsq : t_real ^ 2 ≤ sH ^ 2 := by rw [div_pow, le_div_iff₀ (pow_pos ht_pos 2)] at h1; linarith only [h1]
      exact le_of_sq_le_sq hsq (by dsimp only [sH]; positivity)
    have hrp := dualGaussianMassNonzero_rpow_le B_sup hdet ht_pos hsH_ge
    rw [hsH_sq] at hrp
    have hmono := Real.rpow_le_rpow (dualGaussianMassNonzero_nonneg B_sup t_real) hdual0
      (mul_nonneg (Nat.cast_nonneg kExp) (div_nonneg (sq_nonneg ((chiNum : ℝ) / 1000)) (by norm_num : (0 : ℝ) ≤ 2)))
    exact hrp.trans (hmono.trans (ehFor_powUp_sound he0 hvalid le_rfl hkLt))
  -- Helper B: `baseVal` bound on `dualGaussianMassNonzero B_sup (√rc2 * s0_real)`!
  have hbase_sound : ∀ (rc2 : Nat), 1 ≤ rc2 → 2 * rc2 < 4096 →
      dualGaussianMassNonzero B_sup (Real.sqrt (rc2 : ℝ) * s0_real) ≤
        (powUp (ehFor e0_e9 chiNum) (2 * rc2) : ℝ) / (FP_SCALE : ℝ) := fun rc2 hrc1 hrcLt => by
    have hsq : (Real.sqrt (rc2 : ℝ) * s0_real / t_real) ^ 2 = ((2 * rc2 : Nat) : ℝ) * (((chiNum : ℝ) / 1000) ^ 2 / 2) := by
      rw [hchi_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; push_cast
      field_simp [ht_pos.ne']
    have hge : t_real ≤ Real.sqrt (rc2 : ℝ) * s0_real := by
      have hchi2 : (1 : ℝ) ≤ ((chiNum : ℝ) / 1000) ^ 2 / 2 := validChiNum_sq_ge_two hvalid le_rfl
      have h2rc : (2 : ℝ) ≤ ((2 * rc2 : Nat) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * rc2 by omega)
      have h1 : (1 : ℝ) ≤ (Real.sqrt (rc2 : ℝ) * s0_real / t_real) ^ 2 := by rw [hsq]; nlinarith only [hchi2, h2rc]
      have hsq' : t_real ^ 2 ≤ (Real.sqrt (rc2 : ℝ) * s0_real) ^ 2 := by
        rw [div_pow, le_div_iff₀ (pow_pos ht_pos 2)] at h1; linarith only [h1]
      exact le_of_sq_le_sq hsq' (by positivity)
    have hrp := dualGaussianMassNonzero_rpow_le B_sup hdet ht_pos hge
    rw [hsq] at hrp
    exact hrp.trans ((Real.rpow_le_rpow (dualGaussianMassNonzero_nonneg B_sup t_real) hdual0 (by positivity)).trans
      (ehFor_powUp_sound he0 hvalid le_rfl hrcLt))
  -- Helper C: primary pair `(mSub, rp2) ∈ prim5List isHeavy` gives `dual + extra ≤ (baseVal + primEValNat) / FP_SCALE`!
  have hprim_direct : ∀ (rp2 : Nat), (mSub, rp2) ∈ prim5List isHeavy →
      dualGaussianMassNonzero B_sup (Real.sqrt ((rp2 / 4 ^ d.cShift : Nat) : ℝ) * s0_real) +
        cycleExtraDualMass B_sup M (m - d.loBits) (Real.sqrt ((rp2 / 4 ^ d.cShift : Nat) : ℝ) * s0_real) ≤
        ((powUp (ehFor e0_e9 chiNum) (2 * (rp2 / 4 ^ d.cShift)) +
          primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub rp2 : Nat) : ℝ) / (FP_SCALE : ℝ) := fun rp2 hmem => by
    have hv := List.all_eq_true.mp (prim5_desc_valid ⟨m - 40, by omega⟩ isHeavy) (mSub, rp2) hmem
    simp only [show 40 + (m - 40) = m by omega, decide_eq_true_eq] at hv
    have hrc_pos : 1 ≤ rp2 / 4 ^ d.cShift := by
      dsimp only [d]; rcases hv.2.2.2.2.2.2 with h1 | ⟨h2, _, _⟩ <;> omega
    have hrc_lt : 2 * (rp2 / 4 ^ d.cShift) < 4096 := by
      dsimp only [d]; rcases hv.2.2.2.2.2.2 with h1 | ⟨_, _, hlt⟩ <;> omega
    have hb := hbase_sound (rp2 / 4 ^ d.cShift) hrc_pos hrc_lt
    obtain ⟨h0, hlt, hex⟩ := hGA.2 (mSub, rp2) hmem
    have hM_eq : s12InvMod2Matrix hm40 hm65 h0 hlt = M := rfl
    dsimp only at hex
    rw [hM_eq, mul_assoc, ← hchi_eq] at hex
    push_cast; rw [add_div]; exact add_le_add hb hex
  have hC_match := towerDesc_matches_buildCLists ⟨m - 40, by omega⟩ isHeavy ⟨mSub - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show mSub - 1 + 1 = mSub by omega] at hC_match
  have hdiv_sqrt : ∀ (rp2 : Nat), 4 ^ d.cShift ≤ rp2 → rp2 % (4 ^ d.cShift) = 0 →
      Real.sqrt (rp2 : ℝ) * s0_real / ((2 ^ d.cShift : Nat) : ℝ) =
        Real.sqrt ((rp2 / 4 ^ d.cShift : Nat) : ℝ) * s0_real := fun rp2 hle hmod => by
    have hnat : rp2 = 4 ^ d.cShift * (rp2 / 4 ^ d.cShift) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
    have hR : (rp2 : ℝ) = ((2 ^ d.cShift : Nat) : ℝ) ^ 2 * ((rp2 / 4 ^ d.cShift : Nat) : ℝ) := by
      have h1 : (rp2 : ℝ) = ((4 ^ d.cShift : Nat) : ℝ) * ((rp2 / 4 ^ d.cShift : Nat) : ℝ) := by exact_mod_cast hnat
      rw [h1]; push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 d.cShift]
    rw [hR, Real.sqrt_mul (by positivity), Real.sqrt_sq h2c_pos.le]
    field_simp [h2c_pos.ne']
  have hmin_nat : ∀ (lhs : ℝ) (a b : Nat),
      lhs ≤ (a : ℝ) / (FP_SCALE : ℝ) → lhs ≤ (b : ℝ) / (FP_SCALE : ℝ) →
      lhs ≤ ((min a b : Nat) : ℝ) / (FP_SCALE : ℝ) := fun lhs a b ha hb => by
    rcases le_total a b with h | h
    · rw [Nat.min_eq_left h]; exact ha
    · rw [Nat.min_eq_right h]; exact hb
  -- Helper D: `√2`-step jump `(mSub, 2)` from primary `(mSub, 1)` (used for `(1, 2)` and `(2, 2)` in both Light & Heavy)!
  have hsqrt2_case : d.cShift = 0 → r2 = 2 → (mSub, 1) ∈ prim5List isHeavy →
      ∀ (ep : Nat),
        ep = min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub 1) →
        dualGaussianMassNonzero B_sup (s / ((2 ^ d.cShift : Nat) : ℝ)) +
          cycleExtraDualMass B_sup M (m - d.loBits) (s / ((2 ^ d.cShift : Nat) : ℝ)) ≤
          ((min (powUp (ehFor e0_e9 chiNum) 1) (if ep < FP_SCALE then powUp ep 2 else 10 ^ 18) : Nat) : ℝ) / (FP_SCALE : ℝ) := by
    intro hcs hr2_2 hmem1 ep hep_eq
    have hdet1 := hdetB_sound 1 (by rw [hcs, hr2_2]; decide) (by rw [hcs, hr2_2]; decide)
      (by rw [hcs, hr2_2]; decide) (by decide)
    split_ifs with hep_lt
    · apply hmin_nat _ _ _ hdet1
      have hep_le : ep ≤ powUp (ehFor e0_e9 chiNum) 2 + primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub 1 :=
        hep_eq ▸ Nat.min_le_right _ _
      have hep_eq' : ep = powUp (ehFor e0_e9 chiNum) 2 + primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub 1 := by
        have hlt18 : ep < 10 ^ 18 := lt_of_lt_of_le hep_lt (by unfold FP_SCALE; decide)
        rw [hep_eq] at hlt18 ⊢
        rcases le_total (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m isHeavy chiNum e0_e9 d2_e9 mSub 1) with hle | hle
        · rw [Nat.min_eq_left hle] at hlt18; exact absurd hlt18 (Nat.lt_irrefl _)
        · exact Nat.min_eq_right hle
      have hp1 := hprim_direct 1 hmem1
      simp only [hcs, pow_zero, Nat.div_one, Nat.mul_one, Nat.cast_one, Real.sqrt_one, one_mul] at hp1
      have hs_eq : s / ((2 ^ d.cShift : Nat) : ℝ) = Real.sqrt 2 * s0_real := by
        dsimp only [s]; rw [hcs, hr2_2]; simp only [pow_zero, Nat.cast_one, div_one, Nat.cast_ofNat]
      rw [hs_eq]
      have hsq := cycleSublattice_dual_sqrt2_le_sq B_sup hdet M (C := m - d.loBits) hs0_pos
      have hnn : 0 ≤ dualGaussianMassNonzero B_sup s0_real + cycleExtraDualMass B_sup M (m - d.loBits) s0_real :=
        add_nonneg (dualGaussianMassNonzero_nonneg _ _)
          (tsum_nonneg fun y => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      have hpow2 : (dualGaussianMassNonzero B_sup s0_real + cycleExtraDualMass B_sup M (m - d.loBits) s0_real) ^ 2 ≤
          ((ep : ℝ) / (FP_SCALE : ℝ)) ^ 2 := by
        rw [hep_eq']; exact pow_le_pow_left₀ hnn hp1 2
      exact hsq.trans (hpow2.trans (powUp_sound (by decide : 2 < 4096)))
    · have hpow_le_inf : powUp (ehFor e0_e9 chiNum) 1 ≤ 10 ^ 18 := by
        have h1 : ehFor e0_e9 chiNum ≤ FP_SCALE := by
          unfold ehFor
          split_ifs
          · rcases hvalid with rfl | rfl | rfl | rfl <;> (unfold e0HalfNat FP_SCALE; decide)
          · exact he0
        have h2 : powUp (ehFor e0_e9 chiNum) 1 = ehFor e0_e9 chiNum := by
          set x := ehFor e0_e9 chiNum
          rw [powUp, powUpAux]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true]
          rw [powUpAux]
          simp only [beq_self_eq_true, ↓reduceIte, mulUp, FP_SCALE]
          omega
        rw [h2]; exact h1.trans (by unfold FP_SCALE; decide)
      rw [Nat.min_eq_left hpow_le_inf]; exact hdet1
  -- Helper E: concrete `d.cShift` lookup for any `(isHeavy, mSub)`!
  have hshift_eq : d.cShift = d.cycIdx := hC_match.1
  have hC_eq : m - d.loBits = (CLists.getD d.cycIdx []).getD
      (mSub - (if d.cycIdx == 0 then 0 else if d.cycIdx == 1 then cycLens.getD 0 0 else cycLens.getD 0 0 + cycLens.getD 1 0) - 1) 0 :=
    hC_match.2.2
  -- Helper F: concrete `towerLevelDesc.cycIdx` for all Light (1..11) and Heavy (1..13) levels!
  have hcyc_lookup :
      (isHeavy = false → d.cycIdx = if mSub ≤ 5 then 0 else 1) ∧
      (isHeavy = true → d.cycIdx = if mSub ≤ 4 then 0 else if mSub ≤ 8 then 1 else 2) := by
    have hall : ∀ (kIdx : Fin 26) (ih : Bool) (lIdx : Fin (towerLevels ih)),
        let mm := 40 + kIdx.val
        let ms := lIdx.val + 1
        (towerLevelDesc mm ih ms).cycIdx =
          if ih then (if ms ≤ 4 then 0 else if ms ≤ 8 then 1 else 2)
          else (if ms ≤ 5 then 0 else 1) := by decide
    have h := hall ⟨m - 40, by omega⟩ isHeavy ⟨mSub - 1, by omega⟩
    simp only [show 40 + (m - 40) = m by omega, show mSub - 1 + 1 = mSub by omega] at h
    constructor <;> (intro hi; dsimp only [d]; rw [hi]; rw [hi] at h; simpa only [Bool.false_eq_true, ↓reduceIte] using h)
  -- Split into Light (`11` levels) vs Heavy (`13` levels), discharging every case cleanly!
  cases isHeavy
  · -- Light: `cycLens = [5, 6]`, `rRands = [4, 1]`, `primR2 = [(1, 1), (2, 1), (3, 2), (4, 4), (6, 16)]`
    obtain ⟨cl0, cl1, hCL⟩ := buildCLists_light_eq m
    change CLists = [cl0, cl1] at hCL
    change eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9 mSub r2 < 10 ^ 18 at hlt_inf
    rw [hCL] at hC_eq hlt_inf ⊢
    have hcyc : d.cycIdx = if mSub ≤ 5 then 0 else 1 := hcyc_lookup.1 rfl
    have hcs : d.cShift = if mSub ≤ 5 then 0 else 1 := hshift_eq.trans hcyc
    have hL11 : mSub ≤ 11 := by unfold towerLevels at hmSubL; exact hmSubL
    have hcases : (mSub = 1 ∧ r2 = 1) ∨ (mSub = 1 ∧ r2 = 2) ∨ (mSub = 2 ∧ r2 = 1) ∨ (mSub = 2 ∧ r2 = 2) ∨
        (mSub = 3 ∧ r2 = 2) ∨ (mSub = 4 ∧ r2 = 4) ∨ (mSub = 5 ∧ r2 = 8) ∨ (mSub = 6 ∧ r2 = 16) ∨
        (7 ≤ mSub ∧ mSub ≤ 11 ∧ r2 = 2 ^ (mSub - 2)) := by
      rcases hr2_query with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have hm : mSub = 2 ∨ mSub = 3 ∨ mSub = 4 ∨ mSub = 5 ∨ mSub = 6 ∨ (7 ≤ mSub ∧ mSub ≤ 11) := by omega
        rcases hm with rfl | rfl | rfl | rfl | rfl | h7
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7.1, h7.2, rfl⟩)))))))
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h7, h11, rfl⟩
    · -- (1, 1)
      have hcs0 : (towerLevelDesc m false 1).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 0 0 = m - (towerLevelDesc m false 1).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 1 1 =
          min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 1 1) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq] at hlt_inf ⊢
      rw [Nat.min_eq_right (le_of_lt (lt_of_lt_of_le (by
        rcases le_total (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 1 1) with hle | hle
        · rw [Nat.min_eq_left hle] at hlt_inf; exact absurd hlt_inf (Nat.lt_irrefl _)
        · rwa [Nat.min_eq_right hle] at hlt_inf) le_rfl))]
      have hp := hprim_direct 1 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.mul_one, Nat.cast_one, div_one, Real.sqrt_one, one_mul] using hp
    · -- (1, 2)
      have hcs0 : (towerLevelDesc m false 1).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 0 0 = m - (towerLevelDesc m false 1).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 1 2 =
          let ep := min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 1 1)
          min (powUp (ehFor e0_e9 chiNum) 1) (if ep < FP_SCALE then powUp ep 2 else 10 ^ 18) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq]; exact hsqrt2_case hcs0 rfl (by decide) _ rfl
    · -- (2, 1)
      have hcs0 : (towerLevelDesc m false 2).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 1 0 = m - (towerLevelDesc m false 2).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 2 1 =
          min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 2 1) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq] at hlt_inf ⊢
      rw [Nat.min_eq_right (le_of_lt (lt_of_lt_of_le (by
        rcases le_total (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 2 1) with hle | hle
        · rw [Nat.min_eq_left hle] at hlt_inf; exact absurd hlt_inf (Nat.lt_irrefl _)
        · rwa [Nat.min_eq_right hle] at hlt_inf) le_rfl))]
      have hp := hprim_direct 1 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.mul_one, Nat.cast_one, div_one, Real.sqrt_one, one_mul] using hp
    · -- (2, 2)
      have hcs0 : (towerLevelDesc m false 2).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 1 0 = m - (towerLevelDesc m false 2).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 2 2 =
          let ep := min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m false chiNum e0_e9 d2_e9 2 1)
          min (powUp (ehFor e0_e9 chiNum) 1) (if ep < FP_SCALE then powUp ep 2 else 10 ^ 18) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq]; exact hsqrt2_case hcs0 rfl (by decide) _ rfl
    · -- (3, 2)
      have hcs0 : (towerLevelDesc m false 3).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 2 0 = m - (towerLevelDesc m false 3).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 3 2 =
          min (powUp (ehFor e0_e9 chiNum) 1) (powUp (ehFor e0_e9 chiNum) 4 + primEValNat m false chiNum e0_e9 d2_e9 3 2) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs0]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 1 (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by decide)) ?_
      have hp := hprim_direct 2 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.cast_one, div_one] using hp
    · -- (4, 4)
      have hcs0 : (towerLevelDesc m false 4).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 3 0 = m - (towerLevelDesc m false 4).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 4 4 =
          min (powUp (ehFor e0_e9 chiNum) 2) (powUp (ehFor e0_e9 chiNum) 8 + primEValNat m false chiNum e0_e9 d2_e9 4 4) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs0]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 2 (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by decide)) ?_
      have hp := hprim_direct 4 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.cast_one, div_one] using hp
    · -- (5, 8)
      have hcs0 : (towerLevelDesc m false 5).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 5 8 = powUp (ehFor e0_e9 chiNum) 4 := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step
      rw [heps_eq]
      exact hdetB_sound 4 (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by decide)
    · -- (6, 16)
      have hcs1 : (towerLevelDesc m false 6).cShift = 1 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hcyc1 : (towerLevelDesc m false 6).cycIdx = 1 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcyc
      have hC0 : cl1.getD 0 0 = m - (towerLevelDesc m false 6).loBits := by rw [hC_eq, hcyc1]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 6 16 =
          min (powUp (ehFor e0_e9 chiNum) 2) (powUp (ehFor e0_e9 chiNum) 8 + primEValNat m false chiNum e0_e9 d2_e9 6 16) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs1]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 2 (by rw [hcs1]; decide) (by rw [hcs1]; decide) (by rw [hcs1]; decide) (by decide)) ?_
      have hp := hprim_direct 16 (by decide)
      rw [hdiv_sqrt 16 (by rw [hcs1]; decide) (by rw [hcs1]; decide)]
      simpa only [d, hcs1, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul] using hp
    · -- 7 ≤ mSub ≤ 11, r2 = 2^(mSub - 2)
      have hcs1 : d.cShift = 1 := by rw [hcs]; exact ite_eq_right (by omega)
      have hm_cases : mSub = 7 ∨ mSub = 8 ∨ mSub = 9 ∨ mSub = 10 ∨ mSub = 11 := by omega
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1] primR2 m chiNum e0_e9 d2_e9 mSub (2 ^ (mSub - 2)) =
          powUp (ehFor e0_e9 chiNum) ((2 * 2 ^ (mSub - 2)) / 16) := by
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step)
      rw [heps_eq]
      exact hdetB_sound ((2 * 2 ^ (mSub - 2)) / 16)
        (by rw [hcs1]; rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rw [hcs1]; rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rw [hcs1]; rfl)
        (by rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> decide)
  · -- Heavy: `cycLens = [4, 4, 5]`, `rRands = [3, 1, 1]`, `primR2 = [(1, 1), (2, 1), (3, 2), (5, 8), (9, 128)]`
    obtain ⟨cl0, cl1, cl2, hCL⟩ := buildCLists_heavy_eq m
    change CLists = [cl0, cl1, cl2] at hCL
    change eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9 mSub r2 < 10 ^ 18 at hlt_inf
    rw [hCL] at hC_eq hlt_inf ⊢
    have hcyc : d.cycIdx = if mSub ≤ 4 then 0 else if mSub ≤ 8 then 1 else 2 := hcyc_lookup.2 rfl
    have hcs : d.cShift = if mSub ≤ 4 then 0 else if mSub ≤ 8 then 1 else 2 := hshift_eq.trans hcyc
    have hL13 : mSub ≤ 13 := by unfold towerLevels at hmSubL; exact hmSubL
    have hcases : (mSub = 1 ∧ r2 = 1) ∨ (mSub = 1 ∧ r2 = 2) ∨ (mSub = 2 ∧ r2 = 1) ∨ (mSub = 2 ∧ r2 = 2) ∨
        (mSub = 3 ∧ r2 = 2) ∨ (mSub = 4 ∧ r2 = 4) ∨ (mSub = 5 ∧ r2 = 8) ∨
        (6 ≤ mSub ∧ mSub ≤ 8 ∧ r2 = 2 ^ (mSub - 2)) ∨ (mSub = 9 ∧ r2 = 128) ∨
        (10 ≤ mSub ∧ mSub ≤ 13 ∧ r2 = 2 ^ (mSub - 2)) := by
      rcases hr2_query with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have hm : mSub = 2 ∨ mSub = 3 ∨ mSub = 4 ∨ mSub = 5 ∨ (6 ≤ mSub ∧ mSub ≤ 8) ∨ mSub = 9 ∨ (10 ≤ mSub ∧ mSub ≤ 13) := by omega
        rcases hm with rfl | rfl | rfl | rfl | h6 | rfl | h10
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1, h6.2, rfl⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.1, h10.2, rfl⟩))))))))
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h6, h8, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h10, h13, rfl⟩
    · -- (1, 1)
      have hcs0 : (towerLevelDesc m true 1).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 0 0 = m - (towerLevelDesc m true 1).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 1 1 =
          min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 1 1) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq] at hlt_inf ⊢
      rw [Nat.min_eq_right (le_of_lt (lt_of_lt_of_le (by
        rcases le_total (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 1 1) with hle | hle
        · rw [Nat.min_eq_left hle] at hlt_inf; exact absurd hlt_inf (Nat.lt_irrefl _)
        · rwa [Nat.min_eq_right hle] at hlt_inf) le_rfl))]
      have hp := hprim_direct 1 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.mul_one, Nat.cast_one, div_one, Real.sqrt_one, one_mul] using hp
    · -- (1, 2)
      have hcs0 : (towerLevelDesc m true 1).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 0 0 = m - (towerLevelDesc m true 1).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 1 2 =
          let ep := min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 1 1)
          min (powUp (ehFor e0_e9 chiNum) 1) (if ep < FP_SCALE then powUp ep 2 else 10 ^ 18) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq]; exact hsqrt2_case hcs0 rfl (by decide) _ rfl
    · -- (2, 1)
      have hcs0 : (towerLevelDesc m true 2).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 1 0 = m - (towerLevelDesc m true 2).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 2 1 =
          min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 2 1) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq] at hlt_inf ⊢
      rw [Nat.min_eq_right (le_of_lt (lt_of_lt_of_le (by
        rcases le_total (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 2 1) with hle | hle
        · rw [Nat.min_eq_left hle] at hlt_inf; exact absurd hlt_inf (Nat.lt_irrefl _)
        · rwa [Nat.min_eq_right hle] at hlt_inf) le_rfl))]
      have hp := hprim_direct 1 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.mul_one, Nat.cast_one, div_one, Real.sqrt_one, one_mul] using hp
    · -- (2, 2)
      have hcs0 : (towerLevelDesc m true 2).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 1 0 = m - (towerLevelDesc m true 2).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 2 2 =
          let ep := min (10 ^ 18) (powUp (ehFor e0_e9 chiNum) 2 + primEValNat m true chiNum e0_e9 d2_e9 2 1)
          min (powUp (ehFor e0_e9 chiNum) 1) (if ep < FP_SCALE then powUp ep 2 else 10 ^ 18) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only
        simp only [hC0, hcs0, Nat.reducePow, Nat.reduceDiv, beq_self_eq_true, ↓reduceIte]
      rw [heps_eq]; exact hsqrt2_case hcs0 rfl (by decide) _ rfl
    · -- (3, 2)
      have hcs0 : (towerLevelDesc m true 3).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hC0 : cl0.getD 2 0 = m - (towerLevelDesc m true 3).loBits := by rw [hC_eq, hcyc]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 3 2 =
          min (powUp (ehFor e0_e9 chiNum) 1) (powUp (ehFor e0_e9 chiNum) 4 + primEValNat m true chiNum e0_e9 d2_e9 3 2) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs0]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 1 (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by decide)) ?_
      have hp := hprim_direct 2 (by decide)
      simpa only [s, d, hcs0, pow_zero, Nat.div_one, Nat.cast_one, div_one] using hp
    · -- (4, 4)
      have hcs0 : (towerLevelDesc m true 4).cShift = 0 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 4 4 = powUp (ehFor e0_e9 chiNum) 2 := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step
      rw [heps_eq]
      exact hdetB_sound 2 (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by rw [hcs0]; decide) (by decide)
    · -- (5, 8)
      have hcs1 : (towerLevelDesc m true 5).cShift = 1 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hcyc1 : (towerLevelDesc m true 5).cycIdx = 1 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcyc
      have hC0 : cl1.getD 0 0 = m - (towerLevelDesc m true 5).loBits := by rw [hC_eq, hcyc1]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 5 8 =
          min (powUp (ehFor e0_e9 chiNum) 1) (powUp (ehFor e0_e9 chiNum) 4 + primEValNat m true chiNum e0_e9 d2_e9 5 8) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs1]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 1 (by rw [hcs1]; decide) (by rw [hcs1]; decide) (by rw [hcs1]; decide) (by decide)) ?_
      have hp := hprim_direct 8 (by decide)
      rw [hdiv_sqrt 8 (by rw [hcs1]; decide) (by rw [hcs1]; decide)]
      simpa only [d, hcs1, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul] using hp
    · -- 6 ≤ mSub ≤ 8, r2 = 2^(mSub - 2)
      have hcs1 : d.cShift = 1 := by rw [hcs]; simp only [show ¬(mSub ≤ 4) by omega, show mSub ≤ 8 by omega, ↓reduceIte]
      have hm_cases : mSub = 6 ∨ mSub = 7 ∨ mSub = 8 := by omega
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 mSub (2 ^ (mSub - 2)) =
          powUp (ehFor e0_e9 chiNum) ((2 * 2 ^ (mSub - 2)) / 16) := by
        rcases hm_cases with rfl | rfl | rfl <;>
          (dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step)
      rw [heps_eq]
      exact hdetB_sound ((2 * 2 ^ (mSub - 2)) / 16)
        (by rw [hcs1]; rcases hm_cases with rfl | rfl | rfl <;> decide)
        (by rw [hcs1]; rcases hm_cases with rfl | rfl | rfl <;> decide)
        (by rw [hcs1]; rfl)
        (by rcases hm_cases with rfl | rfl | rfl <;> decide)
    · -- (9, 128)
      have hcs2 : (towerLevelDesc m true 9).cShift = 2 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcs
      have hcyc2 : (towerLevelDesc m true 9).cycIdx = 2 := by simpa only [d, Nat.reduceLeDiff, ↓reduceIte] using hcyc
      have hC0 : cl2.getD 0 0 = m - (towerLevelDesc m true 9).loBits := by rw [hC_eq, hcyc2]; rfl
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 9 128 =
          min (powUp (ehFor e0_e9 chiNum) 4) (powUp (ehFor e0_e9 chiNum) 16 + primEValNat m true chiNum e0_e9 d2_e9 9 128) := by
        dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step; unfold primEValNat; dsimp only; rw [hC0, hcs2]
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [heps_eq]
      refine hmin_nat _ _ _ (hdetB_sound 4 (by rw [hcs2]; decide) (by rw [hcs2]; decide) (by rw [hcs2]; decide) (by decide)) ?_
      have hp := hprim_direct 128 (by decide)
      rw [hdiv_sqrt 128 (by rw [hcs2]; decide) (by rw [hcs2]; decide)]
      simpa only [d, hcs2, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul] using hp
    · -- 10 ≤ mSub ≤ 13, r2 = 2^(mSub - 2)
      have hcs2 : d.cShift = 2 := by rw [hcs]; simp only [show ¬(mSub ≤ 4) by omega, show ¬(mSub ≤ 8) by omega, ↓reduceIte]
      have hm_cases : mSub = 10 ∨ mSub = 11 ∨ mSub = 12 ∨ mSub = 13 := by omega
      have heps_eq : eps1FifoParam cycLens rRands [cl0, cl1, cl2] primR2 m chiNum e0_e9 d2_e9 mSub (2 ^ (mSub - 2)) =
          powUp (ehFor e0_e9 chiNum) ((2 * 2 ^ (mSub - 2)) / 64) := by
        rcases hm_cases with rfl | rfl | rfl | rfl <;>
          (dsimp only [cycLens, rRands, primR2, c1, c2]; eval_eps_step)
      rw [heps_eq]
      exact hdetB_sound ((2 * 2 ^ (mSub - 2)) / 64)
        (by rw [hcs2]; rcases hm_cases with rfl | rfl | rfl | rfl <;> decide)
        (by rw [hcs2]; rcases hm_cases with rfl | rfl | rfl | rfl <;> decide)
        (by rw [hcs2]; rfl)
        (by rcases hm_cases with rfl | rfl | rfl | rfl <;> decide)

end Submission.Tower
