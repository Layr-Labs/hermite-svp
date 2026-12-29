import Submission.Math.GaussianPoisson
import Submission.Math.FlagHom
import Submission.Math.SuperlatticeStep1
import Submission.Math.TowerDistortion

/-!
# Flag-Sublattice Poisson Summation, Smoothing & Level-1 `S_ideal` Bridge (`FullProgramProbLattice`)

Pure-math bridge (zero dependency on `Layout`/`RodataTables`/`TrialLoopModel`) connecting
`Submission.Math.GaussianPoisson` and `Submission.Math.FlagHom` directly to `GoodTowerData`:
1. **`cycleSublattice_shifted_poisson`**: Exact shifted Poisson summation formula for ANY
   `cycleSublattice M C` (`2 ℤ^m ⊆ L ⊆ ℤ^m` of index `2^C`) via finite `F_2`-character
   orthogonality over the `2^{m - C}` cosets of `2 ℤ^m` — zero Smith Normal Form required!
2. **`cycleSublattice_smoothing_bounds` & `cycleSublattice_unshifted_bounds`**: Immediate
   `V * (1 ± ε)` bounds splitting `ε = ε_det(M_0^*) + ε_extra(S12)` into the exact two terms
   bounded by `FlagHom.rho_dual_mono_rpow` and `FlagHom.s12_expected_extra_dual_mass`!
3. **`cycleSublattice_dual_sqrt2_le_sq`**: Exact `B7` (`s ↦ √2 s`) deterministic squaring on
   `cycleSublattice M C` dual mass (zero extra Markov budget!).
4. **`scaled_cycleSublattice_smoothing_bounds`**: Generalization to `2^cShift • cycleSublattice M C`
   (covering every tower level `1 ≤ l ≤ L_f` uniformly).
5. **`lvl1_S_ideal_lower_bound`**: Exact parallelogram-identity lower bound on Level-1 ideal
   short-hit probability `S_ideal`, matching `FullProgramProbDist.evalTower1FifoNat` verbatim!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators
open Matrix Real
open Submission.Math.GaussianPoisson Submission.Math.FlagHom Submission.Math.SuperlatticeStep1 Submission.Math.TowerDistortion

-- =====================================================================
-- Section 1: `F_2` Character Orthogonality on `cycleSublattice M C / 2 ℤ^m`
-- =====================================================================

/-- Canonical `{0, 1}` coset representatives of `cycleSublattice M C / 2 ℤ^m` inside `Fin m → ZMod 2`. -/
def cycleCosetF2 {m : Nat} (M : InvMod2Matrix m) (C : Nat) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun r => ∀ i : Fin m, m - C ≤ i.val → (M.P.map Int.cast *ᵥ r) i = 0

/-- Lift `r : Fin m → ZMod 2` to `{0, 1}^m ⊆ ℤ^m`. -/
def liftF2ToZ {m : Nat} (r : Fin m → ZMod 2) : Fin m → ℤ :=
  fun i => (ZMod.val (r i) : ℤ)

private theorem liftF2ToZ_cast {m : Nat} (r : Fin m → ZMod 2) (i : Fin m) :
    ((liftF2ToZ r i : ℤ) : ZMod 2) = r i := by
  unfold liftF2ToZ; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem mem_cycleSublattice_iff_mod2 {m : Nat} (M : InvMod2Matrix m) (C : Nat)
    (w : Fin m → ℤ) :
    w ∈ cycleSublattice M C ↔ (fun i => (w i : ZMod 2)) ∈ cycleCosetF2 M C := by
  simp only [cycleSublattice, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, cycleCosetF2, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have hcast : (((M.P *ᵥ w) i : ℤ) : ZMod 2) = (M.P.map Int.cast *ᵥ fun j => (w j : ZMod 2)) i := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply]
  rw [← hcast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((M.P *ᵥ w) i) 2).symm

private theorem liftF2ToZ_mem_cycleSublattice {m : Nat} (M : InvMod2Matrix m) (C : Nat)
    {r : Fin m → ZMod 2} (hr : r ∈ cycleCosetF2 M C) :
    liftF2ToZ r ∈ cycleSublattice M C := by
  rw [mem_cycleSublattice_iff_mod2]
  have heq : (fun i => ((liftF2ToZ r i : ℤ) : ZMod 2)) = r := funext (liftF2ToZ_cast r)
  rwa [heq]

/-- Cardinality `|cycleCosetF2 M C| = 2^{m - C}` for `C ≤ m`. -/
theorem card_cycleCosetF2 {m C : Nat} (M : InvMod2Matrix m) (hC : C ≤ m) :
    (cycleCosetF2 M C).card = 2 ^ (m - C) := by
  let S : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => ∀ i : Fin m, m - C ≤ i.val → v i = 0
  have hbij : (cycleCosetF2 M C).card = S.card := by
    refine Finset.card_bij (fun r _ => M.P.map Int.cast *ᵥ r)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
      (fun r1 _ r2 _ hEq => ?_)
      (fun v hv => ⟨M.Q *ᵥ v, ?_, ?_⟩)
    · have h1 := congrArg (M.Q *ᵥ ·) hEq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, M.hQP, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      rw [Matrix.mulVec_mulVec, M.hPQ, Matrix.one_mulVec]
      exact (Finset.mem_filter.mp hv).2 i hi
    · rw [Matrix.mulVec_mulVec, M.hPQ, Matrix.one_mulVec]
  rw [hbij]
  let φ : (Fin (m - C) → ZMod 2) → (Fin m → ZMod 2) :=
    fun f i => if h : i.val < m - C then f ⟨i.val, h⟩ else 0
  have hS_card : S.card = Fintype.card (Fin (m - C) → ZMod 2) := by
    symm; rw [← Finset.card_univ]
    refine Finset.card_bij (fun f _ => φ f)
      (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
        dsimp only [φ]; exact dif_neg (by omega)⟩)
      (fun f1 _ f2 _ hEq => funext fun j => by
        have h := congrFun hEq ⟨j.val, by omega⟩
        dsimp only [φ] at h
        rwa [dif_pos j.isLt, dif_pos j.isLt] at h)
      (fun v hv => ⟨fun j => v ⟨j.val, by omega⟩, Finset.mem_univ _, funext fun i => by
        dsimp only [φ]
        by_cases hi : i.val < m - C
        · rw [dif_pos hi]
        · rw [dif_neg hi]; exact ((Finset.mem_filter.mp hv).2 i (by omega)).symm⟩)
  rw [hS_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]

/-- Sign character `(-1)^{⟨r, y⟩}` on `r : Fin m → ZMod 2` and `y : Fin m → ℤ`. -/
private def f2Char {m : Nat} (y : Fin m → ℤ) (r : Fin m → ZMod 2) : ℝ :=
  if (∑ i : Fin m, (y i : ZMod 2) * r i) = 0 then 1 else -1

private theorem cos_pi_dot_eq_f2Char {m : Nat} (y : Fin m → ℤ) (r : Fin m → ZMod 2) (θ : ℝ) :
    Real.cos (Real.pi * (liftZ (liftF2ToZ r) ⬝ᵥ liftZ y) + θ) = f2Char y r * Real.cos θ := by
  let k : ℤ := ∑ i : Fin m, liftF2ToZ r i * y i
  have hdot : liftZ (liftF2ToZ r) ⬝ᵥ liftZ y = (k : ℝ) := by
    simp only [dotProduct, liftZ, k, Int.cast_sum, Int.cast_mul]
  rw [hdot, Real.cos_add]
  have hsin : Real.sin (Real.pi * (k : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_int_mul_pi k
  have hcos : Real.cos (Real.pi * (k : ℝ)) = f2Char y r := by
    rw [mul_comm, Real.cos_int_mul_pi]
    have hmod : (k : ZMod 2) = ∑ i : Fin m, (y i : ZMod 2) * r i := by
      simp only [k, Int.cast_sum, Int.cast_mul, liftF2ToZ_cast, mul_comm]
    unfold f2Char
    by_cases heven : Even k
    · have hk0 : (k : ZMod 2) = 0 := by
        rcases heven with ⟨t, ht⟩; rw [ht]; push_cast
        have : (t : ZMod 2) + (t : ZMod 2) = 2 * (t : ZMod 2) := by ring
        rw [this, show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [← hmod, ite_eq_left hk0, heven.neg_one_zpow]
    · have hodd : Odd k := Int.not_even_iff_odd.mp heven
      have hk1 : (k : ZMod 2) ≠ 0 := by
        rcases hodd with ⟨t, ht⟩; rw [ht]; push_cast
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]; decide
      rw [← hmod, ite_eq_right hk1, hodd.neg_one_zpow]
  rw [hsin, zero_mul, sub_zero, hcos]

/-- Exact `F_2` character orthogonality on `cycleCosetF2 M C` (`C ≤ m`):
`∑_{r ∈ R} f2Char y r = 2^{m - C}` if `y mod 2 ∈ Pᵀ(S_C)` else `0`! -/
theorem sum_f2Char_cycleCosetF2 {m C : Nat} (M : InvMod2Matrix m) (hC : C ≤ m) (y : Fin m → ℤ) :
    (∑ r ∈ cycleCosetF2 M C, f2Char y r) =
      if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
        ((2 : ℝ) ^ (m - C))
      else 0 := by
  by_cases hdual : ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2)
  · rw [ite_eq_left hdual]
    have hall1 : ∀ r ∈ cycleCosetF2 M C, f2Char y r = 1 := fun r hr => by
      have hdvd : (2 : ℤ) ∣ dotProduct y (liftF2ToZ r) :=
        (half_int_mem_dual_iff M C y).mpr hdual (liftF2ToZ r) (liftF2ToZ_mem_cycleSublattice M C hr)
      have hz0 : (∑ i : Fin m, (y i : ZMod 2) * r i) = 0 := by
        have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (dotProduct y (liftF2ToZ r)) 2).mpr hdvd
        simpa only [dotProduct, Int.cast_sum, Int.cast_mul, liftF2ToZ_cast] using hc
      unfold f2Char; rw [ite_eq_left hz0]
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, card_cycleCosetF2 M hC, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hdual]
    have hex_w : ∃ w ∈ cycleSublattice M C, ¬((2 : ℤ) ∣ dotProduct y w) := by
      by_contra hall; push Not at hall
      exact hdual ((half_int_mem_dual_iff M C y).mp hall)
    obtain ⟨w0, hw0_mem, hw0_ndvd⟩ := hex_w
    let r0 : Fin m → ZMod 2 := fun i => (w0 i : ZMod 2)
    have hr0_mem : r0 ∈ cycleCosetF2 M C := (mem_cycleSublattice_iff_mod2 M C w0).mp hw0_mem
    have hr0_dot : (∑ i : Fin m, (y i : ZMod 2) * r0 i) ≠ 0 := by
      intro h0; apply hw0_ndvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (dotProduct y w0) 2).mp
      simpa only [dotProduct, Int.cast_sum, Int.cast_mul, r0] using h0
    have hr0_dot1 : (∑ i : Fin m, (y i : ZMod 2) * r0 i) = 1 := by
      generalize hv : (∑ i : Fin m, (y i : ZMod 2) * r0 i) = v
      rw [hv] at hr0_dot
      fin_cases v
      · exact absurd rfl hr0_dot
      · rfl
    have hneg : ∀ r : Fin m → ZMod 2, f2Char y (r + r0) = -f2Char y r := fun r => by
      have hadd : (∑ i : Fin m, (y i : ZMod 2) * (r + r0) i) =
          (∑ i : Fin m, (y i : ZMod 2) * r i) + 1 := by
        rw [← hr0_dot1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [Pi.add_apply]; ring
      unfold f2Char; rw [hadd]
      have hv01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := fun v => by fin_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hv01 (∑ i : Fin m, (y i : ZMod 2) * r i) with hv | hv <;> rw [hv]
      · simp only [zero_add, one_ne_zero, ↓reduceIte]
      · simp only [show (1 : ZMod 2) + 1 = 0 by decide, one_ne_zero, ↓reduceIte, neg_neg]
    have hshift : (∑ r ∈ cycleCosetF2 M C, f2Char y r) =
        ∑ r ∈ cycleCosetF2 M C, f2Char y (r + r0) := by
      refine Finset.sum_bij (fun r _ => r + r0) (fun r hr => ?_)
        (fun r1 _ r2 _ hEq => add_right_cancel hEq)
        (fun r hr => ⟨r + r0, ?_, by
          ext i; simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩)
        (fun r _ => (congrArg (f2Char y) (show r + r0 + r0 = r by
          ext i; simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])).symm)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [Matrix.mulVec_add, Pi.add_apply, (Finset.mem_filter.mp hr).2 i hi,
            (Finset.mem_filter.mp hr0_mem).2 i hi, add_zero]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [Matrix.mulVec_add, Pi.add_apply, (Finset.mem_filter.mp hr).2 i hi,
            (Finset.mem_filter.mp hr0_mem).2 i hi, add_zero]
    have hsum_neg : (∑ r ∈ cycleCosetF2 M C, f2Char y (r + r0)) =
        -(∑ r ∈ cycleCosetF2 M C, f2Char y r) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => hneg r
    linarith only [hshift, hsum_neg]

-- =====================================================================
-- Section 2: Shifted Poisson Summation & Smoothing for `cycleSublattice M C`
-- =====================================================================

/-- Exact shifted Poisson summation for `cycleSublattice M C` (`C ≤ m`), splitting into
`2^{m - C}` cosets of `2 ℤ^m` and summing characters via `sum_f2Char_cycleCosetF2`! -/
theorem cycleSublattice_shifted_poisson {m C : Nat} (hC : C ≤ m)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) {s : ℝ} (hs : 0 < s) (shift : Fin m → ℝ) :
    (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) =
    (s ^ m / ((2 : ℝ) ^ C * |B.det|)) *
      ∑' y : Fin m → ℤ,
        if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
            Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))))
        else 0 := by
  let B2 : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • B
  have hB2_det : B2.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hB2_abs : |B2.det| = (2 : ℝ) ^ m * |B.det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (by positivity)]
  have hB2_invT : (B2⁻¹)ᵀ = ((1 / 2 : ℝ)) • (B⁻¹)ᵀ := by
    have hinv : B2⁻¹ = ((1 / 2 : ℝ)) • B⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    rw [hinv, Matrix.transpose_smul]
  have hsum_all : Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) :=
    (summable_latticeGaussian B hdet hs shift).subtype _
  have hsplit : (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
        gaussianRho s (B.mulVec (liftZ w.val) + shift)) =
      ∑ r ∈ cycleCosetF2 M C, latticeGaussianMass B2 s (B.mulVec (liftZ (liftF2ToZ r)) + shift) := by
    let gr : (Fin m → ZMod 2) → {w : Fin m → ℤ // w ∈ cycleSublattice M C} → ℝ := fun r w =>
      if (fun i => (w.val i : ZMod 2)) = r then gaussianRho s (B.mulVec (liftZ w.val) + shift) else 0
    have hgr_sum : ∀ r ∈ cycleCosetF2 M C, Summable (gr r) := fun r _ =>
      Summable.of_nonneg_of_le (fun w => by dsimp only [gr]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
        (fun w => by dsimp only [gr]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_all
    have hpt_sum : ∀ w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
        gaussianRho s (B.mulVec (liftZ w.val) + shift) = ∑ r ∈ cycleCosetF2 M C, gr r w := fun w => by
      have hw_mem : (fun i => (w.val i : ZMod 2)) ∈ cycleCosetF2 M C :=
        (mem_cycleSublattice_iff_mod2 M C w.val).mp w.property
      rw [Finset.sum_eq_single (fun i => (w.val i : ZMod 2))
        (fun r _ hne => by dsimp only [gr]; rw [ite_eq_right (Ne.symm hne)])
        (fun h => absurd hw_mem h)]
      dsimp only [gr]; rw [ite_eq_left rfl]
    rw [tsum_congr hpt_sum, Summable.tsum_finsetSum hgr_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    let φ : (Fin m → ℤ) → {w : Fin m → ℤ // w ∈ cycleSublattice M C} := fun u =>
      ⟨fun i => liftF2ToZ r i + 2 * u i, by
        rw [mem_cycleSublattice_iff_mod2]
        have hmod : (fun i => ((liftF2ToZ r i + 2 * u i : ℤ) : ZMod 2)) = r := funext fun i => by
          rw [Int.cast_add, Int.cast_mul, liftF2ToZ_cast, show ((2 : ℤ) : ZMod 2) = 0 by decide,
              zero_mul, add_zero]
        rwa [hmod]⟩
    have hφ_inj : Function.Injective φ := fun u1 u2 hEq => funext fun i => by
      have := congrFun (congrArg Subtype.val hEq) i; dsimp only [φ] at this; omega
    unfold latticeGaussianMass
    refine tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun u : Fin m → ℤ =>
        gaussianRho s (B2.mulVec (liftZ u) + (B.mulVec (liftZ (liftF2ToZ r)) + shift))) => φ x.val)
      (fun _ _ h => Subtype.ext (hφ_inj h)) (fun w hw => ?_) (fun x => ?_)
    · have hmod : (fun i => (w.val i : ZMod 2)) = r := by
        by_contra hne; apply hw; dsimp only [gr]; rw [ite_eq_right hne]
      let u : Fin m → ℤ := fun i => (w.val i - liftF2ToZ r i) / 2
      have hφu : φ u = w := Subtype.ext (funext fun i => by
        dsimp only [φ, u]
        have heven : (2 : ℤ) ∣ (w.val i - liftF2ToZ r i) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by rw [Int.cast_sub, liftF2ToZ_cast, congrFun hmod i]; exact sub_self _)
        rcases heven with ⟨q, hq⟩
        rw [hq, Int.mul_ediv_cancel_left _ (by decide)]; linarith only [hq])
      exact ⟨⟨u, (gaussianRho_pos _ _).ne'⟩, hφu⟩
    · have hmod : (fun i => ((φ x.val).val i : ZMod 2)) = r := funext fun i => by
        dsimp only [φ]; rw [Int.cast_add, Int.cast_mul, liftF2ToZ_cast,
          show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, add_zero]
      dsimp only [gr]; rw [ite_eq_left hmod]
      congr 1; ext i
      simp only [φ, B2, liftZ, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have h1 : ∑ j, B i j * (liftF2ToZ r j + 2 * x.val j : ℝ) =
          ∑ j, (2 * B i j * x.val j + B i j * liftF2ToZ r j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_add_distrib]; ring
  rw [hsplit]
  -- Apply `theta_shifted_lattice` to each coset `r`
  have hcos_eq : ∀ r : Fin m → ZMod 2,
      latticeGaussianMass B2 s (B.mulVec (liftZ (liftF2ToZ r)) + shift) =
      (s ^ m / ((2 : ℝ) ^ m * |B.det|)) *
        ∑' y : Fin m → ℤ,
          f2Char y r * (gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
            Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))))) := fun r => by
    rw [theta_shifted_lattice B2 hB2_det hs _, hB2_abs]
    congr 1; refine tsum_congr fun y => ?_
    have hrho : gaussianRho (1 / s) ((B2⁻¹)ᵀ.mulVec (liftZ y)) =
        gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) := by
      rw [hB2_invT, Matrix.smul_mulVec]
      unfold gaussianRho; rw [vecSqNorm_smul]; congr 1
      field_simp [hs.ne']
    have hdot : 2 * Real.pi * ((B.mulVec (liftZ (liftF2ToZ r)) + shift) ⬝ᵥ ((B2⁻¹)ᵀ.mulVec (liftZ y))) =
        Real.pi * (liftZ (liftF2ToZ r) ⬝ᵥ liftZ y) + Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))) := by
      rw [hB2_invT, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_dotProduct]
      have hBr : B.mulVec (liftZ (liftF2ToZ r)) ⬝ᵥ (B⁻¹)ᵀ.mulVec (liftZ y) = liftZ (liftF2ToZ r) ⬝ᵥ liftZ y := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      rw [hBr]; ring
    rw [hrho, hdot, cos_pi_dot_eq_f2Char]; ring
  have hsum_term : ∀ r : Fin m → ZMod 2,
      Summable fun y : Fin m → ℤ =>
        f2Char y r * (gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
          Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))))) := fun r => by
    have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hdet
    have hbase := summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num : (0 : ℝ) < 2) hs) 0
    refine Summable.of_norm_bounded (g := fun y => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)))
      (by simpa only [add_zero] using hbase) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hch : |f2Char y r| = 1 := by unfold f2Char; split_ifs <;> norm_num
    have hrho_nn : 0 ≤ gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) := (gaussianRho_pos _ _).le
    rw [hch, one_mul, abs_of_nonneg hrho_nn]
    exact mul_le_of_le_one_right hrho_nn (Real.abs_cos_le_one _)
  rw [Finset.sum_congr rfl fun r _ => hcos_eq r, ← Finset.mul_sum,
      ← Summable.tsum_finsetSum (fun r _ => hsum_term r)]
  have hfactor : ∀ y : Fin m → ℤ,
      (∑ r ∈ cycleCosetF2 M C, f2Char y r * (gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
        Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y)))))) =
      ((2 : ℝ) ^ (m - C)) *
        (if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
            Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))))
        else 0) := fun y => by
    rw [← Finset.sum_mul, sum_f2Char_cycleCosetF2 M hC y]
    split_ifs <;> ring
  rw [tsum_congr hfactor, tsum_mul_left, ← mul_assoc]
  congr 1
  have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ C * (2 : ℝ) ^ (m - C) := by
    rw [← pow_add, Nat.add_sub_of_le hC]
  rw [h2m]
  have h2pos : (2 : ℝ) ^ (m - C) ≠ 0 := by positivity
  have h2Cpos : (2 : ℝ) ^ C ≠ 0 := by positivity
  have hBpos : |B.det| ≠ 0 := abs_ne_zero.mpr hdet
  field_simp [h2pos, h2Cpos, hBpos]

/-- Extra dual mass of `cycleSublattice M C` on `ℤ^m \ 2ℤ^m`, matching `FlagHom.s12_expected_extra_dual_mass`
verbatim! -/
noncomputable def cycleExtraDualMass {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ)
    (M : InvMod2Matrix m) (C : Nat) (s : ℝ) : ℝ :=
  ∑' y : Fin m → ℤ,
    if (fun i => (y i : ZMod 2)) ≠ 0 ∧
       (∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
    then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0

theorem cycleExtraDualMass_nonneg {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ)
    (M : InvMod2Matrix m) (C : Nat) (s : ℝ) :
    0 ≤ cycleExtraDualMass B M C s :=
  tsum_nonneg fun y => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]

/-- **Shifted Smoothing Bounds for `cycleSublattice M C`:**
`V * (1 - ε) ≤ ∑_{w ∈ cycleSublattice M C} ρ_s(B w + shift) ≤ V * (1 + ε)`
where `V = s^m / (2^C |det B|)` and `ε = dualGaussianMassNonzero B s + cycleExtraDualMass B M C s`! -/
theorem cycleSublattice_smoothing_bounds {m C : Nat} (hC : C ≤ m)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) {s : ℝ} (hs : 0 < s) (shift : Fin m → ℝ) :
    let V := s ^ m / ((2 : ℝ) ^ C * |B.det|)
    let ε := dualGaussianMassNonzero B s + cycleExtraDualMass B M C s
    Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) ∧
    V * (1 - ε) ≤ (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) ∧
    (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) ≤ V * (1 + ε) := by
  intro V ε
  have hsum_w : Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      gaussianRho s (B.mulVec (liftZ w.val) + shift)) :=
    (summable_latticeGaussian B hdet hs shift).subtype _
  refine ⟨hsum_w, ?_⟩
  rw [cycleSublattice_shifted_poisson hC B hdet M hs shift]
  have hV_pos : 0 < V := by
    dsimp only [V]; exact div_pos (pow_pos hs m) (mul_pos (by positivity) (abs_pos.mpr hdet))
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have hsum_2s : Summable (fun y : Fin m → ℤ => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num : (0 : ℝ) < 2) hs) 0
  let P : (Fin m → ℤ) → Prop := fun y =>
    ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2)
  let f : (Fin m → ℤ) → ℝ := fun y =>
    if P y then
      gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) *
        Real.cos (Real.pi * (shift ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ y))))
    else 0
  let g : (Fin m → ℤ) → ℝ := fun y =>
    if y ≠ 0 ∧ P y then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded hsum_2s fun y => ?_
    dsimp only [f]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianRho_pos _ _).le]
      exact mul_le_of_le_one_right (gaussianRho_pos _ _).le (Real.abs_cos_le_one _)
    · rw [norm_zero]; exact (gaussianRho_pos _ _).le
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun y => by dsimp only [g]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun y => by dsimp only [g]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
  have hP0 : P 0 := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, by
    rw [Matrix.mulVec_zero]; ext i; simp only [Pi.zero_apply, Int.cast_zero]⟩
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [ite_eq_left hP0]
    have hl0 : liftZ (0 : Fin m → ℤ) = 0 := funext fun _ => by simp only [liftZ, Pi.zero_apply, Int.cast_zero]
    rw [hl0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.cos_zero, mul_one, gaussianRho_zero]
  have hf_split : (∑' y, f y) = 1 + ∑' y, if y = 0 then (0 : ℝ) else f y := by
    rw [← hf0, ← hf_sum.tsum_eq_add_tsum_ite 0]
  have hbound : |∑' y, if y = 0 then (0 : ℝ) else f y| ≤ ∑' y, g y := by
    have hsum_nz : Summable (fun y => if y = 0 then (0 : ℝ) else f y) := by
      refine Summable.of_norm_bounded hg_sum fun y => ?_
      by_cases hy : y = 0
      · rw [ite_eq_left hy, norm_zero]; dsimp only [g]; rw [ite_eq_right (fun h => h.1 hy)]
      · rw [ite_eq_right hy]; dsimp only [f, g]
        by_cases hPy : P y
        · rw [ite_eq_left hPy, ite_eq_left ⟨hy, hPy⟩, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussianRho_pos _ _).le]
          exact mul_le_of_le_one_right (gaussianRho_pos _ _).le (Real.abs_cos_le_one _)
        · rw [ite_eq_right hPy, ite_eq_right (fun h => hPy h.2), norm_zero]
    calc |∑' y, if y = 0 then (0 : ℝ) else f y|
        = ‖∑' y, if y = 0 then (0 : ℝ) else f y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' y, ‖if y = 0 then (0 : ℝ) else f y‖ := norm_tsum_le_tsum_norm hsum_nz.norm
      _ ≤ ∑' y, g y := by
          refine hsum_nz.norm.tsum_le_tsum (fun y => ?_) hg_sum
          by_cases hy : y = 0
          · rw [ite_eq_left hy, norm_zero]; dsimp only [g]; rw [ite_eq_right (fun h => h.1 hy)]
          · rw [ite_eq_right hy]; dsimp only [f, g]
            by_cases hPy : P y
            · rw [ite_eq_left hPy, ite_eq_left ⟨hy, hPy⟩, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (gaussianRho_pos _ _).le]
              exact mul_le_of_le_one_right (gaussianRho_pos _ _).le (Real.abs_cos_le_one _)
            · rw [ite_eq_right hPy, ite_eq_right (fun h => hPy h.2), norm_zero]
  -- Split `g = g_even + g_odd`, where `∑' g_even = dualGaussianMassNonzero B s` and `∑' g_odd = cycleExtraDualMass B M C s`!
  have hg_eq_eps : (∑' y, g y) = ε := by
    let gEven : (Fin m → ℤ) → ℝ := fun y =>
      if y ≠ 0 ∧ (fun i => (y i : ZMod 2)) = 0 then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
    let gOdd : (Fin m → ℤ) → ℝ := fun y =>
      if (fun i => (y i : ZMod 2)) ≠ 0 ∧ P y then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
    have hEven_sum : Summable gEven :=
      Summable.of_nonneg_of_le (fun y => by dsimp only [gEven]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
        (fun y => by dsimp only [gEven]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
    have hOdd_sum : Summable gOdd :=
      Summable.of_nonneg_of_le (fun y => by dsimp only [gOdd]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
        (fun y => by dsimp only [gOdd]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
    have hg_pt : ∀ y, g y = gEven y + gOdd y := fun y => by
      dsimp only [g, gEven, gOdd]
      by_cases hmod : (fun i => (y i : ZMod 2)) = 0
      · have hPy : P y := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, by
          rw [Matrix.mulVec_zero, hmod]⟩
        by_cases hy0 : y = 0
        · rw [ite_eq_right (fun h => h.1 hy0), ite_eq_right (fun h => h.1 hy0),
              ite_eq_right (fun h => h.1 hmod), add_zero]
        · rw [ite_eq_left ⟨hy0, hPy⟩, ite_eq_left ⟨hy0, hmod⟩,
              ite_eq_right (fun h => h.1 hmod), add_zero]
      · have hy0 : y ≠ 0 := fun h0 => hmod (by subst h0; funext _; simp only [Pi.zero_apply, Int.cast_zero])
        simp only [hy0, ne_eq, not_false_eq_true, true_and, hmod, and_false, ↓reduceIte, zero_add]
    have hEven_eq : (∑' y, gEven y) = dualGaussianMassNonzero B s := by
      let φ : (Fin m → ℤ) → (Fin m → ℤ) := fun u i => 2 * u i
      have hφ_inj : Function.Injective φ := fun u1 u2 hEq => funext fun i => by
        have := congrFun hEq i; dsimp only [φ] at this; omega
      have hsupp : ∀ y, y ∉ Set.range φ → gEven y = 0 := fun y hy => by
        dsimp only [gEven]; rw [ite_eq_right]; rintro ⟨_, hmod⟩; apply hy
        have hdvd : ∀ i, (2 : ℤ) ∣ y i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) 2).mp (congrFun hmod i)
        choose u hu using hdvd; exact ⟨u, funext fun i => (hu i).symm⟩
      unfold dualGaussianMassNonzero
      refine tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun u : Fin m → ℤ =>
          if u = 0 then (0 : ℝ) else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ u))) => φ x.val)
        (fun _ _ h => Subtype.ext (hφ_inj h)) (fun y hy => ?_) (fun x => ?_)
      · have hmem : y ∈ Set.range φ := by by_contra hnr; exact hy (hsupp y hnr)
        rcases hmem with ⟨u, rfl⟩
        have hu0 : u ≠ 0 := by
          intro h0; subst h0; apply hy; dsimp only [gEven, φ]
          rw [ite_eq_right]; intro h; exact h.1 (funext fun _ => by simp only [mul_zero, Pi.zero_apply])
        refine ⟨⟨u, ?_⟩, rfl⟩
        simp only [Function.mem_support, hu0, ↓reduceIte]; exact (gaussianRho_pos _ _).ne'
      · have hu0 : x.val ≠ 0 := by
          intro h0; have hx := x.property; simp only [Function.mem_support, h0, ↓reduceIte] at hx; exact hx rfl
        have hφ0 : φ x.val ≠ 0 := fun h0 => hu0 (funext fun i => by
          have h1 : 2 * x.val i = 0 := by simpa only [φ, Pi.zero_apply] using congrFun h0 i
          rw [Pi.zero_apply]; omega)
        have hφmod : (fun i => (φ x.val i : ZMod 2)) = 0 := funext fun i => by
          dsimp only [φ]; rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]; rfl
        dsimp only [gEven]; rw [ite_eq_left ⟨hφ0, hφmod⟩, ite_eq_right hu0]
        have hl : liftZ (φ x.val) = (2 : ℝ) • liftZ x.val := funext fun i => by
          simp only [liftZ, φ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
        rw [hl, Matrix.mulVec_smul]; unfold gaussianRho; rw [vecSqNorm_smul]; congr 1
        field_simp [hs.ne']
    rw [tsum_congr hg_pt, hEven_sum.tsum_add hOdd_sum, hEven_eq]
    rfl
  rw [hf_split]
  have habs := abs_le.mp (hbound.trans_eq hg_eq_eps)
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith only [habs.1]) hV_pos.le
  · exact mul_le_mul_of_nonneg_left (by linarith only [habs.2]) hV_pos.le

/-- **Deterministic `B7` (`s ↦ √2 s`) Squaring on `cycleSublattice M C` Dual Mass:**
`dualGaussianMassNonzero B (√2 s) + cycleExtraDualMass B M C (√2 s) ≤ (dualGaussianMassNonzero B s + cycleExtraDualMass B M C s)^2`! -/
theorem cycleSublattice_dual_sqrt2_le_sq {m C : Nat}
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) {s : ℝ} (hs : 0 < s) :
    dualGaussianMassNonzero B (Real.sqrt 2 * s) + cycleExtraDualMass B M C (Real.sqrt 2 * s) ≤
      (dualGaussianMassNonzero B s + cycleExtraDualMass B M C s) ^ 2 := by
  have h1 := dualGaussianMassNonzero_sqrt2_le_sq B hdet hs
  have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
  have hsum_2s : Summable (fun y : Fin m → ℤ => gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num : (0 : ℝ) < 2) hs) 0
  let Q : (Fin m → ℤ) → Prop := fun y =>
    (fun i => (y i : ZMod 2)) ≠ 0 ∧
      ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2)
  let g1 : (Fin m → ℤ) → ℝ := fun y => if Q y then gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0
  have hg1_nn : ∀ y, 0 ≤ g1 y := fun y => by dsimp only [g1]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]
  have hg1_sum : Summable g1 :=
    Summable.of_nonneg_of_le hg1_nn (fun y => by dsimp only [g1]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_2s
  have h2 : cycleExtraDualMass B M C (Real.sqrt 2 * s) ≤ (cycleExtraDualMass B M C s) ^ 2 := by
    have hrpow := tsum_rpow_le_rpow_tsum hg1_nn hg1_sum (p := 2) (by norm_num)
    have hsq : ∀ y, (g1 y) ^ (2 : ℝ) = if Q y then gaussianRho (2 / (Real.sqrt 2 * s)) ((B⁻¹)ᵀ.mulVec (liftZ y)) else 0 := fun y => by
      dsimp only [g1]; split_ifs
      · rw [Real.rpow_two]; unfold gaussianRho; rw [sq, ← Real.exp_add]; congr 1
        have hs2 : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        rw [div_pow, div_pow, hs2]; field_simp [hs.ne']; ring
      · rw [Real.zero_rpow (by norm_num)]
    have hts : (∑' y, g1 y) ^ (2 : ℝ) = (cycleExtraDualMass B M C s) ^ 2 := by
      rw [Real.rpow_two]; rfl
    rw [tsum_congr hsq, hts] at hrpow
    exact hrpow.2
  have hnn1 := dualGaussianMassNonzero_nonneg B s
  have hnn2 := cycleExtraDualMass_nonneg B M C s
  nlinarith only [h1, h2, hnn1, hnn2]

-- =====================================================================
-- Section 3: Exact Parallelogram Level-1 `S_ideal` Lower Bound
-- =====================================================================

/-- Helper 1 for `lvl1_S_ideal_lower_bound`: replace `Z1 * qc c` by its uniform upper bound `U`. -/
private theorem lvl1_S_ideal_step1 {m a1 : Nat}
    {lvlMem1 : (Fin m → ℤ) → Prop} {isShort : (Fin m → ℤ) → Bool}
    (emb : (Fin m → ℤ) → (Fin m → ℝ)) (rep1 : Fin (2 ^ a1) → Fin m → ℤ)
    (hrep_shift : ∀ c (u : Fin m → ℤ), lvlMem1 (fun j => rep1 c j + 2 * u j))
    {s0 Z1 U : ℝ} (hZ1 : 0 < Z1) (hU_pos : 0 < U)
    (hZ1_sum : Summable fun w : {w : Fin m → ℤ // lvlMem1 w} => gaussianRho (Real.sqrt 2 * s0) (emb w.val))
    (hqc_ub : ∀ c : Fin (2 ^ a1),
      (∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) ≤ U)
    (hqc_pos : ∀ c : Fin (2 ^ a1),
      0 < ∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) :
    ((1 / (Z1 * U)) * ∑ c : Fin (2 ^ a1),
      ∑' u : Fin m → ℤ, ∑' v : Fin m → ℤ,
        let wu := fun j => rep1 c j + 2 * u j
        let wv := fun j => rep1 c j + 2 * v j
        if isShort (fun j => (wu j + wv j) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb wu) * gaussianRho (Real.sqrt 2 * s0) (emb wv)
        else 0) ≤
    ∑ c : Fin (2 ^ a1),
      let qc := (∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) / Z1
      (∑' u : Fin m → ℤ,
        let wu := fun j => rep1 c j + 2 * u j
        (gaussianRho (Real.sqrt 2 * s0) (emb wu) / Z1) *
        (∑' v : Fin m → ℤ,
          let wv := fun j => rep1 c j + 2 * v j
          if isShort (fun j => (wu j + wv j) / 2) = true then
            gaussianRho (Real.sqrt 2 * s0) (emb wv) / (Z1 * qc)
          else 0)) := by
  have hcos_sum : ∀ c : Fin (2 ^ a1),
      Summable fun u : Fin m → ℤ => gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) := fun c => by
    let f : (Fin m → ℤ) → {w : Fin m → ℤ // lvlMem1 w} := fun u => ⟨fun j => rep1 c j + 2 * u j, hrep_shift c u⟩
    have hinj : Function.Injective f := fun u1 u2 hEq => funext fun j => by
      have h1 : rep1 c j + 2 * u1 j = rep1 c j + 2 * u2 j := congrFun (congrArg Subtype.val hEq) j
      linarith only [h1]
    exact (hZ1_sum.comp_injective hinj).congr fun _ => rfl
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ => ?_
  set qc := (∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) / Z1
  have hZqc_eq : Z1 * qc = ∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) :=
    mul_div_cancel₀ _ hZ1.ne'
  have hZqc_pos : 0 < Z1 * qc := hZqc_eq ▸ hqc_pos c
  have hZqc_le : Z1 * qc ≤ U := hZqc_eq ▸ hqc_ub c
  have hsum_v : ∀ u : Fin m → ℤ,
      Summable fun v : Fin m → ℤ =>
        let wu := fun j => rep1 c j + 2 * u j
        let wv := fun j => rep1 c j + 2 * v j
        if isShort (fun j => (wu j + wv j) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb wv) / (Z1 * qc) else 0 := fun u =>
    Summable.of_nonneg_of_le (fun v => by dsimp only; split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZqc_pos.le; exact le_rfl])
      (fun v => by dsimp only; split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le hZqc_pos.le])
      ((hcos_sum c).div_const _)
  have hsum_u_rhs : Summable fun u : Fin m → ℤ =>
      let wu := fun j => rep1 c j + 2 * u j
      (gaussianRho (Real.sqrt 2 * s0) (emb wu) / Z1) *
      (∑' v : Fin m → ℤ,
        let wv := fun j => rep1 c j + 2 * v j
        if isShort (fun j => (wu j + wv j) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb wv) / (Z1 * qc) else 0) := by
    refine Summable.of_nonneg_of_le (fun u => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le hZ1.le)
      (tsum_nonneg fun v => by dsimp only; split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZqc_pos.le; exact le_rfl]))
      (fun u => ?_) ((hcos_sum c).div_const Z1)
    refine mul_le_of_le_one_right (div_nonneg (gaussianRho_pos _ _).le hZ1.le) ?_
    have h1 : (∑' v : Fin m → ℤ, if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / (Z1 * qc) else 0) ≤
        ∑' v : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / (Z1 * qc) :=
      (hsum_v u).tsum_le_tsum (fun v => by split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le hZqc_pos.le])
        ((hcos_sum c).div_const _)
    have hrhs : (∑' v : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / (Z1 * qc)) = 1 := by
      rw [tsum_div_const, hZqc_eq, div_self (hqc_pos c).ne']
    exact h1.trans hrhs.le
  have hpt_u : ∀ u : Fin m → ℤ,
      (1 / (Z1 * U)) * ∑' v : Fin m → ℤ,
        (if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) *
            gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) else 0) ≤
      (gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) / Z1) *
        ∑' v : Fin m → ℤ,
          if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
            gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / (Z1 * qc) else 0 := fun u => by
    have hv_eq : (1 / (Z1 * U)) * ∑' v : Fin m → ℤ,
          (if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
            gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) *
              gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) else 0) =
        (gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) / Z1) *
          ∑' v : Fin m → ℤ,
            if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
              gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / U else 0 := by
      rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun v => ?_; split_ifs <;> ring
    rw [hv_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (gaussianRho_pos _ _).le hZ1.le)
    have hsum_vU : Summable fun v : Fin m → ℤ =>
        if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) / U else 0 :=
      Summable.of_nonneg_of_le (fun v => by split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hU_pos.le; exact le_rfl])
        (fun v => by split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le hU_pos.le])
        ((hcos_sum c).div_const U)
    exact hsum_vU.tsum_le_tsum (fun v => by
      split_ifs
      · exact div_le_div_of_nonneg_left (gaussianRho_pos _ _).le hZqc_pos hZqc_le
      · exact le_rfl) (hsum_v u)
  have hsum_u_lhs : Summable fun u : Fin m → ℤ =>
      (1 / (Z1 * U)) * ∑' v : Fin m → ℤ,
        if isShort (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * v j)) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)) *
            gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * v j)) else 0 :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (by positivity)
      (tsum_nonneg fun v => by split_ifs <;> [exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le; exact le_rfl]))
      hpt_u hsum_u_rhs
  rw [← tsum_mul_left]
  exact hsum_u_lhs.tsum_le_tsum hpt_u hsum_u_rhs

/-- Helper 2 for `lvl1_S_ideal_lower_bound`: parallelogram re-indexing `(c, u, v) ↔ (z, w)`. -/
private theorem lvl1_S_ideal_double_eq {m a1 : Nat}
    {lvlMem1 : (Fin m → ℤ) → Prop} {isShort : (Fin m → ℤ) → Bool}
    (emb : (Fin m → ℤ) → (Fin m → ℝ))
    (hemb_add : ∀ u v, emb (fun j => u j + v j) = emb u + emb v)
    (hemb_two : ∀ u, emb (fun j => 2 * u j) = (2 : ℝ) • emb u)
    (rep1 : Fin (2 ^ a1) → Fin m → ℤ) (cos1 : (Fin m → ℤ) → Nat)
    (hcos1_lt : ∀ w, cos1 w < 2 ^ a1)
    (hrep_shift : ∀ c (u : Fin m → ℤ),
      lvlMem1 (fun j => rep1 c j + 2 * u j) ∧ cos1 (fun j => rep1 c j + 2 * u j) = c.val)
    (hcos_rep : ∀ c w, lvlMem1 w → cos1 w = c.val →
      ∃! u : Fin m → ℤ, ∀ j, w j = rep1 c j + 2 * u j)
    (hMem1_sub : ∀ u v, lvlMem1 u → lvlMem1 v → lvlMem1 (fun j => u j - v j))
    (hMem1_two : ∀ z : Fin m → ℤ, lvlMem1 (fun j => 2 * z j))
    {s0 : ℝ} (hs0 : 0 < s0)
    (hZ1_sum : Summable fun w : {w : Fin m → ℤ // lvlMem1 w} => gaussianRho (Real.sqrt 2 * s0) (emb w.val)) :
    Summable (fun p : (Fin m → ℤ) × {w : Fin m → ℤ // lvlMem1 w} =>
      if isShort p.1 = true then gaussianRho s0 (emb p.1) * gaussianRho s0 (emb p.2.val - emb p.1) else 0) ∧
    (∑ c : Fin (2 ^ a1), ∑' u : Fin m → ℤ, ∑' v : Fin m → ℤ,
      let wu := fun j => rep1 c j + 2 * u j
      let wv := fun j => rep1 c j + 2 * v j
      if isShort (fun j => (wu j + wv j) / 2) = true then
        gaussianRho (Real.sqrt 2 * s0) (emb wu) * gaussianRho (Real.sqrt 2 * s0) (emb wv)
      else 0) =
    ∑' z : Fin m → ℤ, ∑' w : {w : Fin m → ℤ // lvlMem1 w},
      if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 := by
  have hsum_pair : ∀ c : Fin (2 ^ a1), ∀ u : Fin m → ℤ,
      (∑' v : Fin m → ℤ,
        let wu := fun j => rep1 c j + 2 * u j
        let wv := fun j => rep1 c j + 2 * v j
        if isShort (fun j => (wu j + wv j) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb wu) * gaussianRho (Real.sqrt 2 * s0) (emb wv)
        else 0) =
      ∑' z : Fin m → ℤ,
        let wu := fun j => rep1 c j + 2 * u j
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb wu - emb z) else 0 := fun c u => by
    let eV : (Fin m → ℤ) ≃ (Fin m → ℤ) :=
      { toFun := fun z j => z j - rep1 c j - u j
        invFun := fun v j => rep1 c j + u j + v j
        left_inv := fun z => funext fun j => by dsimp only; omega
        right_inv := fun v => funext fun j => by dsimp only; omega }
    rw [← eV.tsum_eq]
    refine tsum_congr fun z => ?_
    have heV : ∀ z j, eV z j = z j - rep1 c j - u j := fun _ _ => rfl
    have hmid : (fun j => (rep1 c j + 2 * u j + (rep1 c j + 2 * eV z j)) / 2) = z := funext fun j => by
      rw [heV]; omega
    dsimp only; rw [hmid]
    split_ifs
    · have hpar : emb (fun j => rep1 c j + 2 * u j) + emb (fun j => rep1 c j + 2 * eV z j) =
          (2 : ℝ) • emb z := by
        rw [← hemb_add, ← hemb_two]; congr 1; funext j; rw [heV]; ring
      exact gaussianRho_parallelogram hs0 _ _ _ hpar
    · rfl
  let toM1 : Fin (2 ^ a1) × (Fin m → ℤ) → {w : Fin m → ℤ // lvlMem1 w} :=
    fun p => ⟨fun j => rep1 p.1 j + 2 * p.2 j, (hrep_shift p.1 p.2).1⟩
  have htoM1_inj : Function.Injective toM1 := fun ⟨c1, u1⟩ ⟨c2, u2⟩ hEq => by
    have hw : (fun j => rep1 c1 j + 2 * u1 j) = (fun j => rep1 c2 j + 2 * u2 j) := congrArg Subtype.val hEq
    have hc : c1 = c2 := Fin.ext (by
      have h1 := (hrep_shift c1 u1).2; have h2 := (hrep_shift c2 u2).2
      rw [hw] at h1; exact h1.symm.trans h2)
    subst hc
    exact Prod.ext rfl (funext fun j => by dsimp only; have h1 := congrFun hw j; linarith only [h1])
  have hsum_zw : Summable (fun p : (Fin m → ℤ) × {w : Fin m → ℤ // lvlMem1 w} =>
      if isShort p.1 = true then gaussianRho s0 (emb p.1) * gaussianRho s0 (emb p.2.val - emb p.1) else 0) := by
    let φ : (Fin m → ℤ) × {w : Fin m → ℤ // lvlMem1 w} → {w : Fin m → ℤ // lvlMem1 w} × {w : Fin m → ℤ // lvlMem1 w} :=
      fun p => (p.2, ⟨fun j => 2 * p.1 j - p.2.val j, hMem1_sub _ _ (hMem1_two p.1) p.2.property⟩)
    have hφ_inj : Function.Injective φ := fun p1 p2 hEq => by
      have hw : p1.2 = p2.2 := congrArg Prod.fst hEq
      have h2 := congrArg (fun x => x.2.val) hEq
      have hz : p1.1 = p2.1 := funext fun j => by
        have hj := congrFun h2 j; have hwj := congrFun (congrArg Subtype.val hw) j
        dsimp only [φ] at hj; omega
      exact Prod.ext hz hw
    have hprod_sum : Summable (fun q : {w : Fin m → ℤ // lvlMem1 w} × {w : Fin m → ℤ // lvlMem1 w} =>
        gaussianRho (Real.sqrt 2 * s0) (emb q.1.val) * gaussianRho (Real.sqrt 2 * s0) (emb q.2.val)) :=
      hZ1_sum.mul_of_nonneg hZ1_sum (fun _ => (gaussianRho_pos _ _).le) (fun _ => (gaussianRho_pos _ _).le)
    refine Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le; exact le_rfl])
      (fun p => ?_) (hprod_sum.comp_injective hφ_inj)
    have hpar : emb p.2.val + emb (fun j => 2 * p.1 j - p.2.val j) = (2 : ℝ) • emb p.1 := by
      rw [← hemb_add, ← hemb_two]; congr 1; funext j; ring
    have heq := (gaussianRho_parallelogram hs0 _ _ _ hpar).symm
    dsimp only [Function.comp_apply, φ]
    split_ifs
    · exact heq.le
    · exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le
  refine ⟨hsum_zw, ?_⟩
  have hrew1 : (∑ c : Fin (2 ^ a1), ∑' u : Fin m → ℤ, ∑' v : Fin m → ℤ,
        let wu := fun j => rep1 c j + 2 * u j
        let wv := fun j => rep1 c j + 2 * v j
        if isShort (fun j => (wu j + wv j) / 2) = true then
          gaussianRho (Real.sqrt 2 * s0) (emb wu) * gaussianRho (Real.sqrt 2 * s0) (emb wv)
        else 0) =
      ∑ c : Fin (2 ^ a1), ∑' u : Fin m → ℤ, ∑' z : Fin m → ℤ,
        if isShort z = true then
          gaussianRho s0 (emb z) * gaussianRho s0 (emb (toM1 (c, u)).val - emb z)
        else 0 :=
    Finset.sum_congr rfl fun c _ => tsum_congr fun u => hsum_pair c u
  rw [hrew1]
  have hsum_wz : Summable (fun p : {w : Fin m → ℤ // lvlMem1 w} × (Fin m → ℤ) =>
      if isShort p.2 = true then gaussianRho s0 (emb p.2) * gaussianRho s0 (emb p.1.val - emb p.2) else 0) :=
    hsum_zw.comp_injective (Equiv.prodComm _ _).injective
  have hsum_w : Summable (fun w : {w : Fin m → ℤ // lvlMem1 w} =>
      ∑' z : Fin m → ℤ,
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0) :=
    ((summable_prod_of_nonneg fun p => by
      split_ifs <;> [exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le; exact le_rfl]).mp hsum_wz).2
  have hsplit_c : (∑ c : Fin (2 ^ a1), ∑' u : Fin m → ℤ, ∑' z : Fin m → ℤ,
        if isShort z = true then
          gaussianRho s0 (emb z) * gaussianRho s0 (emb (toM1 (c, u)).val - emb z)
        else 0) =
      ∑' w : {w : Fin m → ℤ // lvlMem1 w}, ∑' z : Fin m → ℤ,
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 := by
    let gc : Fin (2 ^ a1) → {w : Fin m → ℤ // lvlMem1 w} → ℝ := fun c w =>
      if cos1 w.val = c.val then
        ∑' z : Fin m → ℤ, if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0
      else 0
    have hterm_nn : ∀ w : {w : Fin m → ℤ // lvlMem1 w},
        0 ≤ ∑' z : Fin m → ℤ, if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 :=
      fun w => tsum_nonneg fun z => by
        by_cases hs : isShort z = true
        · rw [ite_eq_left hs]; exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le
        · rw [ite_eq_right hs]
    have hgc_sum : ∀ c ∈ (Finset.univ : Finset (Fin (2 ^ a1))), Summable (gc c) := fun c _ =>
      Summable.of_nonneg_of_le
        (fun w => by dsimp only [gc]; split_ifs; exact hterm_nn w; exact le_rfl)
        (fun w => by dsimp only [gc]; split_ifs; exact le_rfl; exact hterm_nn w)
        hsum_w
    have hpt : ∀ w : {w : Fin m → ℤ // lvlMem1 w},
        (∑' z : Fin m → ℤ, if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0) =
        ∑ c : Fin (2 ^ a1), gc c w := fun w => by
      rw [Finset.sum_eq_single ⟨cos1 w.val, hcos1_lt w.val⟩
        (fun c _ hne => by dsimp only [gc]; rw [ite_eq_right (fun h => hne (Fin.ext h.symm))])
        (fun h => absurd (Finset.mem_univ _) h)]
      dsimp only [gc]; rw [ite_eq_left rfl]
    rw [tsum_congr hpt, Summable.tsum_finsetSum hgc_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    let ψ : (Fin m → ℤ) → {w : Fin m → ℤ // lvlMem1 w} := fun u => toM1 (c, u)
    have hψ_inj : Function.Injective ψ := fun u1 u2 hEq => (Prod.mk.inj (htoM1_inj hEq)).2
    refine (tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun u : Fin m → ℤ =>
        ∑' z : Fin m → ℤ, if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb (toM1 (c, u)).val - emb z) else 0) => ψ x.val)
      (fun _ _ h => Subtype.ext (hψ_inj h)) (fun w hw => ?_) (fun x => ?_)).symm
    · have hcw : cos1 w.val = c.val := by
        by_contra hne; apply hw; dsimp only [gc]; rw [ite_eq_right hne]
      obtain ⟨u, hu, _⟩ := hcos_rep c w.val w.property hcw
      have hψu : ψ u = w := Subtype.ext (funext fun j => (hu j).symm)
      refine ⟨⟨u, ?_⟩, hψu⟩
      intro h0; apply hw; dsimp only [gc]; rw [ite_eq_left hcw, ← hψu]; exact h0
    · dsimp only [gc, ψ]; rw [ite_eq_left (hrep_shift c x.val).2]
  rw [hsplit_c]
  exact (Summable.tsum_comm (f := fun (w : {w : Fin m → ℤ // lvlMem1 w}) (z : Fin m → ℤ) =>
    if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0) hsum_wz).symm

/-- **Exact Level-1 Ideal Short-Hit Probability Lower Bound (`GoodTowerData.hS_ideal_le`):** -/
theorem lvl1_S_ideal_lower_bound {m a1 : Nat}
    {lvlMem1 : (Fin m → ℤ) → Prop} {isShort : (Fin m → ℤ) → Bool}
    (emb : (Fin m → ℤ) → (Fin m → ℝ))
    (hemb_add : ∀ u v, emb (fun j => u j + v j) = emb u + emb v)
    (hemb_two : ∀ u, emb (fun j => 2 * u j) = (2 : ℝ) • emb u)
    (rep1 : Fin (2 ^ a1) → Fin m → ℤ)
    (cos1 : (Fin m → ℤ) → Nat)
    (hcos1_lt : ∀ w, cos1 w < 2 ^ a1)
    (hrep_shift : ∀ c (u : Fin m → ℤ),
      lvlMem1 (fun j => rep1 c j + 2 * u j) ∧ cos1 (fun j => rep1 c j + 2 * u j) = c.val)
    (hcos_rep : ∀ c w, lvlMem1 w → cos1 w = c.val →
      ∃! u : Fin m → ℤ, ∀ j, w j = rep1 c j + 2 * u j)
    (hMem1_sub : ∀ u v, lvlMem1 u → lvlMem1 v → lvlMem1 (fun j => u j - v j))
    (hMem1_two : ∀ z : Fin m → ℤ, lvlMem1 (fun j => 2 * z j))
    {s0 detM0 detM1 Z1 eden1 enum1 em1s1 rhoG : ℝ}
    (hs0 : 0 < s0) (hdetM0 : 0 < detM0) (hdetM1 : 0 < detM1) (hZ1 : 0 < Z1)
    (heden1 : 0 ≤ eden1) (henum1 : enum1 ≤ 1) (hem1s1 : 0 ≤ em1s1) (hrhoG : 0 ≤ rhoG)
    (hZ1_sum : Summable fun w : {w : Fin m → ℤ // lvlMem1 w} => gaussianRho (Real.sqrt 2 * s0) (emb w.val))
    (hZ1_ub : Z1 ≤ ((Real.sqrt 2 * s0) ^ m / detM1) * (1 + em1s1))
    (hqc_ub : ∀ c : Fin (2 ^ a1),
      (∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) ≤
        ((s0 / Real.sqrt 2) ^ m / detM0) * (1 + eden1))
    (hqc_pos : ∀ c : Fin (2 ^ a1),
      0 < ∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j)))
    (hsmooth1 : ∀ z : Fin m → ℤ,
      Summable (fun w : {w : Fin m → ℤ // lvlMem1 w} => gaussianRho s0 (emb w.val - emb z)) ∧
      (s0 ^ m / detM1) * (1 - enum1) ≤
        ∑' w : {w : Fin m → ℤ // lvlMem1 w}, gaussianRho s0 (emb w.val - emb z))
    (hrhoG_sum : Summable fun z : Fin m → ℤ => if isShort z = true then gaussianRho s0 (emb z) else 0)
    (hrhoG_le : rhoG ≤ ∑' z : Fin m → ℤ, if isShort z = true then gaussianRho s0 (emb z) else 0) :
    ((1 - enum1) / ((1 + eden1) * (1 + em1s1))) * (rhoG * detM0 / s0 ^ m) ≤
      ∑ c : Fin (2 ^ a1),
        let qc := (∑' u : Fin m → ℤ, gaussianRho (Real.sqrt 2 * s0) (emb (fun j => rep1 c j + 2 * u j))) / Z1
        (∑' u : Fin m → ℤ,
          let wu := fun j => rep1 c j + 2 * u j
          (gaussianRho (Real.sqrt 2 * s0) (emb wu) / Z1) *
          (∑' v : Fin m → ℤ,
            let wv := fun j => rep1 c j + 2 * v j
            if isShort (fun j => (wu j + wv j) / 2) = true then
              gaussianRho (Real.sqrt 2 * s0) (emb wv) / (Z1 * qc)
            else 0)) := by
  let U : ℝ := ((s0 / Real.sqrt 2) ^ m / detM0) * (1 + eden1)
  have hU_pos : 0 < U := by dsimp only [U]; positivity
  have hstep1 := lvl1_S_ideal_step1 (isShort := isShort) emb rep1 (fun c u => (hrep_shift c u).1) hZ1 hU_pos hZ1_sum hqc_ub hqc_pos
  obtain ⟨hsum_zw, hdouble_eq⟩ := lvl1_S_ideal_double_eq emb hemb_add hemb_two rep1 cos1
    hcos1_lt hrep_shift hcos_rep hMem1_sub hMem1_two hs0 hZ1_sum
  have hinner_ge : ∀ z : Fin m → ℤ,
      ((s0 ^ m / detM1) * (1 - enum1)) * (if isShort z = true then gaussianRho s0 (emb z) else 0) ≤
      ∑' w : {w : Fin m → ℤ // lvlMem1 w},
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 := fun z => by
    by_cases hs : isShort z = true
    · simp only [hs, ↓reduceIte, tsum_mul_left]
      have h1 := mul_le_mul_of_nonneg_left (hsmooth1 z).2 (gaussianRho_pos s0 (emb z)).le
      linarith only [h1]
    · rw [ite_eq_right hs, mul_zero]; simp only [ite_eq_right hs, tsum_zero, le_rfl]
  have hsum_rhs_z : Summable fun z : Fin m → ℤ =>
      ∑' w : {w : Fin m → ℤ // lvlMem1 w},
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 :=
    ((summable_prod_of_nonneg fun p => by
      split_ifs <;> [exact mul_nonneg (gaussianRho_pos _ _).le (gaussianRho_pos _ _).le; exact le_rfl]).mp hsum_zw).2
  have htot_ge : ((s0 ^ m / detM1) * (1 - enum1)) * rhoG ≤
      ∑' z : Fin m → ℤ, ∑' w : {w : Fin m → ℤ // lvlMem1 w},
        if isShort z = true then gaussianRho s0 (emb z) * gaussianRho s0 (emb w.val - emb z) else 0 := by
    have hcoeff_nn : 0 ≤ (s0 ^ m / detM1) * (1 - enum1) :=
      mul_nonneg (div_nonneg (pow_nonneg hs0.le m) hdetM1.le) (sub_nonneg.mpr henum1)
    calc ((s0 ^ m / detM1) * (1 - enum1)) * rhoG
        ≤ ((s0 ^ m / detM1) * (1 - enum1)) *
            ∑' z : Fin m → ℤ, (if isShort z = true then gaussianRho s0 (emb z) else 0) :=
          mul_le_mul_of_nonneg_left hrhoG_le hcoeff_nn
      _ = ∑' z : Fin m → ℤ, ((s0 ^ m / detM1) * (1 - enum1)) *
            (if isShort z = true then gaussianRho s0 (emb z) else 0) := tsum_mul_left.symm
      _ ≤ _ := (hrhoG_sum.mul_left _).tsum_le_tsum hinner_ge hsum_rhs_z
  have hZU_le : Z1 * U ≤ ((s0 ^ (2 * m) / (detM1 * detM0)) * ((1 + eden1) * (1 + em1s1))) := by
    have h1 := mul_le_mul_of_nonneg_right hZ1_ub hU_pos.le
    have hpow : (Real.sqrt 2 * s0) ^ m * (s0 / Real.sqrt 2) ^ m = s0 ^ (2 * m) := by
      rw [← mul_pow, show Real.sqrt 2 * s0 * (s0 / Real.sqrt 2) = s0 ^ 2 by
        have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq], ← pow_mul, mul_comm 2 m]
    have hrew : ((Real.sqrt 2 * s0) ^ m / detM1) * (1 + em1s1) * (((s0 / Real.sqrt 2) ^ m / detM0) * (1 + eden1)) =
        (s0 ^ (2 * m) / (detM1 * detM0)) * ((1 + eden1) * (1 + em1s1)) := by
      rw [← hpow]; ring
    exact h1.trans_eq hrew
  have hfinal_lhs : ((1 - enum1) / ((1 + eden1) * (1 + em1s1))) * (rhoG * detM0 / s0 ^ m) ≤
      (1 / (Z1 * U)) * (((s0 ^ m / detM1) * (1 - enum1)) * rhoG) := by
    have hden_pos : 0 < (s0 ^ (2 * m) / (detM1 * detM0)) * ((1 + eden1) * (1 + em1s1)) := by positivity
    have hinv := one_div_le_one_div_of_le (mul_pos hZ1 hU_pos) hZU_le
    have hnum_nn : 0 ≤ ((s0 ^ m / detM1) * (1 - enum1)) * rhoG :=
      mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hs0.le m) hdetM1.le) (sub_nonneg.mpr henum1)) hrhoG
    have hmul := mul_le_mul_of_nonneg_right hinv hnum_nn
    have heq : (1 / ((s0 ^ (2 * m) / (detM1 * detM0)) * ((1 + eden1) * (1 + em1s1)))) *
          (((s0 ^ m / detM1) * (1 - enum1)) * rhoG) =
        ((1 - enum1) / ((1 + eden1) * (1 + em1s1))) * (rhoG * detM0 / s0 ^ m) := by
      have hs2m : s0 ^ (2 * m) = s0 ^ m * s0 ^ m := by rw [two_mul, pow_add]
      rw [hs2m]
      have hs0m : s0 ^ m ≠ 0 := (pow_pos hs0 m).ne'
      have hed : 1 + eden1 ≠ 0 := by linarith only [heden1]
      have hem : 1 + em1s1 ≠ 0 := by linarith only [hem1s1]
      field_simp [hs0m, hdetM0.ne', hdetM1.ne', hed, hem]
    exact heq.symm.le.trans hmul
  exact hfinal_lhs.trans ((mul_le_mul_of_nonneg_left (htot_ge.trans_eq hdouble_eq.symm) (by positivity)).trans hstep1)

end Submission.Tower

