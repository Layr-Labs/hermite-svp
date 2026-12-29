import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
# AS18 ("Just Take the Average!", SOSA 2018) Discrete Gaussian Mathematics (`AS18Math`)

Self-contained Lean 4 formalization of the core theorems behind the single-exponential
`2^{β + o(β)}` discrete Gaussian SVP oracle of Aggarwal–Stephens-Davidowitz (SOSA 2018):

1. **Parallelogram Law & Gaussian Product Identity** (`vecNormSq_parallelogram`,
   `gaussRho_mul_parallelogram`):
   `ρ_s(z + w) · ρ_s(z - w) = ρ_{s/√2}(z) · ρ_{s/√2}(w)` for all `z, w ∈ ℤ^d` and `s > 0`.
2. **Exact Mod-2 Coset Bijection** (`cosetPairEquiv`):
   `{(x, y) ∈ (2ℤ^d + c)²} ≃ {(z, w) ∈ ℤ^d × ℤ^d | (z + w) mod 2 = c}` via `(x, y) ↦ ((x+y)/2, (x-y)/2)`.
3. **Summability & Positivity** (`summable_gaussRho`, `cosetMass_pos`):
   For any full-rank integer basis `B` (`det B ≠ 0`) and `s > 0`, `ρ_s` is summable over `ℤ^d`
   and every coset `2ℤ^d + c` has strictly positive Gaussian mass.
4. **AS18 Lemma 6 — Exact Coset-Averaging Theorem** (`as18_lemma6_uncond`, `as18_lemma6_cond`):
   For *any* `s > 0` (no smoothing condition required!), if `X₁, X₂ ~ D_{2Λ + c, s}` are independent,
   then conditioned on `(X₁ + X₂)/2 ∈ 2Λ + d`, the average `(X₁ + X₂)/2` is distributed *exactly*
   as `D_{2Λ + d, s/√2}`!
5. **Exact Nonzero-Difference Lower Bound** (`as18_coset_pair_ne_prob_ge`):
   For any coset `d`, `s > 0`, and nonzero `v* ∈ ℤ^d` with `‖B v*‖² ≤ μ²`,
   `∑_{y ∈ 2ℤ^d + d} D_{2Λ+d, s}(y)² ≤ 1 / (1 + 2 exp(-4π μ² / s²))`,
   so `Pr[Z₁ ≠ Z₂] ≥ 1 - 1 / (1 + 2 exp(-4π μ² / s²))`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace HermiteSVP.AS18

open scoped BigOperators Matrix

-- =====================================================================
-- 1. Lattice Squared Norm, Parallelogram Law & Gaussian Weight `ρ_s`
-- =====================================================================

/-- Squared Euclidean norm `‖B x‖²` of the lattice vector `B x` for integer coordinates `x : Fin d → ℤ`. -/
def vecNormSq {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (x : Fin d → Int) : ℝ :=
  ∑ i : Fin d, (∑ j : Fin d, (B i j : ℝ) * (x j : ℝ)) ^ 2

theorem vecNormSq_nonneg {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (x : Fin d → Int) :
    0 ≤ vecNormSq B x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_neg {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (x : Fin d → Int) :
    vecNormSq B (-x) = vecNormSq B x := by
  unfold vecNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∑ j : Fin d, (B i j : ℝ) * ((-x) j : ℝ)) = -(∑ j : Fin d, (B i j : ℝ) * (x j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.neg_apply]
  rw [h, neg_sq]

/-- Exact parallelogram law for `vecNormSq B`:
`‖B(z + w)‖² + ‖B(z - w)‖² = 2‖B z‖² + 2‖B w‖²`. -/
theorem vecNormSq_parallelogram {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (z w : Fin d → Int) :
    vecNormSq B (z + w) + vecNormSq B (z - w) = 2 * vecNormSq B z + 2 * vecNormSq B w := by
  unfold vecNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hadd : (∑ j : Fin d, (B i j : ℝ) * ((z + w) j : ℝ)) =
      (∑ j : Fin d, (B i j : ℝ) * (z j : ℝ)) + (∑ j : Fin d, (B i j : ℝ) * (w j : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.add_apply, mul_add]
  have hsub : (∑ j : Fin d, (B i j : ℝ) * ((z - w) j : ℝ)) =
      (∑ j : Fin d, (B i j : ℝ) * (z j : ℝ)) - (∑ j : Fin d, (B i j : ℝ) * (w j : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.sub_apply, mul_sub]
  rw [hadd, hsub]
  ring

/-- Gaussian weight `ρ_s(B x) = exp(-π ‖B x‖² / s²)`. -/
noncomputable def gaussRho {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ) (x : Fin d → Int) : ℝ :=
  Real.exp (-Real.pi * vecNormSq B x / s ^ 2)

theorem gaussRho_pos {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ) (x : Fin d → Int) :
    0 < gaussRho B s x :=
  Real.exp_pos _

theorem gaussRho_le_one {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ) (x : Fin d → Int) :
    gaussRho B s x ≤ 1 := by
  unfold gaussRho
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (vecNormSq_nonneg B x))
    (sq_nonneg s)

/-- **Parallelogram Gaussian Factorization**:
`ρ_s(z + w) · ρ_s(z - w) = ρ_{s/√2}(z) · ρ_{s/√2}(w)` for all `z, w ∈ ℤ^d` and `s > 0`. -/
theorem gaussRho_mul_parallelogram {d : Nat} (B : Matrix (Fin d) (Fin d) Int) {s : ℝ} (hs : 0 < s)
    (z w : Fin d → Int) :
    gaussRho B s (z + w) * gaussRho B s (z - w) =
      gaussRho B (s / Real.sqrt 2) z * gaussRho B (s / Real.sqrt 2) w := by
  unfold gaussRho
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsq : (s / Real.sqrt 2) ^ 2 = s ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  have hp := vecNormSq_parallelogram B z w
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  field_simp [hs2]
  linarith

-- =====================================================================
-- 2. Mod-2 Cosets & Exact Bijection `(x, y) ↦ ((x + y)/2, (x - y)/2)`
-- =====================================================================

/-- Parity coset of `x ∈ ℤ^d` modulo `2ℤ^d`, represented as `Fin d → Bool` (matching RV64IM bitmasks). -/
def parityCoset {d : Nat} (x : Fin d → Int) : Fin d → Bool :=
  fun i => decide (x i % 2 ≠ 0)

/-- Predicate `x ∈ 2ℤ^d + c`. -/
def inCoset {d : Nat} (c : Fin d → Bool) (x : Fin d → Int) : Prop :=
  parityCoset x = c

/-- Componentwise XOR of two mod-2 cosets. -/
def xorCoset {d : Nat} (c₁ c₂ : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (c₁ i) (c₂ i)

theorem parityCoset_add {d : Nat} (x y : Fin d → Int) :
    parityCoset (x + y) = xorCoset (parityCoset x) (parityCoset y) := by
  funext i
  simp only [parityCoset, xorCoset, Pi.add_apply]
  have hx : x i % 2 = 0 ∨ x i % 2 = 1 := Int.emod_two_eq_zero_or_one (x i)
  have hy : y i % 2 = 0 ∨ y i % 2 = 1 := Int.emod_two_eq_zero_or_one (y i)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [Int.add_emod, hx, hy]

theorem parityCoset_sub {d : Nat} (x y : Fin d → Int) :
    parityCoset (x - y) = xorCoset (parityCoset x) (parityCoset y) := by
  funext i
  simp only [parityCoset, xorCoset, Pi.sub_apply]
  have hx : x i % 2 = 0 ∨ x i % 2 = 1 := Int.emod_two_eq_zero_or_one (x i)
  have hy : y i % 2 = 0 ∨ y i % 2 = 1 := Int.emod_two_eq_zero_or_one (y i)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [Int.sub_emod, hx, hy]

/-- Exact integer average `(x + y) / 2` componentwise. -/
def avgVec {d : Nat} (x y : Fin d → Int) : Fin d → Int :=
  fun i => (x i + y i) / 2

/-- Exact integer half-difference `(x - y) / 2` componentwise. -/
def halfDiffVec {d : Nat} (x y : Fin d → Int) : Fin d → Int :=
  fun i => (x i - y i) / 2

theorem avgVec_add_halfDiff {d : Nat} {c : Fin d → Bool} {x y : Fin d → Int}
    (hx : inCoset c x) (hy : inCoset c y) :
    avgVec x y + halfDiffVec x y = x := by
  funext i
  simp only [Pi.add_apply, avgVec, halfDiffVec]
  have hpar : parityCoset x i = parityCoset y i := by rw [hx, hy]
  simp only [parityCoset] at hpar
  have h1 : x i % 2 = 0 ∨ x i % 2 = 1 := Int.emod_two_eq_zero_or_one (x i)
  have h2 : y i % 2 = 0 ∨ y i % 2 = 1 := Int.emod_two_eq_zero_or_one (y i)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · simp [h1, h2] at hpar
  · simp [h1, h2] at hpar
  · omega

theorem avgVec_sub_halfDiff {d : Nat} {c : Fin d → Bool} {x y : Fin d → Int}
    (hx : inCoset c x) (hy : inCoset c y) :
    avgVec x y - halfDiffVec x y = y := by
  funext i
  simp only [Pi.sub_apply, avgVec, halfDiffVec]
  have hpar : parityCoset x i = parityCoset y i := by rw [hx, hy]
  simp only [parityCoset] at hpar
  have h1 : x i % 2 = 0 ∨ x i % 2 = 1 := Int.emod_two_eq_zero_or_one (x i)
  have h2 : y i % 2 = 0 ∨ y i % 2 = 1 := Int.emod_two_eq_zero_or_one (y i)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · simp [h1, h2] at hpar
  · simp [h1, h2] at hpar
  · omega

/-- **Exact Coset-Pair Bijection** (for fixed input coset `c` and fixed target average `z ∈ 2ℤ^d + c'`):
The pairs `(x, y) ∈ (2ℤ^d + c)²` with `(x + y)/2 = z` are in exact bijection with
`w ∈ 2ℤ^d + (c ⊕ parityCoset z)` via `w = (x - y)/2`, inverse `(z + w, z - w)`. -/
def cosetAvgFiberEquiv {d : Nat} (c : Fin d → Bool) (z : Fin d → Int) :
    { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
        avgVec p.1.1 p.2.1 = z } ≃
    { w : Fin d → Int // inCoset (xorCoset c (parityCoset z)) w } where
  toFun := fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, havg⟩ =>
    ⟨halfDiffVec x y, by
      unfold inCoset
      have hsum : z + halfDiffVec x y = x := by rw [← havg]; exact avgVec_add_halfDiff hx hy
      have hpar := parityCoset_add z (halfDiffVec x y)
      rw [hsum, hx] at hpar
      funext i
      have hi := congrFun hpar i
      simp only [xorCoset] at hi ⊢
      cases hc : c i <;> cases hz : parityCoset z i <;> cases hw : parityCoset (halfDiffVec x y) i <;> simp_all⟩
  invFun := fun ⟨w, hw⟩ =>
    ⟨⟨⟨z + w, by
        unfold inCoset; rw [parityCoset_add, hw]
        funext i; simp only [xorCoset]
        cases c i <;> cases parityCoset z i <;> rfl⟩,
      ⟨z - w, by
        unfold inCoset; rw [parityCoset_sub, hw]
        funext i; simp only [xorCoset]
        cases c i <;> cases parityCoset z i <;> rfl⟩⟩,
      by funext i; simp only [avgVec, Pi.add_apply, Pi.sub_apply]; omega⟩
  left_inv := fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, havg⟩ => by
    ext i
    · have h1 := avgVec_add_halfDiff hx hy
      rw [havg] at h1
      exact congrFun h1 i
    · have h2 := avgVec_sub_halfDiff hx hy
      rw [havg] at h2
      exact congrFun h2 i
  right_inv := fun ⟨w, hw⟩ => by
    ext i
    simp only [halfDiffVec, Pi.add_apply, Pi.sub_apply]
    omega

-- =====================================================================
-- 3. Summability of `gaussRho` on Full-Rank Integer Lattices
-- =====================================================================

/-- Lower bound on `‖B x‖²` in terms of `∑ j, (x j)²` via the adjugate matrix `adj(B) * B = det(B) * I`. -/
theorem vecNormSq_ge_of_det_ne_zero {d : Nat} {B : Matrix (Fin d) (Fin d) Int}
    (hdet : B.det ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : Fin d → Int, c₀ * (∑ j : Fin d, (x j : ℝ) ^ 2) ≤ vecNormSq B x := by
  let A : Matrix (Fin d) (Fin d) Int := B.adjugate
  let M : ℝ := (∑ i : Fin d, ∑ j : Fin d, (A i j : ℝ) ^ 2) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hdetR : (B.det : ℝ) ^ 2 > 0 := sq_pos_of_ne_zero (by exact_mod_cast hdet)
  refine ⟨(B.det : ℝ) ^ 2 / M, div_pos hdetR hM_pos, fun x => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  -- For each i, (det B) * x_i = ∑_k A_{i,k} * (B x)_k, so by Cauchy-Schwarz:
  -- (det B)^2 * x_i^2 ≤ (∑_k A_{i,k}^2) * (∑_k (B x)_k^2) = (∑_k A_{i,k}^2) * vecNormSq B x!
  have hrow : ∀ i : Fin d,
      (B.det : ℝ) ^ 2 * (x i : ℝ) ^ 2 ≤ (∑ k : Fin d, (A i k : ℝ) ^ 2) * vecNormSq B x := by
    intro i
    have hmul : (B.det : ℝ) * (x i : ℝ) =
        ∑ k : Fin d, (A i k : ℝ) * (∑ j : Fin d, (B k j : ℝ) * (x j : ℝ)) := by
      have hAB : A * B = B.det • (1 : Matrix (Fin d) (Fin d) Int) := Matrix.adjugate_mul B
      have hInt : B.det * x i = ∑ k : Fin d, A i k * (∑ j : Fin d, B k j * x j) := by
        calc B.det * x i
            = ∑ j : Fin d, (B.det • (1 : Matrix (Fin d) (Fin d) Int)) i j * x j := by
              simp [Matrix.smul_apply, Matrix.one_apply]
          _ = ∑ j : Fin d, (A * B) i j * x j := by rw [hAB]
          _ = ∑ j : Fin d, (∑ k : Fin d, A i k * B k j) * x j := by
              refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]
          _ = ∑ k : Fin d, A i k * (∑ j : Fin d, B k j * x j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
      exact_mod_cast hInt
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun k => (A i k : ℝ)) (fun k => ∑ j : Fin d, (B k j : ℝ) * (x j : ℝ))
    rw [← hmul] at hcs
    simpa only [mul_pow, vecNormSq] using hcs
  calc (B.det : ℝ) ^ 2 * ∑ i : Fin d, (x i : ℝ) ^ 2
      = ∑ i : Fin d, (B.det : ℝ) ^ 2 * (x i : ℝ) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin d, (∑ k : Fin d, (A i k : ℝ) ^ 2) * vecNormSq B x :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin d, ∑ k : Fin d, (A i k : ℝ) ^ 2) * vecNormSq B x := (Finset.sum_mul _ _ _).symm
    _ ≤ M * vecNormSq B x := by
        have hvn := vecNormSq_nonneg B x
        dsimp only [M]
        nlinarith
    _ = vecNormSq B x * M := mul_comm _ _

/-- Finite 1D Gaussian sum bound: `∑ z ∈ Icc (-N) N, exp(-a * z²) ≤ 2 / (1 - exp(-a))`. -/
theorem sum_Icc_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (N : Nat) :
    ∑ z ∈ Finset.Icc (-(N : Int)) (N : Int), Real.exp (-a * (z : ℝ) ^ 2) ≤
      2 / (1 - Real.exp (-a)) := by
  let r : ℝ := Real.exp (-a)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hgeom : ∀ M : Nat, ∑ n ∈ Finset.range M, r ^ n ≤ 1 / (1 - r) := fun M => by
    have hmul : (1 - r) * ∑ n ∈ Finset.range M, r ^ n = 1 - r ^ M := by
      have h := mul_geom_sum r M
      linarith [show (r - 1) * ∑ n ∈ Finset.range M, r ^ n = -((1 - r) * ∑ n ∈ Finset.range M, r ^ n) by ring,
                show r ^ M - 1 = -(1 - r ^ M) by ring]
    rw [le_div_iff₀ h1mr, mul_comm, hmul]
    linarith [pow_nonneg hr_pos.le M]
  have hterm : ∀ n : Nat, Real.exp (-a * (n : ℝ) ^ 2) ≤ r ^ n := fun n => by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m => push_cast; nlinarith
    nlinarith
  have hnat_sum : ∑ n ∈ Finset.range (N + 1), Real.exp (-a * (n : ℝ) ^ 2) ≤ 1 / (1 - r) :=
    (Finset.sum_le_sum fun n _ => hterm n).trans (hgeom (N + 1))
  -- Split Icc (-N) N into {0..N} and {-N..-1} (both bounded by hnat_sum)
  have hsplit : ∑ z ∈ Finset.Icc (-(N : Int)) (N : Int), Real.exp (-a * (z : ℝ) ^ 2) ≤
      2 * ∑ n ∈ Finset.range (N + 1), Real.exp (-a * (n : ℝ) ^ 2) := by
    have hsub : Finset.Icc (-(N : Int)) (N : Int) ⊆
        (Finset.range (N + 1)).image (fun n : Nat => (n : Int)) ∪
        (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)) := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases h0 : 0 ≤ z
      · left; exact ⟨z.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · right; exact ⟨(-z).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : Int => Real.exp (-a * (z : ℝ) ^ 2)) hsub fun _ _ _ => (Real.exp_pos _).le
    have h2_eq := Finset.sum_union_inter (f := fun z : Int => Real.exp (-a * (z : ℝ) ^ 2))
      (s₁ := (Finset.range (N + 1)).image (fun n : Nat => (n : Int)))
      (s₂ := (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)))
    have h2_nonneg : 0 ≤ ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => (n : Int)) ∩
        (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)), Real.exp (-a * (z : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h2 : ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => (n : Int)) ∪
        (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)), Real.exp (-a * (z : ℝ) ^ 2) ≤
        ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => (n : Int)), Real.exp (-a * (z : ℝ) ^ 2) +
        ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)), Real.exp (-a * (z : ℝ) ^ 2) := by
      linarith
    have him1 : ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => (n : Int)), Real.exp (-a * (z : ℝ) ^ 2) =
        ∑ n ∈ Finset.range (N + 1), Real.exp (-a * (n : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.cast_inj.mp h)]
      simp only [Int.cast_natCast]
    have him2 : ∑ z ∈ (Finset.range (N + 1)).image (fun n : Nat => -(n : Int)), Real.exp (-a * (z : ℝ) ^ 2) =
        ∑ n ∈ Finset.range (N + 1), Real.exp (-a * (n : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
    linarith [h1.trans h2]
  have h2r : 2 * (1 / (1 - r)) = 2 / (1 - Real.exp (-a)) := by dsimp only [r]; ring
  linarith

/-- `gaussRho B s` is summable over `Fin d → ℤ` for any full-rank `B` and `s > 0`
(via uniform finite-box bound `summable_of_sum_le`, avoiding `Real` instance diamonds). -/
theorem summable_gaussRho {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    Summable (gaussRho B s) := by
  obtain ⟨c₀, hc₀, hbound⟩ := vecNormSq_ge_of_det_ne_zero hdet
  let a : ℝ := Real.pi * c₀ / s ^ 2
  have ha : 0 < a := div_pos (mul_pos Real.pi_pos hc₀) (sq_pos_of_pos hs)
  refine summable_of_sum_le (c := (2 / (1 - Real.exp (-a))) ^ d)
    (fun x => (gaussRho_pos B s x).le) fun F => ?_
  let N : Nat := F.sup (fun x => Finset.univ.sup (fun i => (x i).natAbs))
  let box : Finset (Fin d → Int) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : Int)) (N : Int))
  have hsub : F ⊆ box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have hi : (x i).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i))
               (Finset.le_sup (f := fun y => Finset.univ.sup (fun j => (y j).natAbs)) hx)
    rw [Finset.mem_Icc]; omega
  have hle_pt : ∀ x : Fin d → Int, gaussRho B s x ≤ ∏ i : Fin d, Real.exp (-a * (x i : ℝ) ^ 2) := fun x => by
    rw [← Real.exp_sum]
    unfold gaussRho
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i : Fin d, -a * (x i : ℝ) ^ 2 = -(Real.pi / s ^ 2) * (c₀ * ∑ i : Fin d, (x i : ℝ) ^ 2) := by
      rw [← Finset.mul_sum]; dsimp only [a]; ring
    rw [hsum, show -Real.pi * vecNormSq B x / s ^ 2 = -(Real.pi / s ^ 2) * vecNormSq B x by ring]
    exact mul_le_mul_of_nonpos_left (hbound x) (neg_nonpos.mpr (div_pos Real.pi_pos (sq_pos_of_pos hs)).le)
  calc ∑ x ∈ F, gaussRho B s x
      ≤ ∑ x ∈ box, gaussRho B s x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (gaussRho_pos B s _).le
    _ ≤ ∑ x ∈ box, ∏ i : Fin d, Real.exp (-a * (x i : ℝ) ^ 2) := Finset.sum_le_sum fun x _ => hle_pt x
    _ = ∏ _i : Fin d, ∑ z ∈ Finset.Icc (-(N : Int)) (N : Int), Real.exp (-a * (z : ℝ) ^ 2) := by
        simpa only [box] using (Finset.prod_univ_sum (t := fun _ : Fin d => Finset.Icc (-(N : Int)) (N : Int))
          (f := fun (_ : Fin d) (z : Int) => Real.exp (-a * (z : ℝ) ^ 2))).symm
    _ = (∑ z ∈ Finset.Icc (-(N : Int)) (N : Int), Real.exp (-a * (z : ℝ) ^ 2)) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 / (1 - Real.exp (-a))) ^ d :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_Icc_exp_neg_mul_sq_le ha N) d

/-- Total Gaussian mass on coset `2ℤ^d + c`. -/
noncomputable def cosetMass {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ)
    (c : Fin d → Bool) : ℝ :=
  ∑' x : { x : Fin d → Int // inCoset c x }, gaussRho B s x.1

theorem cosetMass_pos {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) :
    0 < cosetMass B s c := by
  let x₀ : Fin d → Int := fun i => if c i then 1 else 0
  have hx₀ : inCoset c x₀ := by
    funext i; simp only [parityCoset, x₀]; by_cases h : c i = true <;> simp [h]
  have hsum : Summable (fun x : { x : Fin d → Int // inCoset c x } => gaussRho B s x.1) :=
    (summable_gaussRho hdet hs).subtype _
  exact lt_of_lt_of_le (gaussRho_pos B s x₀)
    (hsum.le_tsum ⟨x₀, hx₀⟩ fun _ _ => (gaussRho_pos B s _).le)

-- =====================================================================
-- 4. AS18 Lemma 6 — Exact Coset-Averaging Theorem (Zero Smoothing!)
-- =====================================================================

/-- **AS18 Lemma 6 (Unconditional Fiber Mass)**:
For ANY full-rank `B`, ANY `s > 0`, ANY input coset `c`, and ANY target `z ∈ ℤ^d`,
the total Gaussian weight of pairs `(x, y) ∈ (2ℤ^d + c)²` averaging to `z` equals
`ρ_{s/√2}(z) · cosetMass(B, s/√2, c ⊕ parityCoset z)`. -/
theorem as18_lemma6_uncond {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (_hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) (z : Fin d → Int) :
    (∑' p : { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
              avgVec p.1.1 p.2.1 = z },
        gaussRho B s p.1.1.1 * gaussRho B s p.1.2.1) =
      gaussRho B (s / Real.sqrt 2) z * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset z)) := by
  unfold cosetMass
  rw [← tsum_mul_left, ← (cosetAvgFiberEquiv c z).tsum_eq]
  refine tsum_congr fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, havg⟩ => ?_
  let w := halfDiffVec x y
  change gaussRho B s x * gaussRho B s y =
    gaussRho B (s / Real.sqrt 2) z * gaussRho B (s / Real.sqrt 2) w
  have h1 : z + w = x := by rw [← havg]; exact avgVec_add_halfDiff hx hy
  have h2 : z - w = y := by rw [← havg]; exact avgVec_sub_halfDiff hx hy
  rw [← h1, ← h2]
  exact gaussRho_mul_parallelogram B hs z w

/-- **AS18 Lemma 6 (Exact Conditional Distribution on Output Coset `d_out`)**:
Dividing the fiber weight of `z ∈ 2ℤ^d + d_out` by the total weight of all `z' ∈ 2ℤ^d + d_out`,
the `cosetMass(B, s/√2, c ⊕ d_out)` factor cancels identically!
Hence, conditioned on `(X₁ + X₂)/2 ∈ 2ℤ^d + d_out`, the average `(X₁ + X₂)/2` has the
**EXACT** discrete Gaussian distribution `D_{2Λ + d_out, s/√2}` — for **every** `s > 0`! -/
theorem as18_lemma6_cond {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c d_out : Fin d → Bool) (z : { z : Fin d → Int // inCoset d_out z }) :
    let fiberW : { z : Fin d → Int // inCoset d_out z } → ℝ := fun z =>
      ∑' p : { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
                avgVec p.1.1 p.2.1 = z.1 },
        gaussRho B s p.1.1.1 * gaussRho B s p.1.2.1
    fiberW z / (∑' z' : { z' : Fin d → Int // inCoset d_out z' }, fiberW z') =
      gaussRho B (s / Real.sqrt 2) z.1 / cosetMass B (s / Real.sqrt 2) d_out := by
  intro fiberW
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hfw : ∀ z' : { z' : Fin d → Int // inCoset d_out z' },
      fiberW z' = gaussRho B (s / Real.sqrt 2) z'.1 *
        cosetMass B (s / Real.sqrt 2) (xorCoset c d_out) := fun z' => by
    have h := as18_lemma6_uncond hdet hs c z'.1
    have hz' : parityCoset z'.1 = d_out := z'.2
    rw [hz'] at h
    exact h
  have hsum : (∑' z' : { z' : Fin d → Int // inCoset d_out z' }, fiberW z') =
      cosetMass B (s / Real.sqrt 2) d_out * cosetMass B (s / Real.sqrt 2) (xorCoset c d_out) := by
    simp_rw [hfw]
    rw [tsum_mul_right]
    rfl
  rw [hfw z, hsum]
  have hpos := (cosetMass_pos hdet hs' (xorCoset c d_out)).ne'
  exact mul_div_mul_right _ _ hpos

-- =====================================================================
-- 5. Exact Nonzero-Difference Lower Bound on Any Coset (`Pr[Z₁ ≠ Z₂]`)
-- =====================================================================

/-- For any nonzero vector `v* ∈ ℤ^d` with `‖B v*‖² ≤ μ²`, shifting any `y ∈ 2ℤ^d + d` by `± 2 v*`
yields two distinct elements of `2ℤ^d + d` whose combined Gaussian weight is at least
`2 · exp(-4π μ² / s²) · ρ_s(y)`. -/
theorem gaussRho_shift_two_ge {d : Nat} (B : Matrix (Fin d) (Fin d) Int) {s μ : ℝ}
    (hs : 0 < s) (y v : Fin d → Int) (hv_norm : vecNormSq B v ≤ μ ^ 2) :
    2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) * gaussRho B s y ≤
      gaussRho B s (y + (2 : Int) • v) + gaussRho B s (y - (2 : Int) • v) := by
  have hpar := vecNormSq_parallelogram B y ((2 : Int) • v)
  have h2v : vecNormSq B ((2 : Int) • v) = 4 * vecNormSq B v := by
    unfold vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (∑ j : Fin d, (B i j : ℝ) * (((2 : Int) • v) j : ℝ)) =
        2 * (∑ j : Fin d, (B i j : ℝ) * (v j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.smul_apply]; ring
    rw [h]; ring
  -- AM-GM: exp(a) + exp(b) ≥ 2 * exp((a + b)/2)!
  have hamgm : ∀ a b : ℝ, 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := fun a b => by
    have hsq : 0 ≤ (Real.exp (a / 2) - Real.exp (b / 2)) ^ 2 := sq_nonneg _
    have h1 : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (a / 2) * Real.exp (b / 2) = Real.exp ((a + b) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  unfold gaussRho
  have hstep := hamgm (-Real.pi * vecNormSq B (y + (2 : Int) • v) / s ^ 2)
                      (-Real.pi * vecNormSq B (y - (2 : Int) • v) / s ^ 2)
  refine le_trans ?_ hstep
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have havg : (-Real.pi * vecNormSq B (y + (2 : Int) • v) / s ^ 2 +
      -Real.pi * vecNormSq B (y - (2 : Int) • v) / s ^ 2) / 2 =
      -4 * Real.pi * vecNormSq B v / s ^ 2 + -Real.pi * vecNormSq B y / s ^ 2 := by
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    field_simp [hs2]
    linarith [hpar, h2v]
  rw [havg]
  have hpi : 0 < Real.pi / s ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos hs)
  have hle : -4 * Real.pi * μ ^ 2 / s ^ 2 ≤ -4 * Real.pi * vecNormSq B v / s ^ 2 := by
    have ha : -4 * Real.pi * μ ^ 2 / s ^ 2 = -4 * (Real.pi / s ^ 2) * μ ^ 2 := by ring
    have hb : -4 * Real.pi * vecNormSq B v / s ^ 2 = -4 * (Real.pi / s ^ 2) * vecNormSq B v := by ring
    rw [ha, hb]; nlinarith
  linarith

/-- Maximum probability of any single point `y ∈ 2ℤ^d + c` under `D_{2Λ+c, s}` is at most
`1 / (1 + 2 exp(-4π μ² / s²))` whenever `Λ` has a nonzero vector `v*` with `‖B v*‖² ≤ μ²`. -/
theorem coset_point_prob_le {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s μ : ℝ} (hs : 0 < s) (c : Fin d → Bool) (y : { y : Fin d → Int // inCoset c y })
    (v : Fin d → Int) (hv_nz : v ≠ 0) (hv_norm : vecNormSq B v ≤ μ ^ 2) :
    gaussRho B s y.1 / cosetMass B s c ≤
      1 / (1 + 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2)) := by
  have hy_p : inCoset c (y.1 + (2 : Int) • v) := by
    unfold inCoset; rw [parityCoset_add, y.2]
    funext i; simp only [xorCoset, parityCoset, Pi.smul_apply, smul_eq_mul]
    have : (2 * v i) % 2 = 0 := Int.mul_emod_right 2 (v i)
    simp [this]
  have hy_m : inCoset c (y.1 - (2 : Int) • v) := by
    unfold inCoset; rw [parityCoset_sub, y.2]
    funext i; simp only [xorCoset, parityCoset, Pi.smul_apply, smul_eq_mul]
    have : (2 * v i) % 2 = 0 := Int.mul_emod_right 2 (v i)
    simp [this]
  let yp : { x : Fin d → Int // inCoset c x } := ⟨y.1 + (2 : Int) • v, hy_p⟩
  let ym : { x : Fin d → Int // inCoset c x } := ⟨y.1 - (2 : Int) • v, hy_m⟩
  have hne1 : y ≠ yp := by
    intro heq; apply hv_nz; funext i
    have hi := congrFun (congrArg Subtype.val heq) i
    simp only [yp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    omega
  have hne2 : y ≠ ym := by
    intro heq; apply hv_nz; funext i
    have hi := congrFun (congrArg Subtype.val heq) i
    simp only [ym, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    omega
  have hne3 : yp ≠ ym := by
    intro heq; apply hv_nz; funext i
    have hi := congrFun (congrArg Subtype.val heq) i
    simp only [yp, ym, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    omega
  have hsum : Summable (fun x : { x : Fin d → Int // inCoset c x } => gaussRho B s x.1) :=
    (summable_gaussRho hdet hs).subtype _
  have hfin : ∑ x ∈ ({y, yp, ym} : Finset { x : Fin d → Int // inCoset c x }), gaussRho B s x.1 ≤
      cosetMass B s c :=
    hsum.sum_le_tsum _ fun _ _ => (gaussRho_pos B s _).le
  have h3 : ∑ x ∈ ({y, yp, ym} : Finset { x : Fin d → Int // inCoset c x }), gaussRho B s x.1 =
      gaussRho B s y.1 + (gaussRho B s yp.1 + gaussRho B s ym.1) := by
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  have hsh := gaussRho_shift_two_ge B hs y.1 v hv_norm
  have hmass_ge : (1 + 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2)) * gaussRho B s y.1 ≤
      cosetMass B s c := by
    have : gaussRho B s y.1 + (gaussRho B s yp.1 + gaussRho B s ym.1) ≤ cosetMass B s c := by
      rwa [← h3]
    linarith
  have hden_pos : 0 < 1 + 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) := by positivity
  rw [div_le_div_iff₀ (cosetMass_pos hdet hs c) hden_pos]
  linarith

-- =====================================================================
-- 6. Coset Mass Product Inequality & Exact Single-Exponential Hit Bound
-- =====================================================================

theorem gaussRho_neg {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ) (x : Fin d → Int) :
    gaussRho B s (-x) = gaussRho B s x := by
  unfold gaussRho; rw [vecNormSq_neg]

theorem gaussRho_sq {d : Nat} (B : Matrix (Fin d) (Fin d) Int) {s : ℝ} (hs : 0 < s)
    (x : Fin d → Int) :
    gaussRho B s x * gaussRho B s x = gaussRho B (s / Real.sqrt 2) x := by
  unfold gaussRho
  rw [← Real.exp_add]
  congr 1
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  rw [div_pow, hsq2]
  field_simp [hs2]
  ring

theorem gaussRho_mul_parallelogram_add {d : Nat} (B : Matrix (Fin d) (Fin d) Int)
    {s : ℝ} (hs : 0 < s) (x y : Fin d → Int) :
    gaussRho B s x * gaussRho B s y =
      gaussRho B (Real.sqrt 2 * s) (x + y) * gaussRho B (Real.sqrt 2 * s) (x - y) := by
  have hs' : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs
  have h := gaussRho_mul_parallelogram B hs' x y
  have hdiv : Real.sqrt 2 * s / Real.sqrt 2 = s :=
    mul_div_cancel_left₀ s (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hdiv] at h
  exact h.symm

/-- Canonical integer representative `0` or `1` of a parity coset `c : Fin d → Bool`. -/
def cosetInt {d : Nat} (c : Fin d → Bool) : Fin d → Int :=
  fun i => if c i then 1 else 0

/-- Mass of the `4ℤ^d` subcoset `{2 u + cosetInt c | u ∈ 2ℤ^d + a}` at scale `√2 · s`. -/
noncomputable def subCosetMass {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ)
    (c a : Fin d → Bool) : ℝ :=
  ∑' u : { u : Fin d → Int // inCoset a u },
    gaussRho B (Real.sqrt 2 * s) ((2 : Int) • u.1 + cosetInt c)

theorem subCosetMass_nonneg {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ)
    (c a : Fin d → Bool) :
    0 ≤ subCosetMass B s c a :=
  tsum_nonneg fun _ => (gaussRho_pos _ _ _).le

theorem summable_subCoset {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c a : Fin d → Bool) :
    Summable (fun u : { u : Fin d → Int // inCoset a u } =>
      gaussRho B (Real.sqrt 2 * s) ((2 : Int) • u.1 + cosetInt c)) := by
  have hs' : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs
  have hinj : Function.Injective (fun u : { u : Fin d → Int // inCoset a u } =>
      (2 : Int) • u.1 + cosetInt c) := by
    intro u v h
    apply Subtype.ext; funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    omega
  exact (summable_gaussRho hdet hs').comp_injective hinj

/-- Symmetry of `4ℤ^d` subcoset masses: `subCosetMass B s c (a ⊕ c) = subCosetMass B s c a`,
via the negation involution `u ↦ -u - cosetInt c` (since `-(2u + c) = 2(-u - c) + c`). -/
theorem subCosetMass_xor_eq {d : Nat} (B : Matrix (Fin d) (Fin d) Int) (s : ℝ)
    (c a : Fin d → Bool) :
    subCosetMass B s c (xorCoset a c) = subCosetMass B s c a := by
  unfold subCosetMass
  let e : { u : Fin d → Int // inCoset a u } ≃ { u : Fin d → Int // inCoset (xorCoset a c) u } :=
    { toFun := fun u => ⟨-u.1 - cosetInt c, by
        unfold inCoset; funext i
        have hu := congrFun u.2 i
        simp only [parityCoset, xorCoset, cosetInt, Pi.sub_apply, Pi.neg_apply] at hu ⊢
        by_cases ha : a i = true <;> by_cases hc : c i = true <;> simp [ha, hc] at hu ⊢ <;> omega⟩
      invFun := fun v => ⟨-v.1 - cosetInt c, by
        unfold inCoset; funext i
        have hv := congrFun v.2 i
        simp only [parityCoset, xorCoset, cosetInt, Pi.sub_apply, Pi.neg_apply] at hv ⊢
        by_cases ha : a i = true <;> by_cases hc : c i = true <;> simp [ha, hc] at hv ⊢ <;> omega⟩
      left_inv := fun u => by apply Subtype.ext; funext i; simp
      right_inv := fun v => by apply Subtype.ext; funext i; simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun u => ?_
  have hneg : (2 : Int) • (-u.1 - cosetInt c) + cosetInt c = -((2 : Int) • u.1 + cosetInt c) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  change gaussRho B (Real.sqrt 2 * s) ((2 : Int) • (-u.1 - cosetInt c) + cosetInt c) = _
  rw [hneg, gaussRho_neg]

private theorem parity_sub_div2 (x y : Int) (c d_c : Bool)
    (hx : decide (x % 2 ≠ 0) = d_c) (hy : decide (y % 2 ≠ 0) = (c ^^ d_c)) :
    decide ((x - y - if c = true then 1 else 0) / 2 % 2 ≠ 0) =
      (decide ((x + y - if c = true then 1 else 0) / 2 % 2 ≠ 0) ^^ (c ^^ d_c)) := by
  cases c <;> cases d_c <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_true, Bool.xor_false,
    Bool.true_xor, Bool.false_xor, Bool.not_false, Bool.not_true, sub_zero,
    decide_eq_true_eq, decide_eq_false_iff_not, not_not] at hx hy ⊢
  · exact decide_eq_decide.mpr (by omega)
  · rw [Bool.eq_not_iff, ne_eq, decide_eq_decide]; omega
  · rw [Bool.eq_not_iff, ne_eq, decide_eq_decide]; omega
  · exact decide_eq_decide.mpr (by omega)

/-- Bijection `(2ℤ^d + d_c) × (2ℤ^d + (c ⊕ d_c)) ≃ Σ a : Fin d → Bool, (2ℤ^d + a) × (2ℤ^d + (a ⊕ c ⊕ d_c))`
induced by `(x, y) ↦ (u', v')` where `2 u' + cosetInt c = x + y` and `2 v' + cosetInt c = x - y`. -/
def subCosetProdEquiv {d : Nat} (c d_c : Fin d → Bool) :
    ({ x : Fin d → Int // inCoset d_c x } × { y : Fin d → Int // inCoset (xorCoset c d_c) y }) ≃
      Σ a : Fin d → Bool,
        ({ u : Fin d → Int // inCoset a u } × { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v }) where
  toFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
    let u : Fin d → Int := fun i => (x i + y i - cosetInt c i) / 2
    let v : Fin d → Int := fun i => (x i - y i - cosetInt c i) / 2
    let a : Fin d → Bool := parityCoset u
    have hv : inCoset (xorCoset a (xorCoset c d_c)) v := by
      unfold inCoset; funext i
      exact parity_sub_div2 (x i) (y i) (c i) (d_c i) (congrFun hx i) (congrFun hy i)
    ⟨a, ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩⟩
  invFun := fun ⟨a, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩ =>
    let x : Fin d → Int := fun i => u i + v i + cosetInt c i
    let y : Fin d → Int := fun i => u i - v i
    have hx : inCoset d_c x := by
      unfold inCoset; funext i
      have hui := congrFun hu i
      have hvi := congrFun hv i
      simp only [parityCoset, xorCoset, cosetInt, x] at hui hvi ⊢
      by_cases ha : a i = true <;> by_cases hc : c i = true <;> by_cases hd : d_c i = true <;>
        simp [ha, hc, hd] at hui hvi ⊢ <;> omega
    have hy : inCoset (xorCoset c d_c) y := by
      unfold inCoset; funext i
      have hui := congrFun hu i
      have hvi := congrFun hv i
      simp only [parityCoset, xorCoset, y] at hui hvi ⊢
      by_cases ha : a i = true <;> by_cases hc : c i = true <;> by_cases hd : d_c i = true <;>
        simp [ha, hc, hd] at hui hvi ⊢ <;> omega
    ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · have hxi := congrFun hx i; have hyi := congrFun hy i
      simp only [parityCoset, xorCoset, cosetInt] at hxi hyi ⊢
      by_cases hc : c i = true <;> by_cases hd : d_c i = true <;> simp [hc, hd] at hxi hyi ⊢ <;> omega
    · have hxi := congrFun hx i; have hyi := congrFun hy i
      simp only [parityCoset, xorCoset, cosetInt] at hxi hyi ⊢
      by_cases hc : c i = true <;> by_cases hd : d_c i = true <;> simp [hc, hd] at hxi hyi ⊢ <;> omega
  right_inv := fun ⟨a, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => by
    have hu_eq : (fun i => (u i + v i + cosetInt c i + (u i - v i) - cosetInt c i) / 2) = u := by
      funext i; omega
    have hv_eq : (fun i => (u i + v i + cosetInt c i - (u i - v i) - cosetInt c i) / 2) = v := by
      funext i; omega
    have ha_eq : parityCoset (fun i => (u i + v i + cosetInt c i + (u i - v i) - cosetInt c i) / 2) = a := by
      rw [hu_eq]; exact hu
    refine Sigma.ext ha_eq ?_
    subst ha_eq
    simp only [heq_eq_eq]
    apply Prod.ext <;> apply Subtype.ext <;> [exact hu_eq; exact hv_eq]

theorem cosetMass_mul_eq_sum_subCosetMass {d : Nat} {B : Matrix (Fin d) (Fin d) Int}
    (hdet : B.det ≠ 0) {s : ℝ} (hs : 0 < s) (c d_c : Fin d → Bool) :
    cosetMass B s d_c * cosetMass B s (xorCoset c d_c) =
      ∑ a : Fin d → Bool,
        subCosetMass B s c a * subCosetMass B s c (xorCoset a (xorCoset c d_c)) := by
  have hsum1 : Summable (fun x : { x : Fin d → Int // inCoset d_c x } => gaussRho B s x.1) :=
    (summable_gaussRho hdet hs).subtype _
  have hsum2 : Summable (fun y : { y : Fin d → Int // inCoset (xorCoset c d_c) y } => gaussRho B s y.1) :=
    (summable_gaussRho hdet hs).subtype _
  unfold cosetMass
  rw [hsum1.tsum_mul_tsum hsum2 (hsum1.mul_of_nonneg hsum2 (fun _ => (gaussRho_pos _ _ _).le) (fun _ => (gaussRho_pos _ _ _).le))]
  rw [← (subCosetProdEquiv c d_c).symm.tsum_eq]
  have hterm : ∀ p : Σ a : Fin d → Bool,
      { u : Fin d → Int // inCoset a u } × { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v },
      gaussRho B s ((subCosetProdEquiv c d_c).symm p).1.1 *
        gaussRho B s ((subCosetProdEquiv c d_c).symm p).2.1 =
      gaussRho B (Real.sqrt 2 * s) ((2 : Int) • p.2.1.1 + cosetInt c) *
        gaussRho B (Real.sqrt 2 * s) ((2 : Int) • p.2.2.1 + cosetInt c) := by
    rintro ⟨a, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    rw [gaussRho_mul_parallelogram_add B hs]
    congr 2
    · funext i; simp only [subCosetProdEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · funext i; simp only [subCosetProdEquiv, Equiv.coe_fn_symm_mk, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm]
  have hsum_fiber : ∀ a : Fin d → Bool,
      Summable (fun uv : { u : Fin d → Int // inCoset a u } ×
          { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v } =>
        gaussRho B (Real.sqrt 2 * s) ((2 : Int) • uv.1.1 + cosetInt c) *
          gaussRho B (Real.sqrt 2 * s) ((2 : Int) • uv.2.1 + cosetInt c)) := fun a =>
    (summable_subCoset hdet hs c a).mul_of_nonneg
      (summable_subCoset hdet hs c (xorCoset a (xorCoset c d_c)))
      (fun _ => (gaussRho_pos _ _ _).le) (fun _ => (gaussRho_pos _ _ _).le)
  have hsum_sig : Summable (fun p : Σ a : Fin d → Bool,
      { u : Fin d → Int // inCoset a u } × { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v } =>
      gaussRho B (Real.sqrt 2 * s) ((2 : Int) • p.2.1.1 + cosetInt c) *
        gaussRho B (Real.sqrt 2 * s) ((2 : Int) • p.2.2.1 + cosetInt c)) := by
    rw [summable_sigma_of_nonneg (fun _ => mul_nonneg (gaussRho_pos _ _ _).le (gaussRho_pos _ _ _).le)]
    exact ⟨hsum_fiber, Summable.of_finite⟩
  rw [hsum_sig.tsum_sigma' hsum_fiber, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold subCosetMass
  exact ((summable_subCoset hdet hs c a).tsum_mul_tsum
    (summable_subCoset hdet hs c (xorCoset a (xorCoset c d_c))) (hsum_fiber a)).symm

/-- **Coset Mass Product Inequality** (pure elementary proof via AM-GM, zero Fourier analysis!):
For ANY full-rank `B`, ANY `s > 0`, and ANY cosets `c, d_c : Fin d → Bool`,
`cosetMass B s d_c * cosetMass B s (c ⊕ d_c) ≤ cosetMass B s 0 * cosetMass B s c`. -/
theorem cosetMass_mul_le {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c d_c : Fin d → Bool) :
    cosetMass B s d_c * cosetMass B s (xorCoset c d_c) ≤
      cosetMass B s (fun _ => false) * cosetMass B s c := by
  have hc0 : xorCoset c (fun _ => false) = c := by
    funext i; simp [xorCoset]
  rw [cosetMass_mul_eq_sum_subCosetMass hdet hs c d_c]
  have hrhs := cosetMass_mul_eq_sum_subCosetMass hdet hs c (fun _ => false)
  rw [hc0] at hrhs
  rw [hrhs]
  -- On the RHS, subCosetMass(a ⊕ c) = subCosetMass(a), so RHS = ∑ a, f(a)^2!
  have hrhs_sq : (∑ a : Fin d → Bool, subCosetMass B s c a * subCosetMass B s c (xorCoset a c)) =
      ∑ a : Fin d → Bool, (subCosetMass B s c a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [subCosetMass_xor_eq, sq]
  rw [hrhs_sq]
  -- On the LHS, subCosetMass(a ⊕ (c ⊕ d_c)) = subCosetMass((a ⊕ d_c) ⊕ c) = subCosetMass(a ⊕ d_c)!
  have hlhs_eq : (∑ a : Fin d → Bool,
        subCosetMass B s c a * subCosetMass B s c (xorCoset a (xorCoset c d_c))) =
      ∑ a : Fin d → Bool, subCosetMass B s c a * subCosetMass B s c (xorCoset a d_c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hx : xorCoset a (xorCoset c d_c) = xorCoset (xorCoset a d_c) c := by
      funext i; simp only [xorCoset]; cases a i <;> cases c i <;> cases d_c i <;> rfl
    rw [hx, subCosetMass_xor_eq]
  rw [hlhs_eq]
  -- AM-GM: f(a) * f(a ⊕ d_c) ≤ (f(a)^2 + f(a ⊕ d_c)^2) / 2
  have hamgm : ∀ a : Fin d → Bool,
      subCosetMass B s c a * subCosetMass B s c (xorCoset a d_c) ≤
        ((subCosetMass B s c a) ^ 2 + (subCosetMass B s c (xorCoset a d_c)) ^ 2) / 2 := fun a => by
    nlinarith [sq_nonneg (subCosetMass B s c a - subCosetMass B s c (xorCoset a d_c))]
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hamgm a
  have hbij : ∑ a : Fin d → Bool, (subCosetMass B s c (xorCoset a d_c)) ^ 2 =
      ∑ a : Fin d → Bool, (subCosetMass B s c a) ^ 2 := by
    refine Fintype.sum_equiv
      { toFun := fun a => xorCoset a d_c
        invFun := fun a => xorCoset a d_c
        left_inv := fun a => by funext i; simp only [xorCoset]; cases a i <;> cases d_c i <;> rfl
        right_inv := fun a => by funext i; simp only [xorCoset]; cases a i <;> cases d_c i <;> rfl }
      _ _ fun _ => rfl
  have hsplit : ∑ a : Fin d → Bool,
      ((subCosetMass B s c a) ^ 2 + (subCosetMass B s c (xorCoset a d_c)) ^ 2) / 2 =
      ∑ a : Fin d → Bool, (subCosetMass B s c a) ^ 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hbij]
    ring
  linarith

/-- Exact decomposition of `cosetMass(B, s, c)²` over output cosets `d_out : Fin d → Bool`:
`cosetMass B s c ^ 2 = ∑ d_out, cosetMass B (s/√2) d_out * cosetMass B (s/√2) (c ⊕ d_out)`. -/
theorem cosetMass_sq_eq_sum {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) :
    cosetMass B s c ^ 2 =
      ∑ d_out : Fin d → Bool,
        cosetMass B (s / Real.sqrt 2) d_out * cosetMass B (s / Real.sqrt 2) (xorCoset c d_out) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hsum_c : Summable (fun x : { x : Fin d → Int // inCoset c x } => gaussRho B s x.1) :=
    (summable_gaussRho hdet hs).subtype _
  have hsum_prod : Summable (fun p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } =>
      gaussRho B s p.1.1 * gaussRho B s p.2.1) :=
    hsum_c.mul_of_nonneg hsum_c (fun _ => (gaussRho_pos _ _ _).le) (fun _ => (gaussRho_pos _ _ _).le)
  rw [sq]
  unfold cosetMass
  rw [hsum_c.tsum_mul_tsum hsum_c hsum_prod]
  -- Partition (2ℤ^d + c)² by z = avgVec x y ∈ ℤ^d
  let e1 : ({ x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y }) ≃
      Σ z : Fin d → Int, { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
        avgVec p.1.1 p.2.1 = z } :=
    (Equiv.sigmaFiberEquiv (fun p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } =>
      avgVec p.1.1 p.2.1)).symm
  rw [← e1.symm.tsum_eq]
  simp only [e1, Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply]
  have hsum_sig : Summable (fun q : Σ z : Fin d → Int,
      { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } // avgVec p.1.1 p.2.1 = z } =>
      gaussRho B s q.2.1.1.1 * gaussRho B s q.2.1.2.1) :=
    (e1.symm.summable_iff).mpr hsum_prod
  have hsum_fib : ∀ z : Fin d → Int, Summable (fun p :
      { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } // avgVec p.1.1 p.2.1 = z } =>
      gaussRho B s p.1.1.1 * gaussRho B s p.1.2.1) := fun z =>
    hsum_prod.subtype _
  rw [hsum_sig.tsum_sigma' hsum_fib]
  simp_rw [as18_lemma6_uncond hdet hs c]
  -- Partition z : Fin d → Int by d_out = parityCoset z
  let e2 : (Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z }) ≃ (Fin d → Int) :=
    { toFun := fun q => q.2.1
      invFun := fun z => ⟨parityCoset z, ⟨z, rfl⟩⟩
      left_inv := fun ⟨d_out, ⟨z, hz⟩⟩ => by
        cases hz; rfl
      right_inv := fun _ => rfl }
  rw [← e2.tsum_eq]
  have hsum_z : Summable (fun z : Fin d → Int =>
      gaussRho B (s / Real.sqrt 2) z * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset z))) := by
    have hM : ∃ M : ℝ, ∀ d_out : Fin d → Bool, cosetMass B (s / Real.sqrt 2) (xorCoset c d_out) ≤ M := by
      refine ⟨∑ d_out : Fin d → Bool, cosetMass B (s / Real.sqrt 2) (xorCoset c d_out), fun d_out => ?_⟩
      exact Finset.single_le_sum (fun _ _ => (cosetMass_pos hdet hs' _).le) (Finset.mem_univ d_out)
    obtain ⟨M, hM⟩ := hM
    exact ((summable_gaussRho hdet hs').mul_right M).of_nonneg_of_le
      (fun z => mul_nonneg (gaussRho_pos _ _ _).le (cosetMass_pos hdet hs' _).le)
      (fun z => mul_le_mul_of_nonneg_left (hM (parityCoset z)) (gaussRho_pos _ _ _).le)
  have hsum_sig2 : Summable (fun q : Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z } =>
      gaussRho B (s / Real.sqrt 2) q.2.1 * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset q.2.1))) :=
    (e2.summable_iff).mpr hsum_z
  have hsum_fib2 : ∀ d_out : Fin d → Bool,
      Summable (fun z : { z : Fin d → Int // inCoset d_out z } =>
        gaussRho B (s / Real.sqrt 2) z.1 * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset z.1))) :=
    fun d_out => hsum_z.subtype _
  change (∑' q : Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z },
      gaussRho B (s / Real.sqrt 2) q.2.1 * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset q.2.1))) = _
  rw [hsum_sig2.tsum_sigma' hsum_fib2, tsum_fintype]
  refine Finset.sum_congr rfl fun d_out _ => ?_
  have hrew : ∀ z : { z : Fin d → Int // inCoset d_out z },
      gaussRho B (s / Real.sqrt 2) z.1 * cosetMass B (s / Real.sqrt 2) (xorCoset c (parityCoset z.1)) =
      gaussRho B (s / Real.sqrt 2) z.1 * cosetMass B (s / Real.sqrt 2) (xorCoset c d_out) := fun z => by
    rw [z.2]
  simp_rw [hrew]
  rw [tsum_mul_right]
  rfl

/-- **Universal Coset Collision Probability Lower Bound**:
For ANY full-rank `B`, ANY `s > 0`, and ANY coset `c : Fin d → Bool`,
`Pr_{X, Y ~ D_{2Λ+c, s}}[X = Y] = cosetMass(s/√2, c) / cosetMass(s, c)² ≥ 1 / (2^d · cosetMass(s/√2, 0))`! -/
theorem coset_collision_prob_ge {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) :
    1 / ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false)) ≤
      cosetMass B (s / Real.sqrt 2) c / cosetMass B s c ^ 2 := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hsq : cosetMass B s c ^ 2 ≤
      (2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false) * cosetMass B (s / Real.sqrt 2) c := by
    rw [cosetMass_sq_eq_sum hdet hs c]
    calc ∑ d_out : Fin d → Bool,
          cosetMass B (s / Real.sqrt 2) d_out * cosetMass B (s / Real.sqrt 2) (xorCoset c d_out)
        ≤ ∑ _d_out : Fin d → Bool,
          cosetMass B (s / Real.sqrt 2) (fun _ => false) * cosetMass B (s / Real.sqrt 2) c :=
            Finset.sum_le_sum fun d_out _ => cosetMass_mul_le hdet hs' c d_out
      _ = (Fintype.card (Fin d → Bool) : ℝ) *
          (cosetMass B (s / Real.sqrt 2) (fun _ => false) * cosetMass B (s / Real.sqrt 2) c) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false) * cosetMass B (s / Real.sqrt 2) c := by
            simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            push_cast; ring
  have hpos1 : 0 < (2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false) :=
    mul_pos (by positivity) (cosetMass_pos hdet hs' _)
  have hpos2 : 0 < cosetMass B s c ^ 2 := sq_pos_of_pos (cosetMass_pos hdet hs c)
  rw [div_le_div_iff₀ hpos1 hpos2]
  linarith

/-- **Exact Single-Exponential SVP Hit-Probability Bound**:
For ANY full-rank `B`, ANY `s > 0`, ANY coset `c : Fin d → Bool`, and ANY vector `v ∈ ℤ^d` with
`vecNormSq B v ≤ μ²`, two independent samples `X, Y ~ D_{2Λ+c, s}` satisfy
`Pr[X - Y = ±2 v] ≥ 2 exp(-4π μ² / s²) / (2^d · cosetMass(s/√2, 0))`! -/
theorem coset_diff_hit_prob_ge {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s μ : ℝ} (hs : 0 < s) (c : Fin d → Bool) (v : Fin d → Int) (hv_norm : vecNormSq B v ≤ μ ^ 2) :
    2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
        ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false)) ≤
      ∑' y : { y : Fin d → Int // inCoset c y },
        (gaussRho B s y.1 / cosetMass B s c) *
          ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hcm_pos : 0 < cosetMass B s c := cosetMass_pos hdet hs c
  let K : ℝ := 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  -- Lower bound each term by K * gaussRho(s/√2, y) / cosetMass(s, c)^2
  have hpt : ∀ y : { y : Fin d → Int // inCoset c y },
      K / cosetMass B s c ^ 2 * gaussRho B (s / Real.sqrt 2) y.1 ≤
        (gaussRho B s y.1 / cosetMass B s c) *
          ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c) := by
    intro y
    have hsh := gaussRho_shift_two_ge B hs y.1 v hv_norm
    have hsq := gaussRho_sq B hs y.1
    have hmul : K * (gaussRho B s y.1 * gaussRho B s y.1) ≤
        gaussRho B s y.1 * (gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) := by
      have : K * (gaussRho B s y.1 * gaussRho B s y.1) = gaussRho B s y.1 * (K * gaussRho B s y.1) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsh (gaussRho_pos _ _ _).le
    rw [hsq] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (cosetMass B s c))
    calc K / cosetMass B s c ^ 2 * gaussRho B (s / Real.sqrt 2) y.1
        = K * gaussRho B (s / Real.sqrt 2) y.1 / cosetMass B s c ^ 2 := by ring
      _ ≤ gaussRho B s y.1 * (gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) /
            cosetMass B s c ^ 2 := hdiv
      _ = (gaussRho B s y.1 / cosetMass B s c) *
            ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c) := by ring
  have hsum_lhs : Summable (fun y : { y : Fin d → Int // inCoset c y } =>
      K / cosetMass B s c ^ 2 * gaussRho B (s / Real.sqrt 2) y.1) :=
    ((summable_gaussRho hdet hs').subtype _).mul_left _
  have hsum_rhs : Summable (fun y : { y : Fin d → Int // inCoset c y } =>
      (gaussRho B s y.1 / cosetMass B s c) *
        ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c)) := by
    -- Bounded by (gaussRho B s y.1 / cosetMass B s c) * (2 / cosetMass B s c) since gaussRho ≤ 1
    refine (((summable_gaussRho hdet hs).subtype _).mul_right (2 / cosetMass B s c ^ 2)).of_nonneg_of_le
      (fun y => mul_nonneg (div_nonneg (gaussRho_pos _ _ _).le hcm_pos.le)
        (div_nonneg (add_nonneg (gaussRho_pos _ _ _).le (gaussRho_pos _ _ _).le) hcm_pos.le))
      (fun y => ?_)
    have hle1 : ∀ w, gaussRho B s w ≤ 1 := fun w => by
      unfold gaussRho; rw [Real.exp_le_one_iff]
      have : 0 ≤ vecNormSq B w := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ Real.pi * vecNormSq B w / s ^ 2 := by positivity
      have heq : -Real.pi * vecNormSq B w / s ^ 2 = -(Real.pi * vecNormSq B w / s ^ 2) := by ring
      linarith
    have h2 : gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v) ≤ 2 := by
      linarith [hle1 (y.1 + (2 : Int) • v), hle1 (y.1 - (2 : Int) • v)]
    have hmul := mul_le_mul_of_nonneg_left h2 (gaussRho_pos B s y.1).le
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (cosetMass B s c))
    calc (gaussRho B s y.1 / cosetMass B s c) *
          ((gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) / cosetMass B s c)
        = gaussRho B s y.1 * (gaussRho B s (y.1 + (2 : Int) • v) + gaussRho B s (y.1 - (2 : Int) • v)) /
            cosetMass B s c ^ 2 := by ring
      _ ≤ gaussRho B s y.1 * 2 / cosetMass B s c ^ 2 := hdiv
      _ = gaussRho B s y.1 * (2 / cosetMass B s c ^ 2) := by ring
  have htsum_le := Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs
  rw [tsum_mul_left] at htsum_le
  have hcoll := coset_collision_prob_ge hdet hs c
  have hcomb : K / ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false)) ≤
      K / cosetMass B s c ^ 2 * cosetMass B (s / Real.sqrt 2) c := by
    calc K / ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false))
        = K * (1 / ((2 : ℝ) ^ d * cosetMass B (s / Real.sqrt 2) (fun _ => false))) := by ring
      _ ≤ K * (cosetMass B (s / Real.sqrt 2) c / cosetMass B s c ^ 2) :=
            mul_le_mul_of_nonneg_left hcoll hK_nn
      _ = K / cosetMass B s c ^ 2 * cosetMass B (s / Real.sqrt 2) c := by ring
  exact hcomb.trans htsum_le

end HermiteSVP.AS18
