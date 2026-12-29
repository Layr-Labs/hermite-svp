import Submission.AS18OracleProb

/-!
# Real-Matrix Bridge for AS18 Discrete Gaussian & Exact SVP Hit Probability (`AS18RealBridge`)

Lifts the core AS18 theorems (`as18_lemma6_uncond`, `coset_diff_hit_prob_ge`,
`banaszczyk_tail_bound`, `as18_exact_svp_hit_prob`, `klein_l1_le`, `as18_klein_l1_le`)
from integer matrices `B : Matrix (Fin d) (Fin d) Int` to arbitrary full-rank real
matrices `R : Matrix (Fin d) (Fin d) ℝ` (so they apply directly to the upper-triangular
Gram–Schmidt matrix of a projected sublattice `π_{pos}(B_{[pos, pos+m')})`), without
rebuilding any existing `.olean` cache.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace HermiteSVP.AS18

open scoped BigOperators Matrix ENNReal
open Real

-- =====================================================================
-- 1. Real-Matrix Lattice Squared Norm & Gaussian Weight `ρ_s`
-- =====================================================================

/-- Squared Euclidean norm `‖R x‖²` for a real matrix `R : Matrix (Fin d) (Fin d) ℝ`. -/
def vecNormSqR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → Int) : ℝ :=
  ∑ i : Fin d, (∑ j : Fin d, R i j * (x j : ℝ)) ^ 2

theorem vecNormSqR_nonneg {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → Int) :
    0 ≤ vecNormSqR R x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSqR_neg {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → Int) :
    vecNormSqR R (-x) = vecNormSqR R x := by
  unfold vecNormSqR
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∑ j : Fin d, R i j * ((-x) j : ℝ)) = -(∑ j : Fin d, R i j * (x j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.neg_apply]
  rw [h, neg_sq]

theorem vecNormSqR_parallelogram {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (z w : Fin d → Int) :
    vecNormSqR R (z + w) + vecNormSqR R (z - w) = 2 * vecNormSqR R z + 2 * vecNormSqR R w := by
  unfold vecNormSqR
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hadd : (∑ j : Fin d, R i j * ((z + w) j : ℝ)) =
      (∑ j : Fin d, R i j * (z j : ℝ)) + (∑ j : Fin d, R i j * (w j : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.add_apply, mul_add]
  have hsub : (∑ j : Fin d, R i j * ((z - w) j : ℝ)) =
      (∑ j : Fin d, R i j * (z j : ℝ)) - (∑ j : Fin d, R i j * (w j : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.sub_apply, mul_sub]
  rw [hadd, hsub]; ring

/-- Gaussian weight `ρ_s(R x) = exp(-π ‖R x‖² / s²)`. -/
noncomputable def gaussRhoR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → Int) : ℝ :=
  Real.exp (-Real.pi * vecNormSqR R x / s ^ 2)

theorem gaussRhoR_pos {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → Int) :
    0 < gaussRhoR R s x := Real.exp_pos _

theorem gaussRhoR_neg {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → Int) :
    gaussRhoR R s (-x) = gaussRhoR R s x := by
  unfold gaussRhoR; rw [vecNormSqR_neg]

theorem gaussRhoR_sq {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 < s) (x : Fin d → Int) :
    gaussRhoR R s x * gaussRhoR R s x = gaussRhoR R (s / Real.sqrt 2) x := by
  unfold gaussRhoR
  rw [← Real.exp_add]
  congr 1
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]
  field_simp [hs.ne']; ring

theorem gaussRhoR_mul_parallelogram {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 < s)
    (z w : Fin d → Int) :
    gaussRhoR R s (z + w) * gaussRhoR R s (z - w) =
      gaussRhoR R (s / Real.sqrt 2) z * gaussRhoR R (s / Real.sqrt 2) w := by
  unfold gaussRhoR
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hpar := vecNormSqR_parallelogram R z w
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]
  field_simp [hs.ne']; linarith

theorem gaussRhoR_mul_parallelogram_add {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 < s)
    (z w : Fin d → Int) :
    gaussRhoR R s z * gaussRhoR R s w =
      gaussRhoR R (Real.sqrt 2 * s) (z + w) * gaussRhoR R (Real.sqrt 2 * s) (z - w) := by
  have hs2 : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs
  have h := gaussRhoR_mul_parallelogram R hs2 z w
  have heq : Real.sqrt 2 * s / Real.sqrt 2 = s :=
    mul_div_cancel_left₀ s (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [heq] at h; exact h.symm

theorem gaussRhoR_shift_two_ge {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) {s μ : ℝ} (hs : 0 < s)
    (y v : Fin d → Int) (hv : vecNormSqR R v ≤ μ ^ 2) :
    2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) * gaussRhoR R s y ≤
      gaussRhoR R s (y + (2 : Int) • v) + gaussRhoR R s (y - (2 : Int) • v) := by
  have hpar := vecNormSqR_parallelogram R y ((2 : Int) • v)
  have h2v : vecNormSqR R ((2 : Int) • v) = 4 * vecNormSqR R v := by
    unfold vecNormSqR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (∑ j : Fin d, R i j * (((2 : Int) • v) j : ℝ)) =
        2 * (∑ j : Fin d, R i j * (v j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.smul_apply]; ring
    rw [h]; ring
  have hprod : gaussRhoR R s (y + (2 : Int) • v) * gaussRhoR R s (y - (2 : Int) • v) =
      gaussRhoR R s y ^ 2 * Real.exp (-8 * Real.pi * vecNormSqR R v / s ^ 2) := by
    unfold gaussRhoR
    rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [h2v] at hpar; field_simp [hs.ne']; linarith
  have hge_prod : (Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) * gaussRhoR R s y) ^ 2 ≤
      gaussRhoR R s (y + (2 : Int) • v) * gaussRhoR R s (y - (2 : Int) • v) := by
    rw [hprod, mul_pow, mul_comm (gaussRhoR R s y ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : -4 * Real.pi * μ ^ 2 / s ^ 2 + -4 * Real.pi * μ ^ 2 / s ^ 2 =
        -8 * Real.pi * μ ^ 2 / s ^ 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg s)
  have ha := (gaussRhoR_pos R s (y + (2 : Int) • v)).le
  have hb := (gaussRhoR_pos R s (y - (2 : Int) • v)).le
  have hsq : (2 * (Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) * gaussRhoR R s y)) ^ 2 ≤
      (gaussRhoR R s (y + (2 : Int) • v) + gaussRhoR R s (y - (2 : Int) • v)) ^ 2 := by
    nlinarith [sq_nonneg (gaussRhoR R s (y + (2 : Int) • v) - gaussRhoR R s (y - (2 : Int) • v))]
  nlinarith [Real.exp_pos (-4 * Real.pi * μ ^ 2 / s ^ 2), gaussRhoR_pos R s y]

-- =====================================================================
-- 2. Scaled Real Gram Matrix `Rᵀ R / s²` & `IsSymPosDef`
-- =====================================================================

noncomputable def gramMatrixScaledR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (∑ k : Fin d, R k i * R k j) / s ^ 2

theorem qForm_gramMatrixScaledR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → ℝ) :
    qForm (gramMatrixScaledR R s) x = (∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2) / s ^ 2 := by
  unfold qForm gramMatrixScaledR
  simp only [Matrix.of_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, x i * ((∑ k : Fin d, R k i * R k j) / s ^ 2) * x j) =
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (R k i * x i) * (R k j * x j)) / s ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  congr 1
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (R k i * x i) * (R k j * x j)
      = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, (R k i * x i) * (R k j * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, (R k i * x i) * (R k j * x j) := Finset.sum_comm
    _ = ∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem isSymPosDef_gramMatrixScaledR {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ}
    (hdet : R.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    IsSymPosDef (gramMatrixScaledR R s) := by
  refine ⟨fun i j => ?_, ?_⟩
  · unfold gramMatrixScaledR; simp only [Matrix.of_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  · let Rinv : Matrix (Fin d) (Fin d) ℝ := (1 / R.det) • R.adjugate
    have hmul : Rinv * R = 1 := by
      simp only [Rinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      rw [one_div_mul_cancel hdet, one_smul]
    let M : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, (Rinv i j) ^ 2
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (Rinv i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    refine ⟨1 / (M * s ^ 2), by positivity, fun x => ?_⟩
    rw [qForm_gramMatrixScaledR]
    have hsum_le : ∑ i : Fin d, (x i) ^ 2 ≤ M * ∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2 := by
      have hrec : ∀ i : Fin d, x i = ∑ k : Fin d, Rinv i k * (∑ j : Fin d, R k j * x j) := fun i => by
        have h : (Rinv * R).mulVec x = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x := by rw [hmul]
        rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
        exact (congrFun h i).symm
      have hcs : ∀ i : Fin d, (x i) ^ 2 ≤
          (∑ k : Fin d, (Rinv i k) ^ 2) * (∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2) := fun i => by
        rw [hrec i]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Rinv i k) (fun k => ∑ j : Fin d, R k j * x j)
      calc ∑ i : Fin d, (x i) ^ 2
          ≤ ∑ i : Fin d, (∑ k : Fin d, (Rinv i k) ^ 2) * (∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2) :=
              Finset.sum_le_sum fun i _ => hcs i
        _ = (∑ i : Fin d, ∑ k : Fin d, (Rinv i k) ^ 2) * (∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ M * ∑ k : Fin d, (∑ j : Fin d, R k j * x j) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              dsimp only [M]; linarith
    have hpos_ms : 0 < M * s ^ 2 := mul_pos hM_pos (sq_pos_of_pos hs)
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos_ms (sq_pos_of_pos hs)]
    nlinarith [sq_pos_of_pos hs]

theorem summable_gaussRhoR {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) : Summable (gaussRhoR R s) := by
  have hspd := isSymPosDef_gramMatrixScaledR hdet hs
  exact (summable_exp_neg_pi_qForm_shift hspd (fun _ => 0)).congr fun x => by
    have hq := qForm_gramMatrixScaledR R s (fun j => (x j : ℝ))
    have h0 : (fun i : Fin d => (x i : ℝ) - 0) = (fun j => (x j : ℝ)) := by funext i; ring
    rw [h0, hq]; unfold gaussRhoR vecNormSqR; congr 1; ring

-- =====================================================================
-- 3. Coset Mass, AS18 Lemma 6, Sub-Coset Inequality & Hit Prob (Real `R`)
-- =====================================================================

noncomputable def cosetMassR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (c : Fin d → Bool) : ℝ :=
  ∑' x : { x : Fin d → Int // inCoset c x }, gaussRhoR R s x.1

theorem cosetMassR_pos {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) : 0 < cosetMassR R s c := by
  unfold cosetMassR
  let x0 : { x : Fin d → Int // inCoset c x } := ⟨fun i => if c i then 1 else 0, by
    funext i; unfold parityCoset; cases hc : c i <;> simp [hc]⟩
  exact lt_of_lt_of_le (gaussRhoR_pos R s x0.1)
    (((summable_gaussRhoR hdet hs).subtype _).le_tsum x0 fun _ _ => (gaussRhoR_pos _ _ _).le)

theorem as18_lemma6_uncond_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (_hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) (z : Fin d → Int) :
    (∑' p : { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
              avgVec p.1.1 p.2.1 = z },
        gaussRhoR R s p.1.1.1 * gaussRhoR R s p.1.2.1) =
      gaussRhoR R (s / Real.sqrt 2) z * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset z)) := by
  unfold cosetMassR
  rw [← tsum_mul_left, ← (cosetAvgFiberEquiv c z).tsum_eq]
  refine tsum_congr fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, havg⟩ => ?_
  let w := halfDiffVec x y
  change gaussRhoR R s x * gaussRhoR R s y =
    gaussRhoR R (s / Real.sqrt 2) z * gaussRhoR R (s / Real.sqrt 2) w
  have h1 : z + w = x := by rw [← havg]; exact avgVec_add_halfDiff hx hy
  have h2 : z - w = y := by rw [← havg]; exact avgVec_sub_halfDiff hx hy
  rw [← h1, ← h2]
  exact gaussRhoR_mul_parallelogram R hs z w

private noncomputable def subCosetMassR {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (c a : Fin d → Bool) : ℝ :=
  ∑' u : { u : Fin d → Int // inCoset a u },
    gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • u.1 + cosetInt c)

private theorem summable_subCosetR {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c a : Fin d → Bool) :
    Summable (fun u : { u : Fin d → Int // inCoset a u } =>
      gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • u.1 + cosetInt c)) := by
  have hs2 : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs
  let f : { u : Fin d → Int // inCoset a u } → (Fin d → Int) :=
    fun u => (2 : Int) • u.1 + cosetInt c
  have hf_inj : Function.Injective f := fun u1 u2 h => by
    apply Subtype.ext; funext i
    have hi := congrFun h i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    omega
  exact (summable_gaussRhoR hdet hs2).comp_injective hf_inj

private theorem subCosetMassR_xor_eq {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (c a : Fin d → Bool) :
    subCosetMassR R s c (xorCoset a c) = subCosetMassR R s c a := by
  unfold subCosetMassR
  have hmod : ∀ (z : ℤ) (b1 b2 : Bool), decide (z % 2 ≠ 0) = b2 →
      decide ((-z - if b1 = true then 1 else 0) % 2 ≠ 0) = (b2 ^^ b1) := by
    intro z b1 b2 h
    cases b1 <;> cases b2 <;> simp at h ⊢ <;> omega
  let e : { u : Fin d → Int // inCoset a u } ≃ { u : Fin d → Int // inCoset (xorCoset a c) u } :=
    { toFun := fun u => ⟨-u.1 - cosetInt c, by
        funext i
        have hu := congrFun u.2 i
        simp only [parityCoset, xorCoset, cosetInt, Pi.sub_apply, Pi.neg_apply] at hu ⊢
        exact hmod (u.1 i) (c i) (a i) hu⟩
      invFun := fun u => ⟨-u.1 - cosetInt c, by
        funext i
        have hu := congrFun u.2 i
        simp only [parityCoset, xorCoset, cosetInt, Pi.sub_apply, Pi.neg_apply] at hu ⊢
        exact (hmod (u.1 i) (c i) (a i ^^ c i) hu).trans (by cases a i <;> cases c i <;> rfl)⟩
      left_inv := fun u => by apply Subtype.ext; funext i; simp
      right_inv := fun u => by apply Subtype.ext; funext i; simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun u => ?_
  have hneg : (2 : Int) • (e u).1 + cosetInt c = -((2 : Int) • u.1 + cosetInt c) := by
    funext i; simp only [e, Equiv.coe_fn_mk, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hneg, gaussRhoR_neg]

private theorem cosetMassR_mul_eq_sum_subCosetMassR {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ}
    (hdet : R.det ≠ 0) {s : ℝ} (hs : 0 < s) (c d_c : Fin d → Bool) :
    cosetMassR R s d_c * cosetMassR R s (xorCoset c d_c) =
      ∑ a : Fin d → Bool,
        subCosetMassR R s c a * subCosetMassR R s c (xorCoset a (xorCoset c d_c)) := by
  have hsum1 : Summable (fun x : { x : Fin d → Int // inCoset d_c x } => gaussRhoR R s x.1) :=
    (summable_gaussRhoR hdet hs).subtype _
  have hsum2 : Summable (fun y : { y : Fin d → Int // inCoset (xorCoset c d_c) y } => gaussRhoR R s y.1) :=
    (summable_gaussRhoR hdet hs).subtype _
  unfold cosetMassR
  rw [hsum1.tsum_mul_tsum hsum2 (hsum1.mul_of_nonneg hsum2 (fun _ => (gaussRhoR_pos _ _ _).le) (fun _ => (gaussRhoR_pos _ _ _).le))]
  rw [← (subCosetProdEquiv c d_c).symm.tsum_eq]
  have hterm : ∀ p : Σ a : Fin d → Bool,
      { u : Fin d → Int // inCoset a u } × { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v },
      gaussRhoR R s ((subCosetProdEquiv c d_c).symm p).1.1 *
        gaussRhoR R s ((subCosetProdEquiv c d_c).symm p).2.1 =
      gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • p.2.1.1 + cosetInt c) *
        gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • p.2.2.1 + cosetInt c) := by
    rintro ⟨a, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    rw [gaussRhoR_mul_parallelogram_add R hs]
    congr 2
    · funext i; simp only [subCosetProdEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · funext i; simp only [subCosetProdEquiv, Equiv.coe_fn_symm_mk, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm]
  have hsum_fiber : ∀ a : Fin d → Bool,
      Summable (fun uv : { u : Fin d → Int // inCoset a u } ×
          { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v } =>
        gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • uv.1.1 + cosetInt c) *
          gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • uv.2.1 + cosetInt c)) := fun a =>
    (summable_subCosetR hdet hs c a).mul_of_nonneg
      (summable_subCosetR hdet hs c (xorCoset a (xorCoset c d_c)))
      (fun _ => (gaussRhoR_pos _ _ _).le) (fun _ => (gaussRhoR_pos _ _ _).le)
  have hsum_sig : Summable (fun p : Σ a : Fin d → Bool,
      { u : Fin d → Int // inCoset a u } × { v : Fin d → Int // inCoset (xorCoset a (xorCoset c d_c)) v } =>
      gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • p.2.1.1 + cosetInt c) *
        gaussRhoR R (Real.sqrt 2 * s) ((2 : Int) • p.2.2.1 + cosetInt c)) := by
    rw [summable_sigma_of_nonneg (fun _ => mul_nonneg (gaussRhoR_pos _ _ _).le (gaussRhoR_pos _ _ _).le)]
    exact ⟨hsum_fiber, Summable.of_finite⟩
  rw [hsum_sig.tsum_sigma' hsum_fiber, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold subCosetMassR
  exact ((summable_subCosetR hdet hs c a).tsum_mul_tsum
    (summable_subCosetR hdet hs c (xorCoset a (xorCoset c d_c))) (hsum_fiber a)).symm

private theorem cosetMassR_mul_le {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c d_c : Fin d → Bool) :
    cosetMassR R s d_c * cosetMassR R s (xorCoset c d_c) ≤
      cosetMassR R s (fun _ => false) * cosetMassR R s c := by
  have hc0 : xorCoset c (fun _ => false) = c := by funext i; simp [xorCoset]
  rw [cosetMassR_mul_eq_sum_subCosetMassR hdet hs c d_c]
  have hrhs := cosetMassR_mul_eq_sum_subCosetMassR hdet hs c (fun _ => false)
  rw [hc0] at hrhs; rw [hrhs]
  have hrhs_sq : (∑ a : Fin d → Bool, subCosetMassR R s c a * subCosetMassR R s c (xorCoset a c)) =
      ∑ a : Fin d → Bool, (subCosetMassR R s c a) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [subCosetMassR_xor_eq, sq]
  rw [hrhs_sq]
  have hlhs_eq : (∑ a : Fin d → Bool,
        subCosetMassR R s c a * subCosetMassR R s c (xorCoset a (xorCoset c d_c))) =
      ∑ a : Fin d → Bool, subCosetMassR R s c a * subCosetMassR R s c (xorCoset a d_c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hx : xorCoset a (xorCoset c d_c) = xorCoset (xorCoset a d_c) c := by
      funext i; simp only [xorCoset]; cases a i <;> cases c i <;> cases d_c i <;> rfl
    rw [hx, subCosetMassR_xor_eq]
  rw [hlhs_eq]
  have hamgm : ∀ a : Fin d → Bool,
      subCosetMassR R s c a * subCosetMassR R s c (xorCoset a d_c) ≤
        ((subCosetMassR R s c a) ^ 2 + (subCosetMassR R s c (xorCoset a d_c)) ^ 2) / 2 := fun a => by
    nlinarith [sq_nonneg (subCosetMassR R s c a - subCosetMassR R s c (xorCoset a d_c))]
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hamgm a
  have hbij : ∑ a : Fin d → Bool, (subCosetMassR R s c (xorCoset a d_c)) ^ 2 =
      ∑ a : Fin d → Bool, (subCosetMassR R s c a) ^ 2 :=
    Fintype.sum_equiv
      { toFun := fun a => xorCoset a d_c, invFun := fun a => xorCoset a d_c
        left_inv := fun a => by funext i; simp only [xorCoset]; cases a i <;> cases d_c i <;> rfl
        right_inv := fun a => by funext i; simp only [xorCoset]; cases a i <;> cases d_c i <;> rfl }
      _ _ fun _ => rfl
  have hsplit : ∑ a : Fin d → Bool,
      ((subCosetMassR R s c a) ^ 2 + (subCosetMassR R s c (xorCoset a d_c)) ^ 2) / 2 =
      ∑ a : Fin d → Bool, (subCosetMassR R s c a) ^ 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hbij]; ring
  linarith

theorem cosetMassR_sq_eq_sum {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) :
    cosetMassR R s c ^ 2 =
      ∑ d_out : Fin d → Bool,
        cosetMassR R (s / Real.sqrt 2) d_out * cosetMassR R (s / Real.sqrt 2) (xorCoset c d_out) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hsum_c : Summable (fun x : { x : Fin d → Int // inCoset c x } => gaussRhoR R s x.1) :=
    (summable_gaussRhoR hdet hs).subtype _
  have hsum_prod : Summable (fun p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } =>
      gaussRhoR R s p.1.1 * gaussRhoR R s p.2.1) :=
    hsum_c.mul_of_nonneg hsum_c (fun _ => (gaussRhoR_pos _ _ _).le) (fun _ => (gaussRhoR_pos _ _ _).le)
  rw [sq]; unfold cosetMassR
  rw [hsum_c.tsum_mul_tsum hsum_c hsum_prod]
  let e1 : ({ x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y }) ≃
      Σ z : Fin d → Int, { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } //
        avgVec p.1.1 p.2.1 = z } :=
    (Equiv.sigmaFiberEquiv (fun p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } =>
      avgVec p.1.1 p.2.1)).symm
  rw [← e1.symm.tsum_eq]
  simp only [e1, Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply]
  have hsum_sig : Summable (fun q : Σ z : Fin d → Int,
      { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } // avgVec p.1.1 p.2.1 = z } =>
      gaussRhoR R s q.2.1.1.1 * gaussRhoR R s q.2.1.2.1) :=
    (e1.symm.summable_iff).mpr hsum_prod
  have hsum_fib : ∀ z : Fin d → Int, Summable (fun p :
      { p : { x : Fin d → Int // inCoset c x } × { y : Fin d → Int // inCoset c y } // avgVec p.1.1 p.2.1 = z } =>
      gaussRhoR R s p.1.1.1 * gaussRhoR R s p.1.2.1) := fun _ => hsum_prod.subtype _
  rw [hsum_sig.tsum_sigma' hsum_fib]
  simp_rw [as18_lemma6_uncond_R hdet hs c]
  let e2 : (Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z }) ≃ (Fin d → Int) :=
    { toFun := fun q => q.2.1, invFun := fun z => ⟨parityCoset z, ⟨z, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hz⟩⟩ => by cases hz; rfl
      right_inv := fun _ => rfl }
  rw [← e2.tsum_eq]
  have hsum_z : Summable (fun z : Fin d → Int =>
      gaussRhoR R (s / Real.sqrt 2) z * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset z))) := by
    have hM : ∃ M : ℝ, ∀ d_out : Fin d → Bool, cosetMassR R (s / Real.sqrt 2) (xorCoset c d_out) ≤ M :=
      ⟨∑ d_out : Fin d → Bool, cosetMassR R (s / Real.sqrt 2) (xorCoset c d_out), fun d_out =>
        Finset.single_le_sum (fun _ _ => (cosetMassR_pos hdet hs' _).le) (Finset.mem_univ d_out)⟩
    obtain ⟨M, hM⟩ := hM
    exact ((summable_gaussRhoR hdet hs').mul_right M).of_nonneg_of_le
      (fun z => mul_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs' _).le)
      (fun z => mul_le_mul_of_nonneg_left (hM (parityCoset z)) (gaussRhoR_pos _ _ _).le)
  have hsum_sig2 : Summable (fun q : Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z } =>
      gaussRhoR R (s / Real.sqrt 2) q.2.1 * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset q.2.1))) :=
    (e2.summable_iff).mpr hsum_z
  have hsum_fib2 : ∀ d_out : Fin d → Bool,
      Summable (fun z : { z : Fin d → Int // inCoset d_out z } =>
        gaussRhoR R (s / Real.sqrt 2) z.1 * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset z.1))) :=
    fun _ => hsum_z.subtype _
  change (∑' q : Σ d_out : Fin d → Bool, { z : Fin d → Int // inCoset d_out z },
      gaussRhoR R (s / Real.sqrt 2) q.2.1 * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset q.2.1))) = _
  rw [hsum_sig2.tsum_sigma' hsum_fib2, tsum_fintype]
  refine Finset.sum_congr rfl fun d_out _ => ?_
  have hrew : ∀ z : { z : Fin d → Int // inCoset d_out z },
      gaussRhoR R (s / Real.sqrt 2) z.1 * cosetMassR R (s / Real.sqrt 2) (xorCoset c (parityCoset z.1)) =
      gaussRhoR R (s / Real.sqrt 2) z.1 * cosetMassR R (s / Real.sqrt 2) (xorCoset c d_out) := fun z => by
    rw [z.2]
  simp_rw [hrew]; rw [tsum_mul_right]; rfl

theorem coset_collision_prob_ge_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → Bool) :
    1 / ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false)) ≤
      cosetMassR R (s / Real.sqrt 2) c / cosetMassR R s c ^ 2 := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hsq : cosetMassR R s c ^ 2 ≤
      (2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false) * cosetMassR R (s / Real.sqrt 2) c := by
    rw [cosetMassR_sq_eq_sum hdet hs c]
    calc ∑ d_out : Fin d → Bool,
          cosetMassR R (s / Real.sqrt 2) d_out * cosetMassR R (s / Real.sqrt 2) (xorCoset c d_out)
        ≤ ∑ _d_out : Fin d → Bool,
          cosetMassR R (s / Real.sqrt 2) (fun _ => false) * cosetMassR R (s / Real.sqrt 2) c :=
            Finset.sum_le_sum fun d_out _ => cosetMassR_mul_le hdet hs' c d_out
      _ = (Fintype.card (Fin d → Bool) : ℝ) *
          (cosetMassR R (s / Real.sqrt 2) (fun _ => false) * cosetMassR R (s / Real.sqrt 2) c) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false) * cosetMassR R (s / Real.sqrt 2) c := by
            simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            push_cast; ring
  have hpos1 : 0 < (2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false) :=
    mul_pos (by positivity) (cosetMassR_pos hdet hs' _)
  have hpos2 : 0 < cosetMassR R s c ^ 2 := sq_pos_of_pos (cosetMassR_pos hdet hs c)
  rw [div_le_div_iff₀ hpos1 hpos2]; linarith

theorem coset_diff_hit_prob_ge_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s μ : ℝ} (hs : 0 < s) (c : Fin d → Bool) (v : Fin d → Int) (hv_norm : vecNormSqR R v ≤ μ ^ 2) :
    2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
        ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false)) ≤
      ∑' y : { y : Fin d → Int // inCoset c y },
        (gaussRhoR R s y.1 / cosetMassR R s c) *
          ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hcm_pos : 0 < cosetMassR R s c := cosetMassR_pos hdet hs c
  let K : ℝ := 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hpt : ∀ y : { y : Fin d → Int // inCoset c y },
      K / cosetMassR R s c ^ 2 * gaussRhoR R (s / Real.sqrt 2) y.1 ≤
        (gaussRhoR R s y.1 / cosetMassR R s c) *
          ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) := by
    intro y
    have hsh := gaussRhoR_shift_two_ge R hs y.1 v hv_norm
    have hsq := gaussRhoR_sq R hs y.1
    have hmul : K * (gaussRhoR R s y.1 * gaussRhoR R s y.1) ≤
        gaussRhoR R s y.1 * (gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) := by
      have := mul_le_mul_of_nonneg_left hsh (gaussRhoR_pos R s y.1).le
      linarith
    rw [hsq] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (cosetMassR R s c))
    calc K / cosetMassR R s c ^ 2 * gaussRhoR R (s / Real.sqrt 2) y.1
        = K * gaussRhoR R (s / Real.sqrt 2) y.1 / cosetMassR R s c ^ 2 := by ring
      _ ≤ gaussRhoR R s y.1 * (gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) /
            cosetMassR R s c ^ 2 := hdiv
      _ = (gaussRhoR R s y.1 / cosetMassR R s c) *
            ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) := by ring
  have hsum_l : Summable (fun y : { y : Fin d → Int // inCoset c y } =>
      K / cosetMassR R s c ^ 2 * gaussRhoR R (s / Real.sqrt 2) y.1) :=
    ((summable_gaussRhoR hdet hs').subtype _).mul_left _
  have hsum_r : Summable (fun y : { y : Fin d → Int // inCoset c y } =>
      (gaussRhoR R s y.1 / cosetMassR R s c) *
        ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c)) := by
    have hle2 : ∀ y : { y : Fin d → Int // inCoset c y },
        (gaussRhoR R s y.1 / cosetMassR R s c) *
          ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) ≤
        (2 / cosetMassR R s c ^ 2) * gaussRhoR R s y.1 := fun y => by
      have h1 : gaussRhoR R s (y.1 + (2 : Int) • v) ≤ 1 := by
        unfold gaussRhoR; rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (vecNormSqR_nonneg _ _)) (sq_nonneg _)
      have h2 : gaussRhoR R s (y.1 - (2 : Int) • v) ≤ 1 := by
        unfold gaussRhoR; rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (vecNormSqR_nonneg _ _)) (sq_nonneg _)
      have hpos : 0 ≤ gaussRhoR R s y.1 / cosetMassR R s c := div_nonneg (gaussRhoR_pos _ _ _).le hcm_pos.le
      calc (gaussRhoR R s y.1 / cosetMassR R s c) *
            ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c)
          ≤ (gaussRhoR R s y.1 / cosetMassR R s c) * ((1 + 1) / cosetMassR R s c) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hcm_pos.le) hpos
        _ = (2 / cosetMassR R s c ^ 2) * gaussRhoR R s y.1 := by ring
    exact (((summable_gaussRhoR hdet hs).subtype _).mul_left _).of_nonneg_of_le
      (fun y => mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le hcm_pos.le)
        (div_nonneg (add_nonneg (gaussRhoR_pos _ _ _).le (gaussRhoR_pos _ _ _).le) hcm_pos.le))
      hle2
  have hts := Summable.tsum_le_tsum hpt hsum_l hsum_r
  rw [tsum_mul_left] at hts
  have hcol := coset_collision_prob_ge_R hdet hs c
  calc K / ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false))
      = K * (1 / ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false))) := by ring
    _ ≤ K * (cosetMassR R (s / Real.sqrt 2) c / cosetMassR R s c ^ 2) :=
        mul_le_mul_of_nonneg_left hcol hK_nn
    _ = K / cosetMassR R s c ^ 2 * cosetMassR R (s / Real.sqrt 2) c := by ring
    _ ≤ _ := hts

-- =====================================================================
-- 4. Banaszczyk Tail Bound & Exact SVP Hit Probability (Real `R`)
-- =====================================================================

theorem banaszczyk_tail_bound_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r) :
    (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R x }, gaussRhoR R s x.1) ≤
      (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d *
        (∑' x : Fin d → Int, gaussRhoR R s x) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hr_pos : 0 < r := lt_trans (div_pos one_pos (Real.sqrt_pos.mpr h2pi_pos)) hr
  have h2pir2_gt : 1 < 2 * Real.pi * r ^ 2 := by
    have hsq : (1 / Real.sqrt (2 * Real.pi)) ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hr (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (by decide)
    rw [div_pow, one_pow, Real.sq_sqrt h2pi_pos.le] at hsq
    have := mul_lt_mul_of_pos_left hsq h2pi_pos
    field_simp [h2pi_pos.ne'] at this; linarith
  let t : ℝ := 1 - 1 / (2 * Real.pi * r ^ 2)
  have ht0 : 0 < t := by dsimp only [t]; rw [sub_pos, div_lt_one (by positivity)]; exact h2pir2_gt
  have ht1 : t < 1 := by dsimp only [t]; linarith [div_pos one_pos (show 0 < 2 * Real.pi * r ^ 2 by positivity)]
  have h1mt : 1 - t = 1 / (2 * Real.pi * r ^ 2) := by dsimp only [t]; ring
  have hA := isSymPosDef_gramMatrixScaledR hdet hs
  have hα_ge : 1 ≤ 1 / Real.sqrt (1 - t) := by
    rw [one_le_div (Real.sqrt_pos.mpr (by linarith))]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hscale_raw := gauss_sum_scale_le hA hα_ge
  have hscale : (∑' x : Fin d → Int, Real.exp (-Real.pi * qForm ((1 - t) • gramMatrixScaledR R s) (fun j => (x j : ℝ)))) ≤
      (1 / Real.sqrt (1 - t)) ^ d * (∑' x : Fin d → Int, Real.exp (-Real.pi * qForm (gramMatrixScaledR R s) (fun j => (x j : ℝ)))) := by
    refine le_trans (le_of_eq ?_) hscale_raw
    refine tsum_congr fun x => ?_
    rw [qForm_smul]; congr 1
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith), inv_div, div_one]; ring
  have hsum_g : Summable (gaussRhoR R s) := summable_gaussRhoR hdet hs
  have hsum_scaled : Summable (fun x : Fin d → Int => Real.exp (-Real.pi * qForm ((1 - t) • gramMatrixScaledR R s) (fun j => (x j : ℝ)))) :=
    (summable_exp_neg_pi_qForm_shift (hA.smul (t := 1 - t) (by linarith)) (fun _ => 0)).congr fun x => by simp
  have hpt : ∀ x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R x },
      Real.exp (Real.pi * t * r ^ 2 * (d : ℝ)) * gaussRhoR R s x.1 ≤
        Real.exp (-Real.pi * qForm ((1 - t) • gramMatrixScaledR R s) (fun j => (x.1 j : ℝ))) := by
    intro x
    unfold gaussRhoR
    rw [← Real.exp_add, qForm_smul, qForm_gramMatrixScaledR]
    apply Real.exp_le_exp.mpr
    have hvn : (∑ k : Fin d, (∑ j : Fin d, R k j * (x.1 j : ℝ)) ^ 2) = vecNormSqR R x.1 := rfl
    rw [hvn]
    have hx : r ^ 2 * (d : ℝ) ≤ vecNormSqR R x.1 / s ^ 2 := (le_div_iff₀ (sq_pos_of_pos hs)).mpr x.2
    have hmul : Real.pi * t * (r ^ 2 * (d : ℝ)) ≤ Real.pi * t * (vecNormSqR R x.1 / s ^ 2) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg Real.pi_pos.le ht0.le)
    have heq : -Real.pi * ((1 - t) * (vecNormSqR R x.1 / s ^ 2)) =
        Real.pi * t * (vecNormSqR R x.1 / s ^ 2) + -Real.pi * vecNormSqR R x.1 / s ^ 2 := by ring
    linarith
  have hsub_sum : Summable (fun x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R x } =>
      Real.exp (Real.pi * t * r ^ 2 * (d : ℝ)) * gaussRhoR R s x.1) :=
    (hsum_g.subtype _).mul_left _
  have hts1 := Summable.tsum_le_tsum hpt hsub_sum (hsum_scaled.subtype _)
  rw [tsum_mul_left] at hts1
  have hts2 : (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R x },
      Real.exp (-Real.pi * qForm ((1 - t) • gramMatrixScaledR R s) (fun j => (x.1 j : ℝ)))) ≤
      ∑' x : Fin d → Int, Real.exp (-Real.pi * qForm ((1 - t) • gramMatrixScaledR R s) (fun j => (x j : ℝ))) :=
    Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) (hsum_scaled.subtype _) hsum_scaled
  have hA_eq : (∑' x : Fin d → Int, Real.exp (-Real.pi * qForm (gramMatrixScaledR R s) (fun j => (x j : ℝ)))) =
      ∑' x : Fin d → Int, gaussRhoR R s x :=
    tsum_congr fun x => by unfold gaussRhoR vecNormSqR; rw [qForm_gramMatrixScaledR]; congr 1; ring
  rw [hA_eq] at hscale
  have hcomb : Real.exp (Real.pi * t * r ^ 2 * (d : ℝ)) *
      (∑' x : { x : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R x }, gaussRhoR R s x.1) ≤
      (1 / Real.sqrt (1 - t)) ^ d * (∑' x : Fin d → Int, gaussRhoR R s x) :=
    le_trans hts1 (le_trans hts2 hscale)
  have hconst_eq : (1 / Real.sqrt (1 - t)) ^ d / Real.exp (Real.pi * t * r ^ 2 * (d : ℝ)) =
      (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d := by
    have hsqrt_inv : 1 / Real.sqrt (1 - t) = r * Real.sqrt (2 * Real.pi) := by
      rw [h1mt, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div,
          Real.sqrt_mul h2pi_pos.le, Real.sqrt_sq hr_pos.le, mul_comm]
    have hexp_d : Real.exp (Real.pi * t * r ^ 2 * (d : ℝ)) =
        (Real.exp (Real.pi * r ^ 2) / Real.sqrt (Real.exp 1)) ^ d := by
      have he1 : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      rw [he1, ← Real.exp_sub, ← Real.exp_nat_mul]
      congr 1; dsimp only [t]; field_simp [Real.pi_pos.ne', hr_pos.ne']
    rw [hsqrt_inv, hexp_d, ← div_pow]
    congr 1
    rw [Real.sqrt_mul h2pi_pos.le, show -Real.pi * r ^ 2 = -(Real.pi * r ^ 2) by ring, Real.exp_neg]
    have hpos_e : (Real.exp (Real.pi * r ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hpos_se : (Real.sqrt (Real.exp 1)) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
    field_simp [hpos_e, hpos_se]
  rw [← hconst_eq, div_mul_eq_mul_div, le_div_iff₀' (Real.exp_pos _)]
  exact hcomb

theorem banaszczyk_cosetMassR_zero_le {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r)
    (hmin : ∀ u : Fin d → Int, u ≠ 0 → r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R ((2 : Int) • u))
    (hδ : (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d < 1) :
    cosetMassR R s (fun _ => false) ≤
      1 / (1 - (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d) := by
  let R2 : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • R
  have hdet2 : R2.det ≠ 0 := by
    simp only [R2, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (by norm_num)) hdet
  have hnorm2 : ∀ u : Fin d → Int, vecNormSqR R2 u = vecNormSqR R ((2 : Int) • u) := fun u => by
    unfold vecNormSqR
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp [R2, Pi.smul_apply]; ring
  have hcm_eq : cosetMassR R s (fun _ => false) = ∑' u : Fin d → Int, gaussRhoR R2 s u := by
    unfold cosetMassR
    let e : (Fin d → Int) ≃ { x : Fin d → Int // inCoset (fun _ => false) x } :=
      { toFun := fun u => ⟨(2 : Int) • u, by funext i; simp [parityCoset, Pi.smul_apply]⟩
        invFun := fun x => fun i => x.1 i / 2
        left_inv := fun u => by funext i; simp [Pi.smul_apply]
        right_inv := fun x => by
          apply Subtype.ext; funext i
          have hx := congrFun x.2 i
          simp only [parityCoset] at hx
          simp only [Pi.smul_apply, smul_eq_mul]
          have : x.1 i % 2 = 0 := by by_contra hne; simp [hne] at hx
          omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun u => by unfold gaussRhoR; simp only [e, Equiv.coe_fn_mk, hnorm2]
  rw [hcm_eq]
  have hbt := banaszczyk_tail_bound_R hdet2 hs hr
  have hzero : gaussRhoR R2 s 0 = 1 := by unfold gaussRhoR vecNormSqR; simp
  have hsum2 : Summable (gaussRhoR R2 s) := summable_gaussRhoR hdet2 hs
  have hsplit : (∑' u : Fin d → Int, gaussRhoR R2 s u) =
      1 + ∑' u : { u : Fin d → Int // u ≠ 0 }, gaussRhoR R2 s u.1 := by
    have h := hsum2.tsum_eq_add_tsum_ite (0 : Fin d → Int)
    rw [hzero] at h; rw [h]; congr 1; symm
    exact (tsum_subtype ({ u : Fin d → Int | u ≠ 0 }) (gaussRhoR R2 s)).trans
      (tsum_congr fun u => by by_cases hu : u = 0 <;> simp [Set.indicator_apply, hu])
  have htail_ge : (∑' u : { u : Fin d → Int // u ≠ 0 }, gaussRhoR R2 s u.1) ≤
      ∑' u : { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R2 u }, gaussRhoR R2 s u.1 := by
    let f : { u : Fin d → Int // u ≠ 0 } → { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R2 u } :=
      fun u => ⟨u.1, by rw [hnorm2]; exact hmin u.1 u.2⟩
    have hf_inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun z : { u : Fin d → Int // r ^ 2 * (d : ℝ) * s ^ 2 ≤ vecNormSqR R2 u } => z.1) h)
    exact Summable.tsum_le_tsum_of_inj f hf_inj (fun _ _ => (gaussRhoR_pos _ _ _).le)
      (fun _ => le_rfl) (hsum2.subtype _) (hsum2.subtype _)
  let δ := (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d
  have htotal : (∑' u : Fin d → Int, gaussRhoR R2 s u) ≤ 1 + δ * (∑' u : Fin d → Int, gaussRhoR R2 s u) := by
    linarith [hsplit, htail_ge, hbt]
  rw [le_div_iff₀ (by linarith : 0 < 1 - δ)]; linarith

theorem as18_exact_svp_hit_prob_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s μ r : ℝ} (hs : 0 < s) (hr : 1 / Real.sqrt (2 * Real.pi) < r) (c : Fin d → Bool)
    (v : Fin d → Int) (hv_norm : vecNormSqR R v ≤ μ ^ 2)
    (hmin : ∀ u : Fin d → Int, u ≠ 0 →
      r ^ 2 * (d : ℝ) * (s / Real.sqrt 2) ^ 2 ≤ vecNormSqR R ((2 : Int) • u))
    (hδ : (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d < 1) :
    2 * (1 - (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d) *
        Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d ≤
      ∑' y : { y : Fin d → Int // inCoset c y },
        (gaussRhoR R s y.1 / cosetMassR R s c) *
          ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) := by
  have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
  have hcm := banaszczyk_cosetMassR_zero_le hdet hs' hr hmin hδ
  have hhit := coset_diff_hit_prob_ge_R hdet hs c v hv_norm
  let δ := (r * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * r ^ 2)) ^ d
  have h1mδ : 0 < 1 - δ := by linarith
  have hcm_pos : 0 < cosetMassR R (s / Real.sqrt 2) (fun _ => false) := cosetMassR_pos hdet hs' _
  have hinv : (1 - δ) ≤ 1 / cosetMassR R (s / Real.sqrt 2) (fun _ => false) := by
    rw [le_div_iff₀ hcm_pos]; have := (le_div_iff₀ h1mδ).mp hcm; linarith
  have hstep : 2 * (1 - δ) * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d ≤
      2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
        ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false)) := by
    have hnn : 0 ≤ 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d := by positivity
    calc 2 * (1 - δ) * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d
        = (2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d) * (1 - δ) := by ring
      _ ≤ (2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) / (2 : ℝ) ^ d) *
            (1 / cosetMassR R (s / Real.sqrt 2) (fun _ => false)) :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = 2 * Real.exp (-4 * Real.pi * μ ^ 2 / s ^ 2) /
            ((2 : ℝ) ^ d * cosetMassR R (s / Real.sqrt 2) (fun _ => false)) := by ring
  exact hstep.trans hhit

-- =====================================================================
-- 5. Klein Sampler Total L1 Distance to Ideal `D_{Λ, s}` (Real `R`)
-- =====================================================================

theorem klein_l1_le_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s C η : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRhoR R s x / Zprod x = 1) :
    let Z_L := ∑' x : Fin d → Int, gaussRhoR R s x
    ∑' x : Fin d → Int, |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L| ≤
      ((1 + η) / (1 - η)) ^ d - 1 := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hZpos : ∀ x, 0 < Zprod x := fun x => lt_of_lt_of_le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
  have hsum_g := summable_gaussRhoR hdet hs
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  have hsum_D : Summable (fun x : Fin d → Int => gaussRhoR R s x / Z_L) := hsum_g.div_const Z_L
  have hD_one : ∑' x : Fin d → Int, gaussRhoR R s x / Z_L = 1 := by
    rw [tsum_div_const, div_self hZL_pos.ne']
  have hsum_p : Summable (fun x : Fin d → Int => gaussRhoR R s x / Zprod x) :=
    (hsum_g.mul_right (1 / ((1 - η) ^ d * C))).of_nonneg_of_le
      (fun x => div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le)
      (fun x => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x))
  have hZL_lo : (1 - η) ^ d * C ≤ Z_L := by
    have hle : ∀ x : Fin d → Int, gaussRhoR R s x / Zprod x ≤ gaussRhoR R s x / ((1 - η) ^ d * C) := fun x =>
      div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
    have hts := Summable.tsum_le_tsum hle hsum_p (hsum_g.div_const _)
    rw [hnorm1, tsum_div_const] at hts
    exact (one_le_div (mul_pos (pow_pos h1m d) hC)).mp hts
  have hZL_hi : Z_L ≤ (1 + η) ^ d * C := by
    have hle : ∀ x : Fin d → Int, gaussRhoR R s x / ((1 + η) ^ d * C) ≤ gaussRhoR R s x / Zprod x := fun x =>
      div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (hZpos x) (hZ_hi x)
    have hts := Summable.tsum_le_tsum hle (hsum_g.div_const _) hsum_p
    rw [hnorm1, tsum_div_const] at hts
    exact (div_le_one (mul_pos (pow_pos h1p d) hC)).mp hts
  have hbound : 1 - ((1 - η) / (1 + η)) ^ d ≤ ((1 + η) / (1 - η)) ^ d - 1 := by
    have hprod : ((1 - η) / (1 + η)) ^ d * ((1 + η) / (1 - η)) ^ d = 1 := by
      rw [← mul_pow]; field_simp [h1m.ne', h1p.ne']; simp
    have ha_pos : 0 < ((1 - η) / (1 + η)) ^ d := pow_pos (div_pos h1m h1p) d
    have hb_ge : 1 ≤ ((1 + η) / (1 - η)) ^ d := one_le_pow₀ (by rw [one_le_div h1m]; linarith)
    nlinarith
  have hpt : ∀ x : Fin d → Int,
      |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L| ≤
        (((1 + η) / (1 - η)) ^ d - 1) * (gaussRhoR R s x / Z_L) := fun x => by
    have hgx := gaussRhoR_pos R s x
    have hDx : 0 ≤ gaussRhoR R s x / Z_L := div_nonneg hgx.le hZL_pos.le
    have hlo : ((1 - η) / (1 + η)) ^ d * (gaussRhoR R s x / Z_L) ≤ gaussRhoR R s x / Zprod x := by
      have hrat : ((1 - η) / (1 + η)) ^ d ≤ Z_L / Zprod x := by
        rw [div_pow, div_le_div_iff₀ (pow_pos h1p d) (hZpos x)]
        have := mul_le_mul hZL_lo (hZ_hi x) (hZpos x).le hZL_pos.le
        nlinarith [hC]
      calc ((1 - η) / (1 + η)) ^ d * (gaussRhoR R s x / Z_L)
          ≤ (Z_L / Zprod x) * (gaussRhoR R s x / Z_L) := mul_le_mul_of_nonneg_right hrat hDx
        _ = gaussRhoR R s x / Zprod x := by field_simp [hZL_pos.ne', (hZpos x).ne']
    have hhi : gaussRhoR R s x / Zprod x ≤ ((1 + η) / (1 - η)) ^ d * (gaussRhoR R s x / Z_L) := by
      have hrat : Z_L / Zprod x ≤ ((1 + η) / (1 - η)) ^ d := by
        rw [div_pow, div_le_div_iff₀ (hZpos x) (pow_pos h1m d)]
        have := mul_le_mul hZL_hi (hZ_lo x) (mul_pos (pow_pos h1m d) hC).le (mul_pos (pow_pos h1p d) hC).le
        nlinarith [hC]
      calc gaussRhoR R s x / Zprod x
          = (Z_L / Zprod x) * (gaussRhoR R s x / Z_L) := by field_simp [hZL_pos.ne', (hZpos x).ne']
        _ ≤ ((1 + η) / (1 - η)) ^ d * (gaussRhoR R s x / Z_L) := mul_le_mul_of_nonneg_right hrat hDx
    rw [abs_le]; constructor <;> nlinarith
  have hsum_abs : Summable (fun x : Fin d → Int => |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L|) :=
    (hsum_D.mul_left (((1 + η) / (1 - η)) ^ d - 1)).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
  calc ∑' x, |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L|
      ≤ ∑' x, (((1 + η) / (1 - η)) ^ d - 1) * (gaussRhoR R s x / Z_L) :=
        Summable.tsum_le_tsum hpt hsum_abs (hsum_D.mul_left _)
    _ = (((1 + η) / (1 - η)) ^ d - 1) * ∑' x, gaussRhoR R s x / Z_L := tsum_mul_left
    _ = ((1 + η) / (1 - η)) ^ d - 1 := by rw [hD_one, mul_one]

theorem as18_klein_l1_le_R {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s C η ε_samp : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRhoR R s x / Zprod x = 1)
    (kleinComp : ProbComp (Fin d → Int))
    (hsamp : ∑' x : Fin d → Int, |compPmf kleinComp x - gaussRhoR R s x / Zprod x| ≤ ε_samp) :
    let Z_L := ∑' x : Fin d → Int, gaussRhoR R s x
    ∑' x : Fin d → Int, |compPmf kleinComp x - gaussRhoR R s x / Z_L| ≤
      ε_samp + (((1 + η) / (1 - η)) ^ d - 1) := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have hZpos : ∀ x, 0 < Zprod x := fun x => lt_of_lt_of_le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
  have hsum_g := summable_gaussRhoR hdet hs
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  have hsum_D : Summable (fun x : Fin d → Int => gaussRhoR R s x / Z_L) := hsum_g.div_const Z_L
  have hsum_K : Summable (fun x : Fin d → Int => gaussRhoR R s x / Zprod x) :=
    (hsum_g.mul_right (1 / ((1 - η) ^ d * C))).of_nonneg_of_le
      (fun x => div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le)
      (fun x => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x))
  have hsum_P := summable_compPmf kleinComp
  have hsum_PK : Summable (fun x => |compPmf kleinComp x - gaussRhoR R s x / Zprod x|) :=
    (hsum_P.add hsum_K).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (compPmf kleinComp x) (gaussRhoR R s x / Zprod x)
      rw [abs_of_nonneg (compPmf_nonneg _ _),
          abs_of_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le)] at this; exact this)
  have hsum_KD : Summable (fun x => |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L|) :=
    (hsum_K.add hsum_D).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (gaussRhoR R s x / Zprod x) (gaussRhoR R s x / Z_L)
      rw [abs_of_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le),
          abs_of_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le)] at this; exact this)
  have htri : ∀ x, |compPmf kleinComp x - gaussRhoR R s x / Z_L| ≤
      |compPmf kleinComp x - gaussRhoR R s x / Zprod x| +
      |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L| := fun x => abs_sub_le _ _ _
  have hsum_PD : Summable (fun x => |compPmf kleinComp x - gaussRhoR R s x / Z_L|) :=
    (hsum_PK.add hsum_KD).of_nonneg_of_le (fun _ => abs_nonneg _) htri
  have hklein := klein_l1_le_R hdet hs hC hη0 hη1 Zprod hZ_lo hZ_hi hnorm1
  calc ∑' x, |compPmf kleinComp x - gaussRhoR R s x / Z_L|
      ≤ ∑' x, (|compPmf kleinComp x - gaussRhoR R s x / Zprod x| +
          |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L|) :=
        Summable.tsum_le_tsum htri hsum_PD (hsum_PK.add hsum_KD)
    _ = (∑' x, |compPmf kleinComp x - gaussRhoR R s x / Zprod x|) +
        ∑' x, |gaussRhoR R s x / Zprod x - gaussRhoR R s x / Z_L| :=
        Summable.tsum_add hsum_PK hsum_KD
    _ ≤ ε_samp + (((1 + η) / (1 - η)) ^ d - 1) := add_le_add hsamp hklein

end HermiteSVP.AS18
