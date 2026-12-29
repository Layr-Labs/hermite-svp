module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Two-Stream `C`-Slot FIFO Combiner (`r_fifo = 2`, ZERO Coin Flips, ZERO `Real.exp`)

Formalizes the exact probabilistic underflow bound for the Two-Stream `C`-slot FIFO combiner
(`m = 2, 3`, `r_fifo = 2`, `C = 88` Light / `C = 80` Heavy) with Supply-only warmup (`B5`) and
the 6-line polynomial supermartingale:

1. **Supply-Only Warmup Binomial MGF (`B5`, ZERO `Real.exp`!):**
   `W_warm(C, a) = 2 (C + 10) · 2^a` Supply-only draws yield
   `E[2^{-Q_0(c)}] ≤ 2^{-C} + (1 - p_c / 2)^{W_warm} ≤ 2^{-C} + 2^{-(C + 10)} ≤ 2 · 2^{-C}`
   for every coset `c` with `p_c ≥ (17 / 20) · 2^{-a}` (pure binomial theorem + quadratic
   Bernoulli inequality, zero transcendental functions!).
2. **6-Line Polynomial Supermartingale (`fifo_poly_supermartingale`):**
   `(1 - p / 2)^2 (1 + p) = 1 - p^2 (3 - p) / 4 ≤ 1` for all `p ∈ [0, 1]`.
3. **Exact Finite-Horizon Stopped Markov Chain (`Option (Fin (C + 1))`):**
   Exact 1-step transition operators for BOTH Demand-then-Supply (`fifoStepDS`) and
   Supply-then-Demand (`fifoStepSD`), proving the identical excursion underflow bound
   `Pr[underflow in coset c during M steps] ≤ (2 + 2 M p_c) · 2^{-C}`.
4. **Combined Two-Level Theorem (`twoStreamFifo_warmup_and_ruin`):**
   Uses explicit `2 (2^{a_2} + 2^{a_3})` (never assuming `a_2 = a_3`, `#105`), plus steady-state
   `8 N_1 + 2 (2^{a_2} + 2^{a_3})` and multi-run union-bound corollaries.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

@[expose] public section

namespace Submission.Math.TwoStreamFifo

noncomputable section

open scoped BigOperators

/-! ## Section 1: Supply-Only Warmup Binomial MGF (`B5`, ZERO `Real.exp`) -/

/-- Exact Supply-only warmup draw count `W_warm = 2 (C + 10) · 2^a` (`B5`). -/
def warmupDraws (C a : Nat) : Nat :=
  2 * (C + 10) * 2 ^ a

/-- Binomial PMF `Pr[Bin(W, p) = j] = C(W, j) p^j (1 - p)^{W - j}`. -/
def binomPmf (W : Nat) (p : ℝ) (j : Nat) : ℝ :=
  (Nat.choose W j : ℝ) * p ^ j * (1 - p) ^ (W - j)

theorem binomPmf_nonneg {W : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Nat) :
    0 ≤ binomPmf W p j := by
  unfold binomPmf
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

theorem binomPmf_sum_eq_one (W : Nat) (p : ℝ) :
    ∑ j ∈ Finset.range (W + 1), binomPmf W p j = 1 := by
  have h := add_pow p (1 - p) W
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold binomPmf
  ring

/-- **3-Line Binomial MGF at `1/2`:** `E[2^{-Bin(W, p)}] = (1 - p / 2)^W`. -/
theorem binom_mgf_half (W : Nat) (p : ℝ) :
    ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ j) = (1 - p / 2) ^ W := by
  have h := add_pow (p / 2) (1 - p) W
  have hbase : p / 2 + (1 - p) = 1 - p / 2 := by ring
  rw [hbase] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold binomPmf
  rw [div_pow, div_pow, one_pow]
  ring

/-- Quadratic Bernoulli lower bound (pure polynomial, zero `Real.exp`):
for `x ≥ 0` and `k ≥ 2`, `(1 + x)^k ≥ 1 + k x + (k (k - 1) / 2) x^2`. -/
private lemma one_add_pow_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : Nat, (1 : ℝ) + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    conv_rhs => rw [pow_succ]
    rw [Nat.cast_succ]
    have hmul : (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) ≤
        (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 3 := by
      cases k with
      | zero => simp
      | succ m =>
        have hcast : ((m + 1 : Nat) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hcast]
        positivity
    linarith [show (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) =
      1 + ((k : ℝ) + 1) * x + (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2) * x ^ 2 +
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 3 by ring]

/-- **Pure-Polynomial Decay Lemma (ZERO `Real.exp`!):**
For any `a : Nat` and `p ∈ [0, 1]` with `p ≥ (17 / 20) · 2^{-a}`,
`(1 - p / 2)^{2 · 2^a} ≤ 1 / 2`. -/
theorem one_sub_half_p_pow_le_half {a : Nat} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hplb : (17 / 20 : ℝ) / (2 : ℝ) ^ a ≤ p) :
    (1 - p / 2) ^ (2 * 2 ^ a) ≤ 1 / 2 := by
  set x := p / 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by dsimp only [x]; linarith
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hkx : (17 / 20 : ℝ) ≤ ((2 * 2 ^ a : Nat) : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hplb h2a_pos.le
    rw [mul_div_cancel₀ _ h2a_pos.ne'] at hmul
    push_cast
    dsimp only [x]
    linarith
  cases a with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, pow_two] at hkx ⊢
    have h1 : 1 - x ≤ 23 / 40 := by linarith
    have h2 : 0 ≤ 1 - x := by linarith
    nlinarith
  | succ a' =>
    set k := 2 * 2 ^ (a' + 1)
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
      have h2ge : 2 ≤ 2 ^ (a' + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (Nat.succ_pos a')
        simpa using this
      exact_mod_cast (show 4 ≤ 2 * 2 ^ (a' + 1) by omega)
    have hbern := one_add_pow_ge_quad hx0 k
    have hratio : (3 / 8 : ℝ) * (((k : ℝ) * x) ^ 2) ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 := by
      have hcoeff : (3 / 8 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
      calc (3 / 8 : ℝ) * (((k : ℝ) * x) ^ 2)
          = ((3 / 8 : ℝ) * (k : ℝ) ^ 2) * x ^ 2 := by ring
        _ ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
    have hkx2 : (17 / 20 : ℝ) ^ 2 ≤ ((k : ℝ) * x) ^ 2 := by nlinarith
    have hge2 : (2 : ℝ) ≤ (1 + x) ^ k := by linarith
    have hprod : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
      rw [← mul_pow]
      have h1x2 : (1 - x) * (1 + x) ≤ 1 := by nlinarith
      have hnn : 0 ≤ (1 - x) * (1 + x) := by nlinarith
      exact le_trans (pow_le_pow_left₀ hnn h1x2 k) (by norm_num)
    have h2le : (1 - x) ^ k * 2 ≤ 1 := by
      have h1xk_nn : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
      exact le_trans (mul_le_mul_of_nonneg_left hge2 h1xk_nn) hprod
    linarith

/-- **3-Line Supply-Only Warmup Potential Bound (`B5`, ZERO `Real.exp`!):**
With `W_warm = 2 (C + 10) · 2^a` Supply-only draws and `p_c ≥ (17 / 20) · 2^{-a}`,
`E[2^{-min(C, Bin(W_warm, p_c))}] ≤ 2^{-C} + (1 - p_c / 2)^{W_warm} ≤ 2^{-C} + 2^{-(C + 10)} ≤ 2 · 2^{-C}`. -/
theorem warmup_potential_le {C a : Nat} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hplb : (17 / 20 : ℝ) / (2 : ℝ) ^ a ≤ p) :
    ∑ j ∈ Finset.range (warmupDraws C a + 1),
      binomPmf (warmupDraws C a) p j * ((1 / 2 : ℝ) ^ (min C j))
      ≤ 2 * ((1 / 2 : ℝ) ^ C) := by
  set W := warmupDraws C a
  have hstep1 :
      ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j)) ≤
        ((1 / 2 : ℝ) ^ C) + (1 - p / 2) ^ W := by
    have hpt : ∀ j ∈ Finset.range (W + 1),
        binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j)) ≤
          binomPmf W p j * ((1 / 2 : ℝ) ^ C) + binomPmf W p j * ((1 / 2 : ℝ) ^ j) := by
      intro j _
      have hmin : ((1 / 2 : ℝ) ^ (min C j)) ≤ (1 / 2 : ℝ) ^ C + (1 / 2 : ℝ) ^ j := by
        rcases le_total C j with hle | hle
        · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity]
        · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ C by positivity]
      calc binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j))
          ≤ binomPmf W p j * ((1 / 2 : ℝ) ^ C + (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hmin (binomPmf_nonneg hp0 hp1 j)
        _ = binomPmf W p j * ((1 / 2 : ℝ) ^ C) + binomPmf W p j * ((1 / 2 : ℝ) ^ j) := by ring
    calc ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j))
        ≤ ∑ j ∈ Finset.range (W + 1),
            (binomPmf W p j * ((1 / 2 : ℝ) ^ C) + binomPmf W p j * ((1 / 2 : ℝ) ^ j)) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (W + 1), binomPmf W p j) * ((1 / 2 : ℝ) ^ C) +
          (∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ j)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ((1 / 2 : ℝ) ^ C) + (1 - p / 2) ^ W := by
          rw [binomPmf_sum_eq_one, one_mul, binom_mgf_half]
  have hstep2 : (1 - p / 2) ^ W ≤ (1 / 2 : ℝ) ^ (C + 10) := by
    have hW : W = (2 * 2 ^ a) * (C + 10) := by unfold W warmupDraws; ring
    rw [hW, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) (one_sub_half_p_pow_le_half hp0 hp1 hplb) _
  have hstep3 : (1 / 2 : ℝ) ^ (C + 10) ≤ (1 / 2 : ℝ) ^ C := by
    rw [pow_add]
    have h10 : (1 / 2 : ℝ) ^ 10 ≤ 1 := by norm_num
    have hC : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ C := by positivity
    nlinarith
  linarith

/-! ## Section 2: 6-Line Polynomial Supermartingale (`r_fifo = 2`, ZERO `Real.exp`) -/

/-- **6-Line Polynomial Supermartingale Identity & Bound:**
For all `p ∈ [0, 1]`, `(1 - p / 2)^2 (1 + p) = 1 - p^2 (3 - p) / 4 ≤ 1`. -/
theorem fifo_poly_identity (p : ℝ) :
    (1 - p / 2) ^ 2 * (1 + p) = 1 - p ^ 2 * (3 - p) / 4 := by
  ring

theorem fifo_poly_supermartingale {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p / 2) ^ 2 * (1 + p) ≤ 1 := by
  rw [fifo_poly_identity]
  have h3p : 0 ≤ 3 - p := by linarith
  have hsq : 0 ≤ p ^ 2 := sq_nonneg p
  nlinarith

/-! ## Section 3: Exact Finite-Horizon FIFO Markov Chain (`Option (Fin (C + 1))`) -/

/-- Potential function `Φ(none) = 1`, `Φ(some q) = 2^{-q}` on `Option (Fin (C + 1))`. -/
def fifoPotential (C : Nat) : Option (Fin (C + 1)) → ℝ
  | none => 1
  | some q => (1 / 2 : ℝ) ^ q.val

theorem fifoPotential_nonneg (C : Nat) (s : Option (Fin (C + 1))) : 0 ≤ fifoPotential C s := by
  cases s with
  | none => norm_num [fifoPotential]
  | some q => unfold fifoPotential; positivity

theorem fifoPotential_le_one (C : Nat) (s : Option (Fin (C + 1))) : fifoPotential C s ≤ 1 := by
  cases s with
  | none => norm_num [fifoPotential]
  | some q =>
    unfold fifoPotential
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Expected potential `E_μ[Φ]` of a distribution `μ` over `Option (Fin (C + 1))`. -/
def expectedPotential (C : Nat) (μ : Option (Fin (C + 1)) → ℝ) : ℝ :=
  ∑ s : Option (Fin (C + 1)), μ s * fifoPotential C s

/-- A valid probability distribution on `Option (Fin (C + 1))`. -/
def IsProbDist (C : Nat) (μ : Option (Fin (C + 1)) → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∑ s : Option (Fin (C + 1)), μ s = 1)

/-- Markov's inequality for underflow: `μ none ≤ E_μ[Φ]`. -/
theorem underflow_le_expectedPotential {C : Nat} {μ : Option (Fin (C + 1)) → ℝ}
    (hnn : ∀ s, 0 ≤ μ s) :
    μ none ≤ expectedPotential C μ := by
  unfold expectedPotential
  have hterm : μ none * fifoPotential C none = μ none := by simp [fifoPotential]
  rw [← hterm]
  exact Finset.single_le_sum (fun s _ => mul_nonneg (hnn s) (fifoPotential_nonneg C s))
    (Finset.mem_univ none)

/-- Probability of Bernoulli triple `(d, s1, s2)` with success probability `p`. -/
def bernTripleProb (p : ℝ) (d s1 s2 : Bool) : ℝ :=
  (if d then p else 1 - p) * (if s1 then p else 1 - p) * (if s2 then p else 1 - p)

theorem bernTripleProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d s1 s2 : Bool) :
    0 ≤ bernTripleProb p d s1 s2 := by
  unfold bernTripleProb
  have h1p : 0 ≤ 1 - p := by linarith
  cases d <;> cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity

theorem bernTripleProb_sum (p : ℝ) :
    ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool, bernTripleProb p d s1 s2 = 1 := by
  simp only [Fintype.sum_bool, bernTripleProb, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Deterministic single-step queue transition (Demand-then-Supply, capped at `C`):
- `none` stays `none` (absorbed after underflow).
- `some q`: if `q = 0` and `d = true`, underflow (`none`); otherwise `some (min C (q - d + s1 + s2))`. -/
def nextStateDS (C : Nat) (s : Option (Fin (C + 1))) (d s1 s2 : Bool) : Option (Fin (C + 1)) :=
  match s with
  | none => none
  | some q =>
    if q.val = 0 ∧ d then none
    else
      let q' := min C (q.val - (if d then 1 else 0) + (if s1 then 1 else 0) + (if s2 then 1 else 0))
      some ⟨q', Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Deterministic single-step queue transition (Supply-then-Demand, capped at `C`):
- `none` stays `none`.
- `some q`: `q_mid = min C (q + s1 + s2)`; if `q_mid = 0` and `d = true`, underflow (`none`),
  else `some (q_mid - d)`. -/
def nextStateSD (C : Nat) (s : Option (Fin (C + 1))) (d s1 s2 : Bool) : Option (Fin (C + 1)) :=
  match s with
  | none => none
  | some q =>
    let qm := min C (q.val + (if s1 then 1 else 0) + (if s2 then 1 else 0))
    if qm = 0 ∧ d then none
    else some ⟨qm - (if d then 1 else 0), by
      have h1 : qm ≤ C := Nat.min_le_left _ _
      omega⟩

/-- 1-step Markov transition operator induced by any deterministic transition `next`. -/
def markovStep (C : Nat) (next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1)))
    (p : ℝ) (μ : Option (Fin (C + 1)) → ℝ) (t : Option (Fin (C + 1))) : ℝ :=
  ∑ s : Option (Fin (C + 1)), μ s *
    (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
      if next s d s1 s2 = t then bernTripleProb p d s1 s2 else 0)

/-- `M`-step iterated Markov transition `T^M μ`. -/
def markovRun (C : Nat) (next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1)))
    (p : ℝ) : Nat → (Option (Fin (C + 1)) → ℝ) → (Option (Fin (C + 1)) → ℝ)
  | 0, μ => μ
  | M + 1, μ => markovStep C next p (markovRun C next p M μ)

theorem markovStep_isProbDist {C : Nat}
    {next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1))}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : Option (Fin (C + 1)) → ℝ} (hμ : IsProbDist C μ) :
    IsProbDist C (markovStep C next p μ) := by
  constructor
  · intro t
    unfold markovStep
    apply Finset.sum_nonneg; intro s _
    apply mul_nonneg (hμ.1 s)
    apply Finset.sum_nonneg; intro d _
    apply Finset.sum_nonneg; intro s1 _
    apply Finset.sum_nonneg; intro s2 _
    split_ifs
    · exact bernTripleProb_nonneg hp0 hp1 d s1 s2
    · exact le_rfl
  · unfold markovStep
    rw [Finset.sum_comm]
    have hinner : ∀ s : Option (Fin (C + 1)),
        ∑ t : Option (Fin (C + 1)),
          μ s * (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
            if next s d s1 s2 = t then bernTripleProb p d s1 s2 else 0) = μ s := by
      intro s
      rw [← Finset.mul_sum]
      have h1 : (∑ t : Option (Fin (C + 1)), ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
          if next s d s1 s2 = t then bernTripleProb p d s1 s2 else 0) = 1 := by
        rw [← bernTripleProb_sum p]
        simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [h1, mul_one]
    simp_rw [hinner]
    exact hμ.2

theorem markovRun_isProbDist {C : Nat}
    {next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1))}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ : Option (Fin (C + 1)) → ℝ} (hμ : IsProbDist C μ) (M : Nat) :
    IsProbDist C (markovRun C next p M μ) := by
  induction M with
  | zero => exact hμ
  | succ M ih => exact markovStep_isProbDist hp0 hp1 ih

/-- Exact identity for expected potential after one Markov step. -/
theorem expectedPotential_markovStep (C : Nat)
    (next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1)))
    (p : ℝ) (μ : Option (Fin (C + 1)) → ℝ) :
    expectedPotential C (markovStep C next p μ) =
      ∑ s : Option (Fin (C + 1)), μ s *
        (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
          bernTripleProb p d s1 s2 * fifoPotential C (next s d s1 s2)) := by
  unfold expectedPotential markovStep
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Fintype.sum_bool, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pointwise 1-step potential drift bound for Demand-then-Supply (`nextStateDS`):
`E[Φ(nextStateDS s) | s] ≤ Φ(s) + 2 p · 2^{-C}` for EVERY state `s`. -/
theorem single_step_drift_DS {C : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Option (Fin (C + 1))) :
    (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
      bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C s d s1 s2))
      ≤ fifoPotential C s + 2 * p * ((1 / 2 : ℝ) ^ C) := by
  have h2C_nn : 0 ≤ (1 / 2 : ℝ) ^ C := by positivity
  cases s with
  | none =>
    simp only [nextStateDS, fifoPotential, mul_one]
    rw [bernTripleProb_sum]
    nlinarith
  | some q =>
    by_cases hq0 : q.val = 0
    · have hle1 : ∀ d s1 s2,
          bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C (some q) d s1 s2) ≤
            bernTripleProb p d s1 s2 := fun d s1 s2 => by
        calc bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C (some q) d s1 s2)
            ≤ bernTripleProb p d s1 s2 * 1 :=
              mul_le_mul_of_nonneg_left (fifoPotential_le_one C _) (bernTripleProb_nonneg hp0 hp1 d s1 s2)
          _ = bernTripleProb p d s1 s2 := mul_one _
      have hsum : (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
          bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C (some q) d s1 s2)) ≤ 1 := by
        calc _ ≤ ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool, bernTripleProb p d s1 s2 := by
              apply Finset.sum_le_sum; intro d _
              apply Finset.sum_le_sum; intro s1 _
              apply Finset.sum_le_sum; intro s2 _
              exact hle1 d s1 s2
          _ = 1 := bernTripleProb_sum p
      have hphi0 : fifoPotential C (some q) = 1 := by simp [fifoPotential, hq0]
      rw [hphi0]; nlinarith
    · have hq1 : 1 ≤ q.val := Nat.pos_of_ne_zero hq0
      have hqC : q.val ≤ C := Nat.le_of_lt_succ q.isLt
      -- Pointwise upper bound on each of the 8 `(d, s1, s2)` branches:
      have hbranch : ∀ d s1 s2 : Bool,
          fifoPotential C (nextStateDS C (some q) d s1 s2) ≤
            ((1 / 2 : ℝ) ^ q.val) * (if d then 2 else 1) * (if s1 then 1 / 2 else 1) *
              (if s2 then 1 / 2 else 1) +
            (if s1 || s2 then ((1 / 2 : ℝ) ^ C) else 0) := by
        intro d s1 s2
        simp only [nextStateDS, hq0, false_and, ↓reduceIte, fifoPotential]
        set v := q.val - (if d then 1 else 0) + (if s1 then 1 else 0) + (if s2 then 1 else 0)
        have hv_pow : ((1 / 2 : ℝ) ^ v) =
            ((1 / 2 : ℝ) ^ q.val) * (if d then 2 else 1) * (if s1 then 1 / 2 else 1) *
              (if s2 then 1 / 2 else 1) := by
          have hsub : ((1 / 2 : ℝ) ^ (q.val - 1)) = ((1 / 2 : ℝ) ^ q.val) * 2 := by
            have : q.val = (q.val - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ]
            ring
          dsimp only [v]
          cases d <;> cases s1 <;> cases s2 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero, pow_add,
              pow_one, mul_one, hsub]
        rw [← hv_pow]
        cases s1 <;> cases s2
        · -- `s1 = false, s2 = false`: `v ≤ q.val ≤ C`, so `min C v = v`, ZERO cap excess!
          have hvle : v ≤ C := by
            dsimp only [v]; cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          simp [min_eq_right hvle]
        all_goals
          -- At least one supply hit (`s1 || s2 = true`): `2^{-min(C, v)} ≤ 2^{-v} + 2^{-C}`
          simp only [Bool.or_true, Bool.true_or, ↓reduceIte]
          rcases le_total C v with hle | hle
          · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ v by positivity]
          · rw [min_eq_right hle]; linarith
      have hsum_le :
          (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
            bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C (some q) d s1 s2)) ≤
          ((1 / 2 : ℝ) ^ q.val) * ((1 - p / 2) ^ 2 * (1 + p)) + (2 * p - p ^ 2) * ((1 / 2 : ℝ) ^ C) := by
        have hstep :
            (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
              bernTripleProb p d s1 s2 * fifoPotential C (nextStateDS C (some q) d s1 s2)) ≤
            ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
              bernTripleProb p d s1 s2 *
                (((1 / 2 : ℝ) ^ q.val) * (if d then 2 else 1) * (if s1 then 1 / 2 else 1) *
                  (if s2 then 1 / 2 else 1) +
                (if s1 || s2 then ((1 / 2 : ℝ) ^ C) else 0)) := by
          apply Finset.sum_le_sum; intro d _
          apply Finset.sum_le_sum; intro s1 _
          apply Finset.sum_le_sum; intro s2 _
          exact mul_le_mul_of_nonneg_left (hbranch d s1 s2) (bernTripleProb_nonneg hp0 hp1 d s1 s2)
        refine le_trans hstep (le_of_eq ?_)
        simp only [Fintype.sum_bool, bernTripleProb, Bool.or_true, Bool.true_or, Bool.false_or,
          ↓reduceIte, Bool.false_eq_true]
        ring
      have hpoly := fifo_poly_supermartingale hp0 hp1
      have hphi_nn : 0 ≤ (1 / 2 : ℝ) ^ q.val := by positivity
      have h1 : ((1 / 2 : ℝ) ^ q.val) * ((1 - p / 2) ^ 2 * (1 + p)) ≤ (1 / 2 : ℝ) ^ q.val := by
        nlinarith
      have h2 : (2 * p - p ^ 2) * ((1 / 2 : ℝ) ^ C) ≤ 2 * p * ((1 / 2 : ℝ) ^ C) := by
        nlinarith [sq_nonneg p]
      change _ ≤ (1 / 2 : ℝ) ^ q.val + 2 * p * ((1 / 2 : ℝ) ^ C)
      linarith

/-- Pointwise 1-step potential drift bound for Supply-then-Demand (`nextStateSD`, `C ≥ 1`):
`E[Φ(nextStateSD s) | s] ≤ Φ(s) + 2 p · 2^{-C}` for EVERY state `s`. -/
theorem single_step_drift_SD {C : Nat} (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Option (Fin (C + 1))) :
    (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
      bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C s d s1 s2))
      ≤ fifoPotential C s + 2 * p * ((1 / 2 : ℝ) ^ C) := by
  have h2C_nn : 0 ≤ (1 / 2 : ℝ) ^ C := by positivity
  cases s with
  | none =>
    simp only [nextStateSD, fifoPotential, mul_one]
    rw [bernTripleProb_sum]
    nlinarith
  | some q =>
    by_cases hq0 : q.val = 0
    · have hle1 : ∀ d s1 s2,
          bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C (some q) d s1 s2) ≤
            bernTripleProb p d s1 s2 := fun d s1 s2 => by
        calc bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C (some q) d s1 s2)
            ≤ bernTripleProb p d s1 s2 * 1 :=
              mul_le_mul_of_nonneg_left (fifoPotential_le_one C _) (bernTripleProb_nonneg hp0 hp1 d s1 s2)
          _ = bernTripleProb p d s1 s2 := mul_one _
      have hsum : (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
          bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C (some q) d s1 s2)) ≤ 1 := by
        calc _ ≤ ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool, bernTripleProb p d s1 s2 := by
              apply Finset.sum_le_sum; intro d _
              apply Finset.sum_le_sum; intro s1 _
              apply Finset.sum_le_sum; intro s2 _
              exact hle1 d s1 s2
          _ = 1 := bernTripleProb_sum p
      have hphi0 : fifoPotential C (some q) = 1 := by simp [fifoPotential, hq0]
      rw [hphi0]; nlinarith
    · have hq1 : 1 ≤ q.val := Nat.pos_of_ne_zero hq0
      have hqC : q.val ≤ C := Nat.le_of_lt_succ q.isLt
      have hbranch : ∀ d s1 s2 : Bool,
          fifoPotential C (nextStateSD C (some q) d s1 s2) ≤
            ((1 / 2 : ℝ) ^ q.val) * (if d then 2 else 1) * (if s1 then 1 / 2 else 1) *
              (if s2 then 1 / 2 else 1) +
            (if d then 2 else 1) * (if s1 || s2 then (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ C) else 0) := by
        intro d s1 s2
        set qm := min C (q.val + (if s1 then 1 else 0) + (if s2 then 1 else 0))
        have hqm1 : 1 ≤ qm := le_min hC (by omega)
        have hqm_ne : qm ≠ 0 := by omega
        have hnext_eq : fifoPotential C (nextStateSD C (some q) d s1 s2) =
            ((1 / 2 : ℝ) ^ (qm - (if d then 1 else 0))) := by
          dsimp only [nextStateSD]
          change fifoPotential C (if qm = 0 ∧ d = true then none else some ⟨qm - (if d = true then 1 else 0), _⟩) = _
          simp only [hqm_ne, false_and, ↓reduceIte, fifoPotential]
        rw [hnext_eq]
        have hsub_qm : ((1 / 2 : ℝ) ^ (qm - (if d then 1 else 0))) =
            ((1 / 2 : ℝ) ^ qm) * (if d then 2 else 1) := by
          cases d with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have : qm = (qm - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ]
            ring
        rw [hsub_qm]
        set u := q.val + (if s1 then 1 else 0) + (if s2 then 1 else 0)
        have hu_pow : ((1 / 2 : ℝ) ^ u) =
            ((1 / 2 : ℝ) ^ q.val) * (if s1 then 1 / 2 else 1) * (if s2 then 1 / 2 else 1) := by
          dsimp only [u]; cases s1 <;> cases s2 <;> simp [pow_add, pow_one]
        have hqm_bound : ((1 / 2 : ℝ) ^ qm) ≤
            ((1 / 2 : ℝ) ^ u) + (if s1 || s2 then (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ C) else 0) := by
          cases s1 <;> cases s2
          · have hule : u ≤ C := by
              dsimp only [u]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            simp [qm, u, min_eq_right hule]
          all_goals
            simp only [Bool.or_true, Bool.true_or, ↓reduceIte]
            rcases le_total C u with hle | hle
            · have hqm_eq : qm = C := min_eq_left hle
              rw [hqm_eq]
              have hu_le_C2 : u ≤ C + 2 := by
                dsimp only [u]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
              have hpow_ge : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ C) ≤ (1 / 2 : ℝ) ^ u := by
                have h1 : ((1 / 2 : ℝ) ^ (C + 2)) ≤ (1 / 2 : ℝ) ^ u :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_le_C2
                have h2 : (1 / 2 : ℝ) ^ (C + 2) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ C) := by
                  rw [pow_add]; ring
                linarith
              linarith
            · have hqm_eq : qm = u := min_eq_right hle
              rw [hqm_eq]; linarith
        have hd_pos : (0 : ℝ) ≤ (if d then (2 : ℝ) else 1) := by cases d <;> norm_num
        have hmul := mul_le_mul_of_nonneg_right hqm_bound hd_pos
        rw [hu_pow] at hmul
        linarith
      have hsum_le :
          (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
            bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C (some q) d s1 s2)) ≤
          ((1 / 2 : ℝ) ^ q.val) * ((1 - p / 2) ^ 2 * (1 + p)) +
            (3 / 4 : ℝ) * (1 + p) * (2 * p - p ^ 2) * ((1 / 2 : ℝ) ^ C) := by
        have hstep :
            (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
              bernTripleProb p d s1 s2 * fifoPotential C (nextStateSD C (some q) d s1 s2)) ≤
            ∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
              bernTripleProb p d s1 s2 *
                (((1 / 2 : ℝ) ^ q.val) * (if d then 2 else 1) * (if s1 then 1 / 2 else 1) *
                  (if s2 then 1 / 2 else 1) +
                (if d then 2 else 1) * (if s1 || s2 then (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ C) else 0)) := by
          apply Finset.sum_le_sum; intro d _
          apply Finset.sum_le_sum; intro s1 _
          apply Finset.sum_le_sum; intro s2 _
          exact mul_le_mul_of_nonneg_left (hbranch d s1 s2) (bernTripleProb_nonneg hp0 hp1 d s1 s2)
        refine le_trans hstep (le_of_eq ?_)
        simp only [Fintype.sum_bool, bernTripleProb, Bool.or_true, Bool.true_or, Bool.false_or,
          ↓reduceIte, Bool.false_eq_true]
        ring
      have hpoly := fifo_poly_supermartingale hp0 hp1
      have hphi_nn : 0 ≤ (1 / 2 : ℝ) ^ q.val := by positivity
      have h1 : ((1 / 2 : ℝ) ^ q.val) * ((1 - p / 2) ^ 2 * (1 + p)) ≤ (1 / 2 : ℝ) ^ q.val := by
        nlinarith
      have hcoeff : (3 / 4 : ℝ) * (1 + p) * (2 * p - p ^ 2) ≤ 2 * p := by
        -- `2p - (3/4)(1+p)(2p - p^2) = (p/4) * (2 - 3p + 3p^2) = (p/4) * (3(p - 1/2)^2 + 5/4) ≥ 0`!
        have hsq : 0 ≤ 3 * (p - 1 / 2) ^ 2 + 5 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
        have hid : 2 * p - (3 / 4 : ℝ) * (1 + p) * (2 * p - p ^ 2) =
            (p / 4) * (3 * (p - 1 / 2) ^ 2 + 5 / 4) := by ring
        nlinarith
      have h2 : (3 / 4 : ℝ) * (1 + p) * (2 * p - p ^ 2) * ((1 / 2 : ℝ) ^ C) ≤
          2 * p * ((1 / 2 : ℝ) ^ C) :=
        mul_le_mul_of_nonneg_right hcoeff h2C_nn
      change _ ≤ (1 / 2 : ℝ) ^ q.val + 2 * p * ((1 / 2 : ℝ) ^ C)
      linarith

/-- Generic `M`-step potential telescoping lemma. -/
theorem expectedPotential_markovRun_le {C : Nat}
    {next : Option (Fin (C + 1)) → Bool → Bool → Bool → Option (Fin (C + 1))}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdrift : ∀ s : Option (Fin (C + 1)),
      (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
        bernTripleProb p d s1 s2 * fifoPotential C (next s d s1 s2))
        ≤ fifoPotential C s + 2 * p * ((1 / 2 : ℝ) ^ C))
    {μ₀ : Option (Fin (C + 1)) → ℝ} (hμ₀ : IsProbDist C μ₀) (M : Nat) :
    expectedPotential C (markovRun C next p M μ₀) ≤
      expectedPotential C μ₀ + 2 * (M : ℝ) * p * ((1 / 2 : ℝ) ^ C) := by
  induction M with
  | zero => simp [markovRun]
  | succ M ih =>
    have hdist : IsProbDist C (markovRun C next p M μ₀) := markovRun_isProbDist hp0 hp1 hμ₀ M
    dsimp only [markovRun]
    rw [expectedPotential_markovStep]
    have h1 :
        (∑ s : Option (Fin (C + 1)), markovRun C next p M μ₀ s *
          (∑ d : Bool, ∑ s1 : Bool, ∑ s2 : Bool,
            bernTripleProb p d s1 s2 * fifoPotential C (next s d s1 s2))) ≤
        ∑ s : Option (Fin (C + 1)), markovRun C next p M μ₀ s *
          (fifoPotential C s + 2 * p * ((1 / 2 : ℝ) ^ C)) := by
      apply Finset.sum_le_sum; intro s _
      exact mul_le_mul_of_nonneg_left (hdrift s) (hdist.1 s)
    have h2 :
        (∑ s : Option (Fin (C + 1)), markovRun C next p M μ₀ s *
          (fifoPotential C s + 2 * p * ((1 / 2 : ℝ) ^ C))) =
        expectedPotential C (markovRun C next p M μ₀) + 2 * p * ((1 / 2 : ℝ) ^ C) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdist.2, one_mul]
      rfl
    rw [Nat.cast_succ]
    linarith

/-- Warmup initial state distribution on `Option (Fin (C + 1))` after `W` Supply-only draws. -/
def warmupDist (C W : Nat) (p : ℝ) : Option (Fin (C + 1)) → ℝ
  | none => 0
  | some q => ∑ j ∈ Finset.range (W + 1), if min C j = q.val then binomPmf W p j else 0

theorem warmupDist_isProbDist (C W : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist C (warmupDist C W p) := by
  constructor
  · intro s
    cases s with
    | none => simp [warmupDist]
    | some q =>
      unfold warmupDist
      apply Finset.sum_nonneg; intro j _
      split_ifs
      · exact binomPmf_nonneg hp0 hp1 j
      · exact le_rfl
  · rw [Fintype.sum_option]
    simp only [warmupDist, zero_add]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (W + 1),
        (∑ q : Fin (C + 1), if min C j = q.val then binomPmf W p j else 0) = binomPmf W p j := by
      intro j _
      let q0 : Fin (C + 1) := ⟨min C j, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
      have hiff : ∀ q : Fin (C + 1), (min C j = q.val) ↔ q = q0 := fun q => by
        constructor
        · intro h; exact Fin.ext h.symm
        · rintro rfl; rfl
      simp_rw [hiff]
      simp
    rw [Finset.sum_congr rfl hinner, binomPmf_sum_eq_one]

theorem expectedPotential_warmupDist (C W : Nat) (p : ℝ) :
    expectedPotential C (warmupDist C W p) =
      ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j)) := by
  unfold expectedPotential
  rw [Fintype.sum_option]
  simp only [warmupDist, zero_mul, zero_add, fifoPotential]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  let q0 : Fin (C + 1) := ⟨min C j, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hiff : ∀ q : Fin (C + 1), (min C j = q.val) ↔ q = q0 := fun q => by
    constructor
    · intro h; exact Fin.ext h.symm
    · rintro rfl; rfl
  have hterm : ∀ q : Fin (C + 1),
      (if min C j = q.val then binomPmf W p j else 0) * ((1 / 2 : ℝ) ^ q.val) =
      if q = q0 then binomPmf W p j * ((1 / 2 : ℝ) ^ (min C j)) else 0 := by
    intro q
    by_cases hq : q = q0
    · subst hq; simp [q0]
    · have hne : min C j ≠ q.val := fun h => hq (Fin.ext h.symm)
      simp [hq, hne]
  simp_rw [hterm]
  simp

/-! ## Section 4: Single-Coset, Single-Level & Combined Two-Level Theorems (`#105` Explicit `2^{a_2} + 2^{a_3}`) -/

/-- Exact single-coset underflow probability after Supply-only warmup + `M` Demand steps
(Demand-then-Supply semantics). -/
theorem fifo_single_coset_underflow_DS {C a M : Nat} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hplb : (17 / 20 : ℝ) / (2 : ℝ) ^ a ≤ p) :
    markovRun C (nextStateDS C) p M (warmupDist C (warmupDraws C a) p) none ≤
      (2 + 2 * (M : ℝ) * p) * ((1 / 2 : ℝ) ^ C) := by
  have hdist0 := warmupDist_isProbDist C (warmupDraws C a) hp0 hp1
  have hdistM := markovRun_isProbDist (next := nextStateDS C) hp0 hp1 hdist0 M
  have h1 := underflow_le_expectedPotential hdistM.1
  have h2 := expectedPotential_markovRun_le hp0 hp1 (single_step_drift_DS hp0 hp1) hdist0 M
  have h3 : expectedPotential C (warmupDist C (warmupDraws C a) p) ≤ 2 * ((1 / 2 : ℝ) ^ C) := by
    rw [expectedPotential_warmupDist]
    exact warmup_potential_le hp0 hp1 hplb
  linarith

/-- Exact single-coset underflow probability after Supply-only warmup + `M` Demand steps
(Supply-then-Demand semantics, `C ≥ 1`). -/
theorem fifo_single_coset_underflow_SD {C a M : Nat} (hC : 1 ≤ C) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hplb : (17 / 20 : ℝ) / (2 : ℝ) ^ a ≤ p) :
    markovRun C (nextStateSD C) p M (warmupDist C (warmupDraws C a) p) none ≤
      (2 + 2 * (M : ℝ) * p) * ((1 / 2 : ℝ) ^ C) := by
  have hdist0 := warmupDist_isProbDist C (warmupDraws C a) hp0 hp1
  have hdistM := markovRun_isProbDist (next := nextStateSD C) hp0 hp1 hdist0 M
  have h1 := underflow_le_expectedPotential hdistM.1
  have h2 := expectedPotential_markovRun_le hp0 hp1 (single_step_drift_SD hC hp0 hp1) hdist0 M
  have h3 : expectedPotential C (warmupDist C (warmupDraws C a) p) ≤ 2 * ((1 / 2 : ℝ) ^ C) := by
    rw [expectedPotential_warmupDist]
    exact warmup_potential_le hp0 hp1 hplb
  linarith

/-- Single FIFO level union bound across all `2^a` cosets:
`∑_{c ∈ Fin (2^a)} Pr[underflow in c] ≤ (2 M + 2 · 2^a) · 2^{-C}`. -/
theorem fifo_single_level_union_bound {C a M : Nat}
    {p : Fin (2 ^ a) → ℝ}
    (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (hsum : ∑ c : Fin (2 ^ a), p c = 1)
    (hplb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a ≤ p c) :
    ∑ c : Fin (2 ^ a),
      markovRun C (nextStateDS C) (p c) M (warmupDist C (warmupDraws C a) (p c)) none
      ≤ (2 * (M : ℝ) + 2 * ((2 : ℝ) ^ a)) * ((1 / 2 : ℝ) ^ C) := by
  calc ∑ c : Fin (2 ^ a),
        markovRun C (nextStateDS C) (p c) M (warmupDist C (warmupDraws C a) (p c)) none
      ≤ ∑ c : Fin (2 ^ a), (2 + 2 * (M : ℝ) * p c) * ((1 / 2 : ℝ) ^ C) :=
        Finset.sum_le_sum fun c _ => fifo_single_coset_underflow_DS (hp0 c) (hp1 c) (hplb c)
    _ = (∑ c : Fin (2 ^ a), (2 + 2 * (M : ℝ) * p c)) * ((1 / 2 : ℝ) ^ C) := by
        rw [Finset.sum_mul]
    _ = (2 * ((2 : ℝ) ^ a) + 2 * (M : ℝ) * (∑ c : Fin (2 ^ a), p c)) * ((1 / 2 : ℝ) ^ C) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring
    _ = (2 * (M : ℝ) + 2 * ((2 : ℝ) ^ a)) * ((1 / 2 : ℝ) ^ C) := by
        rw [hsum, mul_one]; ring

/-- **Combined Two-Stream FIFO Warmup + Gambler's Ruin Theorem (`twoStreamFifo_warmup_and_ruin`):**
Explicitly uses `2 (2^{a_2} + 2^{a_3})` without assuming `a_2 = a_3` (`#105` hygiene tip!). -/
theorem twoStreamFifo_warmup_and_ruin {C a2 a3 M2 M3 : Nat}
    {p2 : Fin (2 ^ a2) → ℝ} {p3 : Fin (2 ^ a3) → ℝ}
    (hp2_0 : ∀ c, 0 ≤ p2 c) (hp2_1 : ∀ c, p2 c ≤ 1)
    (hp2_sum : ∑ c : Fin (2 ^ a2), p2 c = 1)
    (hp2_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a2 ≤ p2 c)
    (hp3_0 : ∀ c, 0 ≤ p3 c) (hp3_1 : ∀ c, p3 c ≤ 1)
    (hp3_sum : ∑ c : Fin (2 ^ a3), p3 c = 1)
    (hp3_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a3 ≤ p3 c) :
    (∑ c : Fin (2 ^ a2),
        markovRun C (nextStateDS C) (p2 c) M2 (warmupDist C (warmupDraws C a2) (p2 c)) none) +
    (∑ c : Fin (2 ^ a3),
        markovRun C (nextStateDS C) (p3 c) M3 (warmupDist C (warmupDraws C a3) (p3 c)) none)
      ≤ (2 * ((M2 : ℝ) + (M3 : ℝ)) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) := by
  have h2 := fifo_single_level_union_bound hp2_0 hp2_1 hp2_sum hp2_lb (C := C) (M := M2)
  have h3 := fifo_single_level_union_bound hp3_0 hp3_1 hp3_sum hp3_lb (C := C) (M := M3)
  linarith

/-- Steady-state two-level corollary (`M_2 = N_1`, `M_3 = 3 N_1`, explicit `2 (2^{a_2} + 2^{a_3})`). -/
theorem twoStreamFifo_steady_state {C a2 a3 N1 : Nat}
    {p2 : Fin (2 ^ a2) → ℝ} {p3 : Fin (2 ^ a3) → ℝ}
    (hp2_0 : ∀ c, 0 ≤ p2 c) (hp2_1 : ∀ c, p2 c ≤ 1)
    (hp2_sum : ∑ c : Fin (2 ^ a2), p2 c = 1)
    (hp2_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a2 ≤ p2 c)
    (hp3_0 : ∀ c, 0 ≤ p3 c) (hp3_1 : ∀ c, p3 c ≤ 1)
    (hp3_sum : ∑ c : Fin (2 ^ a3), p3 c = 1)
    (hp3_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a3 ≤ p3 c) :
    (∑ c : Fin (2 ^ a2),
        markovRun C (nextStateDS C) (p2 c) N1 (warmupDist C (warmupDraws C a2) (p2 c)) none) +
    (∑ c : Fin (2 ^ a3),
        markovRun C (nextStateDS C) (p3 c) (3 * N1) (warmupDist C (warmupDraws C a3) (p3 c)) none)
      ≤ (8 * (N1 : ℝ) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) := by
  have h := twoStreamFifo_warmup_and_ruin hp2_0 hp2_1 hp2_sum hp2_lb hp3_0 hp3_1 hp3_sum hp3_lb
    (C := C) (M2 := N1) (M3 := 3 * N1)
  have heq : (2 * ((N1 : ℝ) + ((3 * N1 : Nat) : ℝ)) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) =
      8 * (N1 : ℝ) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3) := by
    push_cast; ring
  rwa [heq] at h

/-- Multi-run FIFO underflow union bound across `n_runs` independent prime/trial runs
(explicit `2 (2^{a_2} + 2^{a_3})`, sound even under global `.failure` abort!). -/
theorem twoStreamFifo_multi_run_bound {C a2 a3 n_runs : Nat}
    {N1_per_run : Fin n_runs → Nat} {fail_per_run : Fin n_runs → ℝ}
    (hrun : ∀ r : Fin n_runs,
      fail_per_run r ≤ (8 * (N1_per_run r : ℝ) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C)) :
    ∑ r : Fin n_runs, fail_per_run r ≤
      (8 * (∑ r : Fin n_runs, (N1_per_run r : ℝ)) +
        2 * (n_runs : ℝ) * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) := by
  calc ∑ r : Fin n_runs, fail_per_run r
      ≤ ∑ r : Fin n_runs,
          (8 * (N1_per_run r : ℝ) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) :=
        Finset.sum_le_sum fun r _ => hrun r
    _ = (∑ r : Fin n_runs, (8 * (N1_per_run r : ℝ) + 2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3))) *
          ((1 / 2 : ℝ) ^ C) := by rw [Finset.sum_mul]
    _ = (8 * (∑ r : Fin n_runs, (N1_per_run r : ℝ)) +
          2 * (n_runs : ℝ) * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Full-cascade two-level corollary including Level 3 serving Level 2's warmup draws
(`M_2 = N_1`, `M_3 = 3 N_1 + warmupDraws C a_2`). -/
theorem twoStreamFifo_with_lvl2_warmup_demand {C a2 a3 N1 : Nat}
    {p2 : Fin (2 ^ a2) → ℝ} {p3 : Fin (2 ^ a3) → ℝ}
    (hp2_0 : ∀ c, 0 ≤ p2 c) (hp2_1 : ∀ c, p2 c ≤ 1)
    (hp2_sum : ∑ c : Fin (2 ^ a2), p2 c = 1)
    (hp2_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a2 ≤ p2 c)
    (hp3_0 : ∀ c, 0 ≤ p3 c) (hp3_1 : ∀ c, p3 c ≤ 1)
    (hp3_sum : ∑ c : Fin (2 ^ a3), p3 c = 1)
    (hp3_lb : ∀ c, (17 / 20 : ℝ) / (2 : ℝ) ^ a3 ≤ p3 c) :
    (∑ c : Fin (2 ^ a2),
        markovRun C (nextStateDS C) (p2 c) N1 (warmupDist C (warmupDraws C a2) (p2 c)) none) +
    (∑ c : Fin (2 ^ a3),
        markovRun C (nextStateDS C) (p3 c) (3 * N1 + warmupDraws C a2)
          (warmupDist C (warmupDraws C a3) (p3 c)) none)
      ≤ (8 * (N1 : ℝ) + (4 * ((C : ℝ) + 10) + 2) * ((2 : ℝ) ^ a2) + 2 * ((2 : ℝ) ^ a3)) *
          ((1 / 2 : ℝ) ^ C) := by
  have h := twoStreamFifo_warmup_and_ruin hp2_0 hp2_1 hp2_sum hp2_lb hp3_0 hp3_1 hp3_sum hp3_lb
    (C := C) (M2 := N1) (M3 := 3 * N1 + warmupDraws C a2)
  have heq :
      2 * ((N1 : ℝ) + ((3 * N1 + warmupDraws C a2 : Nat) : ℝ)) +
        2 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3) =
      8 * (N1 : ℝ) + (4 * ((C : ℝ) + 10) + 2) * ((2 : ℝ) ^ a2) + 2 * ((2 : ℝ) ^ a3) := by
    unfold warmupDraws
    push_cast; ring
  rwa [heq] at h

/-- **Heavy-Tower Supply-Only Warmup Potential Bound (`C = 80`, `p_c ≥ (61/100) · 2^{-a}`, ZERO `Real.exp`!):**
Accounts rigorously for Heavy `m = 2` density distortion `K_2 ≤ 1.45` (`p_2(C_c) ≥ 0.6157 · 2^{-a_2}`
across ALL `40 ≤ k ≤ 65`) with zero change to `W_warm = 2 (80 + 10) · 2^a = 180 · 2^a`! -/
theorem warmup_potential_le_heavy {a : Nat} (ha : 4 ≤ a) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hplb : (61 / 100 : ℝ) / (2 : ℝ) ^ a ≤ p) :
    ∑ j ∈ Finset.range (warmupDraws 80 a + 1),
      binomPmf (warmupDraws 80 a) p j * ((1 / 2 : ℝ) ^ (min 80 j))
      ≤ 7 * ((1 / 2 : ℝ) ^ 80) := by
  set W := warmupDraws 80 a
  have hstep1 :
      ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ (min 80 j)) ≤
        ((1 / 2 : ℝ) ^ 80) + (1 - p / 2) ^ W := by
    have hpt : ∀ j ∈ Finset.range (W + 1),
        binomPmf W p j * ((1 / 2 : ℝ) ^ (min 80 j)) ≤
          binomPmf W p j * ((1 / 2 : ℝ) ^ 80) + binomPmf W p j * ((1 / 2 : ℝ) ^ j) := by
      intro j _
      have hmin : ((1 / 2 : ℝ) ^ (min 80 j)) ≤ (1 / 2 : ℝ) ^ 80 + (1 / 2 : ℝ) ^ j := by
        rcases le_total 80 j with hle | hle
        · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity]
        · rw [min_eq_right hle]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 80 by positivity]
      calc binomPmf W p j * ((1 / 2 : ℝ) ^ (min 80 j))
          ≤ binomPmf W p j * ((1 / 2 : ℝ) ^ 80 + (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hmin (binomPmf_nonneg hp0 hp1 j)
        _ = binomPmf W p j * ((1 / 2 : ℝ) ^ 80) + binomPmf W p j * ((1 / 2 : ℝ) ^ j) := by ring
    calc ∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ (min 80 j))
        ≤ ∑ j ∈ Finset.range (W + 1),
            (binomPmf W p j * ((1 / 2 : ℝ) ^ 80) + binomPmf W p j * ((1 / 2 : ℝ) ^ j)) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (W + 1), binomPmf W p j) * ((1 / 2 : ℝ) ^ 80) +
          (∑ j ∈ Finset.range (W + 1), binomPmf W p j * ((1 / 2 : ℝ) ^ j)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ((1 / 2 : ℝ) ^ 80) + (1 - p / 2) ^ W := by
          rw [binomPmf_sum_eq_one, one_mul, binom_mgf_half]
  -- Pure-polynomial block bound: `(1 + p/2)^{2^a} ≥ 1348/1000`, and `(1348/1000)^180 * 6 ≥ 2^80`!
  set k := 2 ^ a
  set x := p / 2
  have hx0 : 0 ≤ x := by positivity
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by
    have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    exact_mod_cast this
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hkx : (61 / 200 : ℝ) ≤ (k : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hplb h2a_pos.le
    rw [mul_div_cancel₀ _ h2a_pos.ne'] at hmul
    have hk_eq : (k : ℝ) = (2 : ℝ) ^ a := by push_cast [k]; rfl
    rw [hk_eq]; dsimp only [x]; linarith
  have hbern := one_add_pow_ge_quad hx0 k
  have hratio : (15 / 32 : ℝ) * (((k : ℝ) * x) ^ 2) ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 := by
    have hcoeff : (15 / 32 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
    calc (15 / 32 : ℝ) * (((k : ℝ) * x) ^ 2)
        = ((15 / 32 : ℝ) * (k : ℝ) ^ 2) * x ^ 2 := by ring
      _ ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
  have hkx2 : (61 / 200 : ℝ) ^ 2 ≤ ((k : ℝ) * x) ^ 2 := by nlinarith
  have hbase_ge : (1348 / 1000 : ℝ) ≤ (1 + x) ^ k := by linarith
  have hprod : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
    rw [← mul_pow]
    have h1x2 : (1 - x) * (1 + x) ≤ 1 := by dsimp only [x]; nlinarith
    have hnn : 0 ≤ (1 - x) * (1 + x) := by dsimp only [x]; nlinarith
    exact le_trans (pow_le_pow_left₀ hnn h1x2 k) (by norm_num)
  have hblock : (1 - x) ^ k ≤ (1000 / 1348 : ℝ) := by
    have h1xk_nn : 0 ≤ (1 - x) ^ k := pow_nonneg (by dsimp only [x]; linarith) k
    have hmul := le_trans (mul_le_mul_of_nonneg_left hbase_ge h1xk_nn) hprod
    linarith
  have hstep2 : (1 - x) ^ W ≤ 6 * ((1 / 2 : ℝ) ^ 80) := by
    have hW : W = k * 180 := by unfold W warmupDraws k; ring
    rw [hW, pow_mul]
    have hpow := pow_le_pow_left₀ (pow_nonneg (by dsimp only [x]; linarith) k) hblock 180
    have hnum : (1000 / 1348 : ℝ) ^ 180 ≤ 6 * ((1 / 2 : ℝ) ^ 80) := by norm_num
    exact le_trans hpow hnum
  linarith

/-- Heavy-tower two-level FIFO warmup + ruin bound (`C = 80`, `a_2, a_3 ≥ 4`, `p_c ≥ 61/100 · 2^{-a}`,
explicit `7 (2^{a_2} + 2^{a_3})`, ZERO `Real.exp`!). -/
theorem twoStreamFifo_warmup_and_ruin_heavy {a2 a3 M2 M3 : Nat} (ha2 : 4 ≤ a2) (ha3 : 4 ≤ a3)
    {p2 : Fin (2 ^ a2) → ℝ} {p3 : Fin (2 ^ a3) → ℝ}
    (hp2_0 : ∀ c, 0 ≤ p2 c) (hp2_1 : ∀ c, p2 c ≤ 1)
    (hp2_sum : ∑ c : Fin (2 ^ a2), p2 c = 1)
    (hp2_lb : ∀ c, (61 / 100 : ℝ) / (2 : ℝ) ^ a2 ≤ p2 c)
    (hp3_0 : ∀ c, 0 ≤ p3 c) (hp3_1 : ∀ c, p3 c ≤ 1)
    (hp3_sum : ∑ c : Fin (2 ^ a3), p3 c = 1)
    (hp3_lb : ∀ c, (61 / 100 : ℝ) / (2 : ℝ) ^ a3 ≤ p3 c) :
    (∑ c : Fin (2 ^ a2),
        markovRun 80 (nextStateDS 80) (p2 c) M2 (warmupDist 80 (warmupDraws 80 a2) (p2 c)) none) +
    (∑ c : Fin (2 ^ a3),
        markovRun 80 (nextStateDS 80) (p3 c) M3 (warmupDist 80 (warmupDraws 80 a3) (p3 c)) none)
      ≤ (2 * ((M2 : ℝ) + (M3 : ℝ)) + 7 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ 80) := by
  have hsingle : ∀ {a M : Nat} (ha : 4 ≤ a) {p : Fin (2 ^ a) → ℝ},
      (∀ c, 0 ≤ p c) → (∀ c, p c ≤ 1) → (∑ c : Fin (2 ^ a), p c = 1) →
      (∀ c, (61 / 100 : ℝ) / (2 : ℝ) ^ a ≤ p c) →
      ∑ c : Fin (2 ^ a),
        markovRun 80 (nextStateDS 80) (p c) M (warmupDist 80 (warmupDraws 80 a) (p c)) none
        ≤ (2 * (M : ℝ) + 7 * ((2 : ℝ) ^ a)) * ((1 / 2 : ℝ) ^ 80) := by
    intro a M ha p h0 h1 hsum hlb
    have hcos : ∀ c : Fin (2 ^ a),
        markovRun 80 (nextStateDS 80) (p c) M (warmupDist 80 (warmupDraws 80 a) (p c)) none
          ≤ (7 + 2 * (M : ℝ) * p c) * ((1 / 2 : ℝ) ^ 80) := by
      intro c
      have hd0 := warmupDist_isProbDist 80 (warmupDraws 80 a) (h0 c) (h1 c)
      have hdM := markovRun_isProbDist (next := nextStateDS 80) (h0 c) (h1 c) hd0 M
      have hu := underflow_le_expectedPotential hdM.1
      have hrun := expectedPotential_markovRun_le (h0 c) (h1 c) (single_step_drift_DS (h0 c) (h1 c)) hd0 M
      have hw : expectedPotential 80 (warmupDist 80 (warmupDraws 80 a) (p c)) ≤
          7 * ((1 / 2 : ℝ) ^ 80) := by
        rw [expectedPotential_warmupDist]
        exact warmup_potential_le_heavy ha (h0 c) (h1 c) (hlb c)
      linarith
    calc ∑ c : Fin (2 ^ a), _
        ≤ ∑ c : Fin (2 ^ a), (7 + 2 * (M : ℝ) * p c) * ((1 / 2 : ℝ) ^ 80) :=
          Finset.sum_le_sum fun c _ => hcos c
      _ = (∑ c : Fin (2 ^ a), (7 + 2 * (M : ℝ) * p c)) * ((1 / 2 : ℝ) ^ 80) := by
          rw [Finset.sum_mul]
      _ = (7 * ((2 : ℝ) ^ a) + 2 * (M : ℝ) * (∑ c : Fin (2 ^ a), p c)) * ((1 / 2 : ℝ) ^ 80) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
      _ = (2 * (M : ℝ) + 7 * ((2 : ℝ) ^ a)) * ((1 / 2 : ℝ) ^ 80) := by
          rw [hsum, mul_one]; ring
  have h2 := hsingle ha2 hp2_0 hp2_1 hp2_sum hp2_lb (M := M2)
  have h3 := hsingle ha3 hp3_0 hp3_1 hp3_sum hp3_lb (M := M3)
  linarith

/-- Full-cascade Heavy-tower two-level corollary including Level 3 serving Level 2's warmup draws
(`C = 80`, `M_2 = N_1`, `M_3 = 3 N_1 + warmupDraws 80 a_2 = 3 N_1 + 180 · 2^{a_2}`,
`p_c ≥ 61/100 · 2^{-a_m}`):
total per-run underflow ruin is `≤ (8 N_1 + 367 · 2^{a_2} + 7 · 2^{a_3}) · 2^{-80}`! -/
theorem twoStreamFifo_with_lvl2_warmup_demand_heavy {a2 a3 N1 : Nat} (ha2 : 4 ≤ a2) (ha3 : 4 ≤ a3)
    {p2 : Fin (2 ^ a2) → ℝ} {p3 : Fin (2 ^ a3) → ℝ}
    (hp2_0 : ∀ c, 0 ≤ p2 c) (hp2_1 : ∀ c, p2 c ≤ 1)
    (hp2_sum : ∑ c : Fin (2 ^ a2), p2 c = 1)
    (hp2_lb : ∀ c, (61 / 100 : ℝ) / (2 : ℝ) ^ a2 ≤ p2 c)
    (hp3_0 : ∀ c, 0 ≤ p3 c) (hp3_1 : ∀ c, p3 c ≤ 1)
    (hp3_sum : ∑ c : Fin (2 ^ a3), p3 c = 1)
    (hp3_lb : ∀ c, (61 / 100 : ℝ) / (2 : ℝ) ^ a3 ≤ p3 c) :
    (∑ c : Fin (2 ^ a2),
        markovRun 80 (nextStateDS 80) (p2 c) N1 (warmupDist 80 (warmupDraws 80 a2) (p2 c)) none) +
    (∑ c : Fin (2 ^ a3),
        markovRun 80 (nextStateDS 80) (p3 c) (3 * N1 + warmupDraws 80 a2)
          (warmupDist 80 (warmupDraws 80 a3) (p3 c)) none)
      ≤ (8 * (N1 : ℝ) + 367 * ((2 : ℝ) ^ a2) + 7 * ((2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ 80) := by
  have h := twoStreamFifo_warmup_and_ruin_heavy ha2 ha3 hp2_0 hp2_1 hp2_sum hp2_lb
    hp3_0 hp3_1 hp3_sum hp3_lb (M2 := N1) (M3 := 3 * N1 + warmupDraws 80 a2)
  have heq :
      2 * ((N1 : ℝ) + ((3 * N1 + warmupDraws 80 a2 : Nat) : ℝ)) +
        7 * ((2 : ℝ) ^ a2 + (2 : ℝ) ^ a3) =
      8 * (N1 : ℝ) + 367 * ((2 : ℝ) ^ a2) + 7 * ((2 : ℝ) ^ a3) := by
    unfold warmupDraws
    push_cast; ring
  rwa [heq] at h

/-- Multi-run union bound with explicit per-level warmup-demand coefficients `c2, c3`
(instantiates Light `(C = 88, c2 = 394, c3 = 2)` and Heavy `(C = 80, c2 = 367, c3 = 7)`). -/
theorem twoStreamFifo_multi_run_bound_full {C a2 a3 n_runs : Nat} {c2 c3 : ℝ}
    {N1_per_run : Fin n_runs → Nat} {fail_per_run : Fin n_runs → ℝ}
    (hrun : ∀ r : Fin n_runs,
      fail_per_run r ≤ (8 * (N1_per_run r : ℝ) + c2 * ((2 : ℝ) ^ a2) + c3 * ((2 : ℝ) ^ a3)) *
        ((1 / 2 : ℝ) ^ C)) :
    ∑ r : Fin n_runs, fail_per_run r ≤
      (8 * (∑ r : Fin n_runs, (N1_per_run r : ℝ)) +
        (n_runs : ℝ) * (c2 * ((2 : ℝ) ^ a2) + c3 * ((2 : ℝ) ^ a3))) * ((1 / 2 : ℝ) ^ C) := by
  calc ∑ r : Fin n_runs, fail_per_run r
      ≤ ∑ r : Fin n_runs,
          (8 * (N1_per_run r : ℝ) + c2 * ((2 : ℝ) ^ a2) + c3 * ((2 : ℝ) ^ a3)) * ((1 / 2 : ℝ) ^ C) :=
        Finset.sum_le_sum fun r _ => hrun r
    _ = (∑ r : Fin n_runs,
          (8 * (N1_per_run r : ℝ) + (c2 * ((2 : ℝ) ^ a2) + c3 * ((2 : ℝ) ^ a3)))) *
          ((1 / 2 : ℝ) ^ C) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _; ring
    _ = (8 * (∑ r : Fin n_runs, (N1_per_run r : ℝ)) +
          (n_runs : ℝ) * (c2 * ((2 : ℝ) ^ a2) + c3 * ((2 : ℝ) ^ a3))) * ((1 / 2 : ℝ) ^ C) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

end

end Submission.Math.TwoStreamFifo
