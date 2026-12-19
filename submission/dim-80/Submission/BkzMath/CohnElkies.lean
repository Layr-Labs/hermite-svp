import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import Submission.BkzMath.Theta3Enum

/-!
# Self-Contained Cohn–Elkies (2003) Laguerre–Gaussian Hermite Constant Bounds

Proves upper bounds on Hermite's constant `γ_{2m}` for even dimensions `d = 2m ≥ 2`
via exact integer-polynomial Sum-of-Squares (Markov–Lukács) certificates over
Laguerre–Gaussian eigenfunctions `L̃_k^{m-1}(2π ‖x‖²) exp(-π ‖x‖²)`:

1. `List ℤ` polynomial arithmetic and `D² H(t) = A(t)² + t B(t)² + R(t)` (`R_j ≥ 0`)
   certificate verification (pure integer kernel arithmetic via `decide`).
2. Negative-binomial and generalized Laguerre generating function
   `∑_{k=0}^∞ (L̃_k^{m-1}(u) / k!) x^k = (1 - x)^{-m} exp(-u x / (1 - x))` (`|x| < 1`).
3. Inductive `d`-dimensional Gaussian Poisson summation for upper-triangular bases `R`
   (built directly on Mathlib's 1D `Complex.tsum_exp_neg_quadratic`).
4. Term-by-term extraction (via `tsum_comm` and power-series coefficient uniqueness) and
   `cohnElkies_upperTriangular_of_cert`.

Zero external unlicensed code, zero `sorry`, zero `native_decide`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 250000

namespace HermiteSVP.Bkz.CohnElkies

open scoped BigOperators Nat Real
open Complex

/-! ## Section 1: Exact Integer Polynomial Arithmetic & SOS Checker -/

/-- Horner evaluation of a low-to-high integer coefficient list at a real `x`. -/
def polyEvalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: ps, x => (a : ℝ) + x * polyEvalZ ps x

def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], qs => qs
  | ps, [] => ps
  | a :: ps, b :: qs => (a + b) :: polyAddZ ps qs

def polyScaleZ (c : ℤ) (ps : List ℤ) : List ℤ :=
  ps.map (c * ·)

def polySubZ (ps qs : List ℤ) : List ℤ :=
  polyAddZ ps (polyScaleZ (-1) qs)

def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: ps, qs => polyAddZ (polyScaleZ a qs) (0 :: polyMulZ ps qs)

/-- Returns `q0^(P.length - 1) * P((p0 + t) / q0)` as a polynomial in `t`. -/
def polyShiftScaleZ (p0 q0 : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: ps => polyAddZ [a * q0 ^ ps.length] (polyMulZ [p0, 1] (polyShiftScaleZ p0 q0 ps))

def polyAllNonneg (ps : List ℤ) : Bool :=
  ps.all (fun a => decide (0 ≤ a))

def polyHeadPos : List ℤ → Bool
  | [] => false
  | a :: _ => decide (0 < a)

def polyConst (ps : List ℤ) : ℤ :=
  match ps with
  | [] => 0
  | a :: _ => a

/-- Scaled generalized Laguerre polynomial `L̃_k^{m-1}(u) = k! L_k^{m-1}(u) ∈ ℤ[u]`. -/
def lagPolyZ (m k : ℕ) : List ℤ :=
  (List.range (k + 1)).map fun j =>
    let coeff : ℤ := ((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℤ)
    if j % 2 = 0 then coeff else -coeff

def buildLaguerrePairAux (m : ℕ) : ℕ → List ℤ → List ℤ × List ℤ
  | _, [] => ([], [])
  | k, c :: rest =>
    let (pr, qr) := buildLaguerrePairAux m (k + 1) rest
    let lk := lagPolyZ m k
    let p' := polyAddZ (polyScaleZ c lk) pr
    let c' := if k % 2 = 0 then c else -c
    let q' := polyAddZ (polyScaleZ c' lk) qr
    (p', q')

def buildLaguerrePair (m : ℕ) (cs : List ℤ) : List ℤ × List ℤ :=
  buildLaguerrePairAux m 0 cs

def sosDiff (shift : ℕ) (H A B : List ℤ) : List ℤ :=
  let d2 : ℤ := (2 : ℤ) ^ (2 * shift)
  polySubZ (polyScaleZ d2 H) (polyAddZ (polyMulZ A A) (0 :: polyMulZ B B))

/-- Purely decidable check for a Cohn–Elkies integer SOS certificate in dimension `2m`. -/
def ceCertCheck (m p0 q0 b1 b2 : ℕ) (cs A1 B1 A2 B2 : List ℤ) : Bool :=
  let (P, Q) := buildLaguerrePair m cs
  let p0v := polyConst P
  let q0v := polyConst Q
  let H1 := polyScaleZ (-1) (polyShiftScaleZ (p0 : ℤ) (q0 : ℤ) P)
  let diff1 := sosDiff b1 H1 A1 B1
  let diff2 := sosDiff b2 Q A2 B2
  decide (0 < p0v) && decide (p0v ≤ q0v) &&
    polyAllNonneg diff1 && polyHeadPos diff1 && polyAllNonneg diff2

private theorem polyEvalZ_zero (ps : List ℤ) : polyEvalZ ps 0 = (polyConst ps : ℝ) := by
  cases ps <;> simp [polyEvalZ, polyConst]

private theorem polyEvalZ_add (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (polyAddZ ps qs) x = polyEvalZ ps x + polyEvalZ qs x := by
  induction ps generalizing qs with
  | nil => simp [polyAddZ, polyEvalZ]
  | cons a ps ih =>
    cases qs with
    | nil => simp [polyAddZ, polyEvalZ]
    | cons b qs =>
      simp only [polyAddZ, polyEvalZ, Int.cast_add, ih qs]
      ring

private theorem polyEvalZ_scale (c : ℤ) (ps : List ℤ) (x : ℝ) :
    polyEvalZ (polyScaleZ c ps) x = (c : ℝ) * polyEvalZ ps x := by
  induction ps with
  | nil => simp [polyScaleZ, polyEvalZ]
  | cons a ps ih =>
    simp only [polyScaleZ] at ih ⊢
    simp only [List.map_cons, polyEvalZ, Int.cast_mul, ih]
    ring

private theorem polyEvalZ_sub (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (polySubZ ps qs) x = polyEvalZ ps x - polyEvalZ qs x := by
  simp only [polySubZ, polyEvalZ_add, polyEvalZ_scale, Int.cast_neg, Int.cast_one]
  ring

private theorem polyEvalZ_mul (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (polyMulZ ps qs) x = polyEvalZ ps x * polyEvalZ qs x := by
  induction ps with
  | nil => simp [polyMulZ, polyEvalZ]
  | cons a ps ih =>
    simp only [polyMulZ, polyEvalZ_add, polyEvalZ_scale, polyEvalZ, Int.cast_zero, zero_add, ih]
    ring

private theorem polyEvalZ_append (ps qs : List ℤ) (x : ℝ) :
    polyEvalZ (ps ++ qs) x = polyEvalZ ps x + x ^ ps.length * polyEvalZ qs x := by
  induction ps with
  | nil => simp [polyEvalZ]
  | cons a ps ih =>
    simp only [List.cons_append, List.length_cons, polyEvalZ, ih, pow_succ']
    ring

private theorem polyEvalZ_shiftScale (p0 q0 : ℤ) (ps : List ℤ) (t : ℝ) (hq : (q0 : ℝ) ≠ 0) :
    polyEvalZ (polyShiftScaleZ p0 q0 ps) t =
      (q0 : ℝ) ^ (ps.length - 1) * polyEvalZ ps (((p0 : ℝ) + t) / (q0 : ℝ)) := by
  induction ps with
  | nil => simp [polyShiftScaleZ, polyEvalZ]
  | cons a ps ih =>
    cases ps with
    | nil => simp [polyShiftScaleZ, polyEvalZ]
    | cons b qs =>
      simp only [polyShiftScaleZ, polyEvalZ_add, polyEvalZ_mul, polyEvalZ, List.length_cons,
        Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_one, mul_zero, add_zero, mul_one] at ih ⊢
      rw [ih]
      have hpow : (q0 : ℝ) ^ (qs.length + 1) = (q0 : ℝ) * (q0 : ℝ) ^ qs.length := pow_succ' _ _
      rw [hpow]
      field_simp [hq]

private theorem polyEvalZ_nonneg_of_allNonneg {ps : List ℤ} (h : polyAllNonneg ps = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyEvalZ ps x := by
  induction ps with
  | nil => simp [polyEvalZ]
  | cons a ps ih =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polyEvalZ]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    exact add_nonneg ha (mul_nonneg hx (ih h.2))

private theorem polyEvalZ_pos_of_posConst {ps : List ℤ}
    (ha : polyAllNonneg ps = true) (hp : polyHeadPos ps = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < polyEvalZ ps x := by
  cases ps with
  | nil => simp [polyHeadPos] at hp
  | cons a ps =>
    simp only [polyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [polyHeadPos, decide_eq_true_eq] at hp
    simp only [polyEvalZ]
    have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hp
    have hps' : 0 ≤ polyEvalZ ps x := polyEvalZ_nonneg_of_allNonneg ha.2 hx
    nlinarith

private theorem sos_nonneg {shift : ℕ} {H A B : List ℤ}
    (h : polyAllNonneg (sosDiff shift H A B) = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ polyEvalZ H t := by
  have hd := polyEvalZ_nonneg_of_allNonneg h ht
  simp only [sosDiff, polyEvalZ_sub, polyEvalZ_scale, polyEvalZ_add, polyEvalZ_mul, polyEvalZ,
    Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_add] at hd
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * shift) := by positivity
  have hsq : 0 ≤ polyEvalZ A t * polyEvalZ A t + t * (polyEvalZ B t * polyEvalZ B t) :=
    add_nonneg (mul_self_nonneg _) (mul_nonneg ht (mul_self_nonneg _))
  nlinarith

private theorem sos_pos {shift : ℕ} {H A B : List ℤ}
    (h : polyAllNonneg (sosDiff shift H A B) = true)
    (hp : polyHeadPos (sosDiff shift H A B) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 < polyEvalZ H t := by
  have hd := polyEvalZ_pos_of_posConst h hp ht
  simp only [sosDiff, polyEvalZ_sub, polyEvalZ_scale, polyEvalZ_add, polyEvalZ_mul, polyEvalZ,
    Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_add] at hd
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * shift) := by positivity
  have hsq : 0 ≤ polyEvalZ A t * polyEvalZ A t + t * (polyEvalZ B t * polyEvalZ B t) :=
    add_nonneg (mul_self_nonneg _) (mul_nonneg ht (mul_self_nonneg _))
  nlinarith

/-- Explicit real evaluation of `L̃_k^{m-1}(u)`. -/
def lagEval (m k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ j) * ((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℝ) * u ^ j

private theorem polyEvalZ_map_range (f : ℕ → ℤ) (n : ℕ) (u : ℝ) :
    polyEvalZ ((List.range n).map f) u = ∑ j ∈ Finset.range n, (f j : ℝ) * u ^ j := by
  induction n with
  | zero => simp [polyEvalZ]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, polyEvalZ_append,
      List.length_map, List.length_range, ih, Finset.sum_range_succ]
    simp only [polyEvalZ, mul_zero, add_zero, mul_comm]

private theorem polyEvalZ_lagPolyZ (m k : ℕ) (u : ℝ) :
    polyEvalZ (lagPolyZ m k) u = lagEval m k u := by
  unfold lagPolyZ lagEval
  rw [polyEvalZ_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  split_ifs with h
  · have hev : Even j := Nat.even_iff.mpr h
    rw [hev.neg_one_pow, one_mul, Int.cast_natCast]
  · have hodd : Odd j := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow, Int.cast_neg, Int.cast_natCast, neg_one_mul]

private theorem buildLaguerrePairAux_eval (m s : ℕ) (cs : List ℤ) (u : ℝ) :
    polyEvalZ (buildLaguerrePairAux m s cs).1 u =
      ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * lagEval m (s + k) u ∧
    polyEvalZ (buildLaguerrePairAux m s cs).2 u =
      ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * ((-1 : ℝ) ^ (s + k) * lagEval m (s + k) u) := by
  induction cs generalizing s with
  | nil => simp [buildLaguerrePairAux, polyEvalZ]
  | cons c rest ih =>
    obtain ⟨ih1, ih2⟩ := ih (s + 1)
    simp only [buildLaguerrePairAux, polyEvalZ_add, polyEvalZ_scale, polyEvalZ_lagPolyZ,
      ih1, ih2, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
      add_zero]
    constructor
    · rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    · rw [add_comm]
      have hsign : ((if s % 2 = 0 then c else -c : ℤ) : ℝ) = (c : ℝ) * (-1 : ℝ) ^ s := by
        split_ifs with h
        · rw [(Nat.even_iff.mpr h).neg_one_pow, mul_one]
        · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow, Int.cast_neg, mul_neg_one]
      rw [hsign, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring_nf

/-! ## Section 2: Generalized Laguerre Generating Function -/

private theorem sum_choose_hockey (a q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), Nat.choose (a + i) i = Nat.choose (a + q + 1) q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, show a + (q + 1) = a + q + 1 by omega]
    exact (Nat.choose_succ_succ (a + q + 1) q).symm

private theorem hasSum_negBinom_aux (n : ℕ) :
    ∀ {x : ℝ}, |x| < 1 →
      HasSum (fun q : ℕ => ((Nat.choose (n + q) q : ℕ) : ℝ) * x ^ q) (((1 - x) ^ (n + 1))⁻¹) := by
  induction n with
  | zero =>
    intro x hx
    simpa only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_abs_lt_one hx
  | succ n ih =>
    intro x hx
    have hx' : |(|x|)| < 1 := by simpa only [abs_abs] using hx
    have hnorm_ih : Summable (fun q : ℕ => ‖((Nat.choose (n + q) q : ℕ) : ℝ) * x ^ q‖) := by
      have h := (ih hx').summable
      refine h.congr fun q => ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    have hnorm_g : Summable (fun q : ℕ => ‖x ^ q‖) := by
      simpa only [norm_pow, Real.norm_eq_abs] using
        summable_geometric_of_lt_one (abs_nonneg x) hx
    have hmul := hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_g
    rw [(ih hx).tsum_eq, (hasSum_geometric_of_abs_lt_one hx).tsum_eq] at hmul
    have heq_rhs : ((1 - x) ^ (n + 1))⁻¹ * (1 - x)⁻¹ = ((1 - x) ^ (n + 2))⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    rw [heq_rhs] at hmul
    refine hmul.congr_fun fun q => Eq.symm ?_
    calc ∑ i ∈ Finset.range (q + 1),
            ((Nat.choose (n + i) i : ℕ) : ℝ) * x ^ i * x ^ (q - i)
        = ∑ i ∈ Finset.range (q + 1), ((Nat.choose (n + i) i : ℕ) : ℝ) * x ^ q := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      _ = (∑ i ∈ Finset.range (q + 1), ((Nat.choose (n + i) i : ℕ) : ℝ)) * x ^ q := by
          rw [Finset.sum_mul]
      _ = ((Nat.choose (n + 1 + q) q : ℕ) : ℝ) * x ^ q := by
          congr 1
          have hc := sum_choose_hockey n q
          rw [show n + 1 + q = n + q + 1 by omega, ← hc]
          push_cast; rfl

private theorem lagCoeff_div_factorial (m k j : ℕ) (hjk : j ≤ k) (hm : 1 ≤ m) :
    ((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℝ) / (k.factorial : ℝ) =
      ((Nat.choose (m + k - 1) (k - j) : ℕ) : ℝ) / (j.factorial : ℝ) := by
  have hk_pos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj_pos : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_eq_div_iff hk_pos hj_pos]
  norm_cast
  have h1 : Nat.ascFactorial (m + j) (k - j) * (m + j - 1).factorial = (m + k - 1).factorial := by
    have h := Nat.factorial_mul_ascFactorial (m + j - 1) (k - j)
    have ha : m + j - 1 + 1 = m + j := by omega
    have hb : m + j - 1 + (k - j) = m + k - 1 := by omega
    rw [ha, hb] at h
    exact (Nat.mul_comm _ _).trans h
  have h2 : Nat.choose k j * j.factorial * (k - j).factorial = k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hjk
    linarith
  have h3 : Nat.choose (m + k - 1) (k - j) * (k - j).factorial * (m + j - 1).factorial =
      (m + k - 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := m + k - 1) (k := k - j) (by omega)
    have hc : m + k - 1 - (k - j) = m + j - 1 := by omega
    rw [hc] at h
    exact h
  have hd_pos : 0 < (k - j).factorial * (m + j - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  calc Nat.choose k j * Nat.ascFactorial (m + j) (k - j) * j.factorial *
          ((k - j).factorial * (m + j - 1).factorial)
      = (Nat.choose k j * j.factorial * (k - j).factorial) *
          (Nat.ascFactorial (m + j) (k - j) * (m + j - 1).factorial) := by ring
    _ = k.factorial * (m + k - 1).factorial := by rw [h2, h1]
    _ = k.factorial * (Nat.choose (m + k - 1) (k - j) * (k - j).factorial * (m + j - 1).factorial) := by
          rw [h3]
    _ = Nat.choose (m + k - 1) (k - j) * k.factorial *
          ((k - j).factorial * (m + j - 1).factorial) := by ring

private theorem real_hasSum_exp (y : ℝ) :
    HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  have h := (Complex.reCLM.hasSum (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (y : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h
  refine h.congr_fun fun n => ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

private theorem hasSum_laguerre_gen {m : ℕ} (hm : 1 ≤ m) (u x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => (lagEval m k u / (k.factorial : ℝ)) * x ^ k)
      (((1 - x) ^ m)⁻¹ * Real.exp (-u * x / (1 - x))) := by
  let f : ℕ × ℕ → ℝ := fun p =>
    ((-u * x) ^ p.1 / (p.1.factorial : ℝ)) *
      (((Nat.choose (m - 1 + p.1 + p.2) p.2 : ℕ) : ℝ) * x ^ p.2)
  have h1mx : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1mr : 0 < 1 - |x| := by linarith
  have hrow_abs : ∀ j : ℕ,
      HasSum (fun q : ℕ => ‖f (j, q)‖)
        (((|u| * |x|) ^ j / (j.factorial : ℝ)) * ((1 - |x|) ^ (m + j))⁻¹) := by
    intro j
    have hnb := hasSum_negBinom_aux (m - 1 + j) (x := |x|) (by simpa only [abs_abs] using hx)
    have hidx : m - 1 + j + 1 = m + j := by omega
    rw [hidx] at hnb
    have hm' := hnb.mul_left ((|u| * |x|) ^ j / (j.factorial : ℝ))
    refine hm'.congr_fun fun q => ?_
    simp only [f, norm_mul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs]
  have houter_abs : Summable (fun j : ℕ =>
      ((|u| * |x|) ^ j / (j.factorial : ℝ)) * ((1 - |x|) ^ (m + j))⁻¹) := by
    have hexp := (real_hasSum_exp (|u| * |x| / (1 - |x|))).summable.mul_left (((1 - |x|) ^ m)⁻¹)
    refine hexp.congr fun j => ?_
    rw [pow_add, mul_inv, div_pow, div_eq_mul_inv]
    ring
  have hf_norm : Summable (fun p : ℕ × ℕ => ‖f p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun j => (hrow_abs j).summable,
       by simpa only [funext fun j => (hrow_abs j).tsum_eq] using houter_abs⟩
  have hf_sum : Summable f := hf_norm.of_norm
  have hrow : ∀ j : ℕ,
      HasSum (fun q : ℕ => f (j, q))
        (((-u * x) ^ j / (j.factorial : ℝ)) * ((1 - x) ^ (m + j))⁻¹) := by
    intro j
    have hnb := hasSum_negBinom_aux (m - 1 + j) hx
    have hidx : m - 1 + j + 1 = m + j := by omega
    rw [hidx] at hnb
    exact hnb.mul_left _
  have houter : HasSum (fun j : ℕ =>
      ((-u * x) ^ j / (j.factorial : ℝ)) * ((1 - x) ^ (m + j))⁻¹)
      (((1 - x) ^ m)⁻¹ * Real.exp (-u * x / (1 - x))) := by
    have hexp := (real_hasSum_exp (-u * x / (1 - x))).mul_left (((1 - x) ^ m)⁻¹)
    refine hexp.congr_fun fun j => ?_
    rw [pow_add, mul_inv, div_pow, div_eq_mul_inv]
    ring
  have htot : HasSum f (((1 - x) ^ m)⁻¹ * Real.exp (-u * x / (1 - x))) :=
    hf_sum.hasSum_iff.mpr <| by
      rw [hf_sum.tsum_prod' (fun j => (hrow j).summable)]
      simpa only [funext fun j => (hrow j).tsum_eq] using houter.tsum_eq
  let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ := {
    toFun := fun p => (p.2.1, p.1 - p.2.1)
    invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
    left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
      apply Sigma.ext
      · dsimp only; omega
      · exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
    right_inv := fun ⟨j, q⟩ => by simp
  }
  have htot' : HasSum (f ∘ e) (((1 - x) ^ m)⁻¹ * Real.exp (-u * x / (1 - x))) :=
    (e.hasSum_iff).mpr htot
  have hfib : ∀ k : ℕ, HasSum (fun j : Fin (k + 1) => (f ∘ e) ⟨k, j⟩)
      ((lagEval m k u / (k.factorial : ℝ)) * x ^ k) := by
    intro k
    have hsum : HasSum (fun j : Fin (k + 1) => (f ∘ e) ⟨k, j⟩)
        (∑ j : Fin (k + 1), (f ∘ e) ⟨k, j⟩) := hasSum_fintype _
    have hval : (∑ j : Fin (k + 1), (f ∘ e) ⟨k, j⟩) =
        (lagEval m k u / (k.factorial : ℝ)) * x ^ k := by
      change (∑ j : Fin (k + 1), f (j.1, k - j.1)) = _
      rw [Fin.sum_univ_eq_sum_range (fun j => f (j, k - j)) (k + 1)]
      unfold lagEval
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlc := lagCoeff_div_factorial m k j hjk hm
      have hidx : m - 1 + j + (k - j) = m + k - 1 := by omega
      dsimp only [f]
      rw [hidx, mul_div_right_comm, mul_div_assoc _ _ (k.factorial : ℝ), hlc,
        show -u * x = (-1 : ℝ) * u * x by ring, mul_pow, mul_pow,
        show x ^ k = x ^ j * x ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk]]
      ring
    exact hval ▸ hsum
  exact htot'.sigma hfib

private theorem abs_lagEval_le {m : ℕ} (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |lagEval m k u| ≤ lagEval m k (-u) := by
  unfold lagEval
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg hu,
    show (-u) ^ j = (-1 : ℝ) ^ j * u ^ j by rw [← mul_pow, neg_one_mul]]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  linarith [show (-1 : ℝ) ^ j * ((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℝ) *
      ((-1 : ℝ) ^ j * u ^ j) =
      ((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℝ) * u ^ j by
    calc _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              (((Nat.choose k j * Nat.ascFactorial (m + j) (k - j) : ℕ) : ℝ) * u ^ j) := by ring
      _ = _ := by rw [hsq, one_mul]]

private theorem power_series_coeff_eq :
    ∀ (k : ℕ) (a b : ℕ → ℝ) (r : ℝ), 0 < r →
      (∀ x, |x| ≤ r → Summable (fun j => |a j| * |x| ^ j)) →
      (∀ x, |x| ≤ r → Summable (fun j => |b j| * |x| ^ j)) →
      (∀ x, |x| ≤ r → ∑' j, a j * x ^ j = ∑' j, b j * x ^ j) →
      a k = b k := by
  intro k
  induction k with
  | zero =>
    intro a b r hr _ _ heq
    have h0 := heq 0 (by simpa only [abs_zero] using hr.le)
    simp only [zero_pow_eq, mul_ite, mul_one, mul_zero, tsum_ite_eq] at h0
    exact h0
  | succ k ih =>
    intro a b r hr hsa hsb heq
    have h0 : a 0 = b 0 := by
      have h := heq 0 (by simpa only [abs_zero] using hr.le)
      simp only [zero_pow_eq, mul_ite, mul_one, mul_zero, tsum_ite_eq] at h
      exact h
    let a' : ℕ → ℝ := fun j => a (j + 1)
    let b' : ℕ → ℝ := fun j => b (j + 1)
    have hshift : ∀ (f : ℕ → ℝ), Summable (fun j => |f j| * |r| ^ j) →
        Summable (fun j => |f (j + 1)| * |r| ^ j) := by
      intro f hf
      have hs := (summable_nat_add_iff 1).mpr hf
      have hdiv := hs.div_const r
      refine hdiv.congr fun j => ?_
      rw [pow_succ, abs_of_pos hr, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne']
    have hsa_r := hshift a (hsa r (by rw [abs_of_pos hr]))
    have hsb_r := hshift b (hsb r (by rw [abs_of_pos hr]))
    have hsa' : ∀ x, |x| ≤ r → Summable (fun j => |a' j| * |x| ^ j) := fun x hx =>
      hsa_r.of_nonneg_of_le (fun j => by positivity) fun j => by
        rw [abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx j) (abs_nonneg _)
    have hsb' : ∀ x, |x| ≤ r → Summable (fun j => |b' j| * |x| ^ j) := fun x hx =>
      hsb_r.of_nonneg_of_le (fun j => by positivity) fun j => by
        rw [abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx j) (abs_nonneg _)
    have hne_eq : ∀ x : ℝ, x ≠ 0 → |x| ≤ r → ∑' j, a' j * x ^ j = ∑' j, b' j * x ^ j := by
      intro x hx0 hxr
      have hfa : Summable (fun j => a j * x ^ j) := (hsa x hxr).of_norm_bounded (fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow])
      have hfb : Summable (fun j => b j * x ^ j) := (hsb x hxr).of_norm_bounded (fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow])
      have h := heq x hxr
      rw [hfa.tsum_eq_zero_add, hfb.tsum_eq_zero_add, pow_zero, mul_one, mul_one, h0] at h
      have h1 : (∑' j, a' j * x ^ j) * x = (∑' j, b' j * x ^ j) * x := by
        rw [← tsum_mul_right, ← tsum_mul_right]
        have hc : ∀ (f : ℕ → ℝ) (j : ℕ), f (j + 1) * x ^ j * x = f (j + 1) * x ^ (j + 1) :=
          fun f j => by rw [pow_succ, mul_assoc]
        simp_rw [a', b', hc]
        linarith
      exact mul_right_cancel₀ hx0 h1
    have hcont : ∀ (f : ℕ → ℝ), (∀ x, |x| ≤ r → Summable (fun j => |f j| * |x| ^ j)) →
        ContinuousOn (fun x => ∑' j, f j * x ^ j) (Set.Icc (-r) r) := by
      intro f hf
      refine continuousOn_tsum (fun j => (continuous_const.mul (continuous_pow j)).continuousOn)
        (hf r (by rw [abs_of_pos hr])) fun j x hx => ?_
      have hxr : |x| ≤ r := abs_le.mpr hx
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr j) (abs_nonneg _)
    have heq' : ∀ x, |x| ≤ r → ∑' j, a' j * x ^ j = ∑' j, b' j * x ^ j := by
      intro x hxr
      by_cases hx0 : x = 0
      · subst hx0
        let u : ℕ → ℝ := fun n => r / ((n : ℝ) + 1)
        have hu_mem : ∀ n, u n ∈ Set.Icc (-r) r := fun n => by
          have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hu_pos : 0 < u n := div_pos hr (by linarith)
          have hu_le : u n ≤ r := div_le_self hr.le hn
          exact ⟨by linarith, hu_le⟩
        have hu_tend : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Icc (-r) r)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Filter.Eventually.of_forall hu_mem)
          exact tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr.le⟩
        have hta := (hcont a' hsa' 0 h0_mem).tendsto.comp hu_tend
        have htb := (hcont b' hsb' 0 h0_mem).tendsto.comp hu_tend
        have hseq : (fun n => ∑' j, a' j * (u n) ^ j) = (fun n => ∑' j, b' j * (u n) ^ j) := by
          funext n
          have hn : u n ≠ 0 := (div_pos hr (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
          exact hne_eq (u n) hn (abs_le.mpr (hu_mem n))
        rw [show (fun x => ∑' j, a' j * x ^ j) ∘ u = (fun x => ∑' j, b' j * x ^ j) ∘ u from hseq] at hta
        exact tendsto_nhds_unique hta htb
      · exact hne_eq x hx0 hxr
    exact ih a' b' r hr hsa' hsb' heq'

/-! ## Section 3: Inductive `d`-Dimensional Gaussian Poisson Summation -/

private theorem hasSum_gauss_1d_bound {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(π * a) * ((n : ℝ) - u) ^ 2)) ∧
    (∑' n : ℤ, Real.exp (-(π * a) * ((n : ℝ) - u) ^ 2)) ≤ 1 + 1 / Real.sqrt a := by
  have hle : ∀ S : Finset ℤ,
      ∑ n ∈ S, Real.exp (-(π * a) * ((n : ℝ) - u) ^ 2) ≤ 1 + 1 / Real.sqrt a :=
    fun S => HermiteSVP.Bkz.Theta3.gaussian_sum_int_le ha u S
  have hs := summable_of_sum_le (fun _ => (Real.exp_pos _).le) hle
  exact ⟨hs, hs.tsum_le_of_sum_le hle⟩

private theorem poisson_gauss_1d {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (c η : ℝ) :
    (∑' n : ℤ, cexp (-(π : ℂ) * (t : ℂ) * ((r : ℂ) * (n : ℂ) + (c : ℂ)) ^ 2 +
        2 * (π : ℂ) * I * (η : ℂ) * (n : ℂ))) =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * (r : ℂ)⁻¹ *
        ∑' m : ℤ, cexp (-(π : ℂ) / (t : ℂ) * ((((m : ℂ) + (η : ℂ)) / (r : ℂ)) ^ 2) -
          2 * (π : ℂ) * I * (((m : ℂ) + (η : ℂ)) / (r : ℂ)) * (c : ℂ)) := by
  let a : ℝ := t * r ^ 2
  have ha : 0 < a := mul_pos ht (sq_pos_of_pos hr)
  let b : ℂ := -((t * r * c : ℝ) : ℂ) + I * (η : ℂ)
  have hq := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) b
  have hmul := congrArg (cexp (-(π : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) * ·) hq
  rw [← tsum_mul_left] at hmul
  have hlhs : ∀ n : ℤ,
      cexp (-(π : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) *
        cexp (-(π : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (π : ℂ) * b * (n : ℂ)) =
      cexp (-(π : ℂ) * (t : ℂ) * ((r : ℂ) * (n : ℂ) + (c : ℂ)) ^ 2 +
        2 * (π : ℂ) * I * (η : ℂ) * (n : ℂ)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    simp only [a, b, ofReal_mul, ofReal_pow]
    ring
  simp_rw [hlhs] at hmul
  rw [hmul, mul_left_comm, ← tsum_mul_left]
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hpre : 1 / (a : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) * (r : ℂ)⁻¹ := by
    dsimp only [a]
    rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le (sq_nonneg r),
      show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg r),
      show (r ^ 2 : ℝ) ^ (1 / 2 : ℝ) = r by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le],
      one_div, mul_inv, Complex.cpow_neg]
  rw [hpre]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [Equiv.neg_apply, Int.cast_neg, ← Complex.exp_add]
  congr 1
  simp only [a, b, ofReal_mul, ofReal_pow]
  field_simp [hrC, htC]
  ring_nf
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  rw [I_sq, hI3, hI4]
  ring

/-- Upper-triangular matrix-vector product `∑_{j ≥ i} R i j * z j`. -/
def utVec {d : ℕ} (R : Fin d → Fin d → ℝ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  ∑ j ∈ Finset.Ici i, R i j * (z j : ℝ)

/-- Recursive dual vector solving `Rᵀ y = w + η` without explicitly inverting `R`. -/
noncomputable def dualVec : ∀ {d : ℕ}, (Fin d → Fin d → ℝ) → (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, R, w, η =>
    let y0 : ℝ := ((w 0 : ℝ) + η 0) / R 0 0
    let R' := fun i j => R i.succ j.succ
    let w' := fun i => w i.succ
    let η' := fun i => η i.succ - y0 * R 0 i.succ
    Fin.cons y0 (dualVec R' w' η')

private theorem dualVec_zero : ∀ {d : ℕ} (R : Fin d → Fin d → ℝ),
    dualVec R 0 0 = 0
  | 0, _ => by funext i; exact i.elim0
  | _ + 1, R => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [dualVec]
    · intro j
      have h0 : (((0 : ℤ) : ℝ) + 0) / R 0 0 = 0 := by simp
      simp only [dualVec, Pi.zero_apply, h0, zero_mul, sub_zero, Fin.cons_succ]
      exact congrFun (dualVec_zero (fun a b => R a.succ b.succ)) j

private theorem cexp_gauss_norm (t y η : ℝ) :
    ‖cexp (-(π : ℂ) * (t : ℂ) * (y : ℂ) + 2 * (π : ℂ) * I * (η : ℂ))‖ =
      Real.exp (-π * t * y) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]

private def finSuccEquiv_int (d : ℕ) : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, fun i => z i.succ)
  left_inv p := by ext <;> simp
  right_inv z := by funext i; refine Fin.cases ?_ ?_ i <;> simp

private theorem summable_exp_ut :
    ∀ (d : ℕ) (R : Fin d → Fin d → ℝ), (∀ i, 0 < R i i) →
      ∀ {t : ℝ}, 0 < t →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin d → ℝ),
          Summable (fun z : Fin d → ℤ => Real.exp (-π * t * ∑ i : Fin d, (utVec R z i + u i) ^ 2)) ∧
          (∑' z : Fin d → ℤ, Real.exp (-π * t * ∑ i : Fin d, (utVec R z i + u i) ^ 2)) ≤ C
  | 0, _, _, _, _ => ⟨1, zero_le_one, fun _ => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      simp⟩
  | d + 1, R, hdiag, t, ht => by
    let r := R 0 0
    have hr : 0 < r := hdiag 0
    let R' : Fin d → Fin d → ℝ := fun i j => R i.succ j.succ
    obtain ⟨C', hC'_nn, hC'⟩ := summable_exp_ut d R' (fun i => hdiag i.succ) ht
    let a0 : ℝ := t * r ^ 2
    have ha0 : 0 < a0 := mul_pos ht (sq_pos_of_pos hr)
    let C0 : ℝ := 1 + 1 / Real.sqrt a0
    have hC0_nn : 0 ≤ C0 := by positivity
    refine ⟨C' * C0, mul_nonneg hC'_nn hC0_nn, fun u => ?_⟩
    let u' : Fin d → ℝ := fun i => u i.succ
    let cOf : (Fin d → ℤ) → ℝ := fun z' => u 0 + ∑ j : Fin d, R 0 j.succ * (z' j : ℝ)
    let f : (Fin d → ℤ) × ℤ → ℝ := fun p =>
      Real.exp (-π * t * ∑ i : Fin d, (utVec R' p.1 i + u' i) ^ 2) *
        Real.exp (-π * t * (r * (p.2 : ℝ) + cOf p.1) ^ 2)
    have hf_eq : ∀ p : (Fin d → ℤ) × ℤ,
        f p = Real.exp (-π * t * ∑ i : Fin (d + 1), (utVec R (Fin.cons p.2 p.1) i + u i) ^ 2) := by
      intro ⟨z', z0⟩
      dsimp only [f]
      rw [← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_succ]
      have h0 : utVec R (Fin.cons z0 z') 0 = r * (z0 : ℝ) + ∑ j : Fin d, R 0 j.succ * (z' j : ℝ) := by
        unfold utVec
        have hici : (Finset.Ici (0 : Fin (d + 1))) = Finset.univ := by ext j; simp
        rw [hici, Fin.sum_univ_succ]
        simp [r]
      have hs : ∀ i : Fin d, utVec R (Fin.cons z0 z') i.succ = utVec R' z' i := by
        intro i
        unfold utVec
        have hmap : Finset.Ici i.succ = (Finset.Ici i).map (Fin.succEmb d) := by
          ext j; refine Fin.cases ?_ ?_ j
          · simp
          · intro k; simp [Fin.succ_le_succ_iff]
        rw [hmap, Finset.sum_map]
        rfl
      simp_rw [h0, hs]
      dsimp only [u', cOf]
      ring
    have hinner : ∀ z' : Fin d → ℤ,
        Summable (fun z0 : ℤ => f (z', z0)) ∧
        (∑' z0 : ℤ, f (z', z0)) ≤
          Real.exp (-π * t * ∑ i : Fin d, (utVec R' z' i + u' i) ^ 2) * C0 := by
      intro z'
      obtain ⟨hs1, hle1⟩ := hasSum_gauss_1d_bound ha0 (-(cOf z' / r))
      have heq1 : ∀ z0 : ℤ,
          Real.exp (-π * t * (r * (z0 : ℝ) + cOf z') ^ 2) =
            Real.exp (-(π * a0) * ((z0 : ℝ) - -(cOf z' / r)) ^ 2) := by
        intro z0; congr 1; dsimp only [a0]; field_simp [hr.ne']; ring
      have hs1' : Summable (fun z0 : ℤ => Real.exp (-π * t * (r * (z0 : ℝ) + cOf z') ^ 2)) :=
        hs1.congr fun z0 => (heq1 z0).symm
      refine ⟨by dsimp only [f]; exact hs1'.mul_left _, ?_⟩
      dsimp only [f]
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [heq1] using hle1
    obtain ⟨hsu', hleu'⟩ := hC' u'
    have houter : Summable (fun z' => ∑' z0, f (z', z0)) :=
      (hsu'.mul_right C0).of_nonneg_of_le
        (fun z' => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (fun z' => (hinner z').2)
    have hf_sum : Summable f :=
      (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr
        ⟨fun z' => (hinner z').1, houter⟩
    let e : (Fin d → ℤ) × ℤ ≃ (Fin (d + 1) → ℤ) := (Equiv.prodComm _ _).trans (finSuccEquiv_int d)
    have hs_z : Summable (fun z : Fin (d + 1) → ℤ =>
        Real.exp (-π * t * ∑ i : Fin (d + 1), (utVec R z i + u i) ^ 2)) :=
      (e.summable_iff).mp (hf_sum.congr hf_eq)
    refine ⟨hs_z, ?_⟩
    rw [← e.tsum_eq]
    have h1 : (∑' p : (Fin d → ℤ) × ℤ,
        Real.exp (-π * t * ∑ i : Fin (d + 1), (utVec R (Fin.cons p.2 p.1) i + u i) ^ 2)) =
        ∑' p, f p := tsum_congr fun p => (hf_eq p).symm
    have h2 : ∑' p, f p = ∑' z', ∑' z0, f (z', z0) := hf_sum.tsum_prod' (fun z' => (hinner z').1)
    have h3 : (∑' z', ∑' z0, f (z', z0)) ≤
        ∑' z', Real.exp (-π * t * ∑ i : Fin d, (utVec R' z' i + u' i) ^ 2) * C0 :=
      houter.tsum_le_tsum (fun z' => (hinner z').2) (hsu'.mul_right C0)
    rw [tsum_mul_right] at h3
    change (∑' p : (Fin d → ℤ) × ℤ,
        Real.exp (-π * t * ∑ i : Fin (d + 1), (utVec R (Fin.cons p.2 p.1) i + u i) ^ 2)) ≤ C' * C0
    linarith [mul_le_mul_of_nonneg_right hleu' hC0_nn]

private theorem poisson_gauss_ut_summable_dual :
    ∀ (d : ℕ) (R : Fin d → Fin d → ℝ), (∀ i, 0 < R i i) →
      ∀ {t : ℝ}, 0 < t →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Fin d → ℝ),
          Summable (fun w : Fin d → ℤ => Real.exp (-π / t * ∑ i : Fin d, (dualVec R w η i) ^ 2)) ∧
          (∑' w : Fin d → ℤ, Real.exp (-π / t * ∑ i : Fin d, (dualVec R w η i) ^ 2)) ≤ C
  | 0, _, _, _, _ => ⟨1, zero_le_one, fun _ => ⟨(hasSum_fintype _).summable, by simp⟩⟩
  | d + 1, R, hdiag, t, ht => by
    let r := R 0 0
    have hr : 0 < r := hdiag 0
    let R' : Fin d → Fin d → ℝ := fun i j => R i.succ j.succ
    obtain ⟨C', hC'_nn, hC'⟩ := poisson_gauss_ut_summable_dual d R' (fun i => hdiag i.succ) ht
    let a0 : ℝ := 1 / (t * r ^ 2)
    have ha0 : 0 < a0 := by positivity
    let C0 : ℝ := 1 + 1 / Real.sqrt a0
    have hC0_nn : 0 ≤ C0 := by positivity
    refine ⟨C0 * C', mul_nonneg hC0_nn hC'_nn, fun η => ?_⟩
    let η' : ℤ → Fin d → ℝ := fun w0 i => η i.succ - (((w0 : ℝ) + η 0) / r) * R 0 i.succ
    let f : ℤ × (Fin d → ℤ) → ℝ := fun p =>
      Real.exp (-π / t * (((p.1 : ℝ) + η 0) / r) ^ 2) *
        Real.exp (-π / t * ∑ i : Fin d, (dualVec R' p.2 (η' p.1) i) ^ 2)
    have hf_eq : ∀ p : ℤ × (Fin d → ℤ),
        f p = Real.exp (-π / t * ∑ i : Fin (d + 1), (dualVec R (Fin.cons p.1 p.2) η i) ^ 2) := by
      intro ⟨w0, w'⟩
      dsimp only [f]
      rw [← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [dualVec, Fin.cons_zero, Fin.cons_succ]
      dsimp only [r, R', η']
      ring
    have hinner : ∀ w0 : ℤ,
        Summable (fun w' => f (w0, w')) ∧
        (∑' w', f (w0, w')) ≤ Real.exp (-π / t * (((w0 : ℝ) + η 0) / r) ^ 2) * C' := by
      intro w0
      obtain ⟨hs', hle'⟩ := hC' (η' w0)
      refine ⟨by dsimp only [f]; exact hs'.mul_left _, ?_⟩
      dsimp only [f]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le
    obtain ⟨hs0, hle0⟩ := hasSum_gauss_1d_bound ha0 (-(η 0))
    have heq0 : ∀ w0 : ℤ,
        Real.exp (-π / t * (((w0 : ℝ) + η 0) / r) ^ 2) =
          Real.exp (-(π * a0) * ((w0 : ℝ) - -(η 0)) ^ 2) := by
      intro w0; congr 1; dsimp only [a0]; field_simp [hr.ne', ht.ne']; ring
    have hs0' : Summable (fun w0 : ℤ => Real.exp (-π / t * (((w0 : ℝ) + η 0) / r) ^ 2)) :=
      hs0.congr fun w0 => (heq0 w0).symm
    have houter : Summable (fun w0 => ∑' w', f (w0, w')) :=
      (hs0'.mul_right C').of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (fun w0 => (hinner w0).2)
    have hf_sum : Summable f :=
      (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr
        ⟨fun w0 => (hinner w0).1, houter⟩
    refine ⟨((finSuccEquiv_int d).summable_iff).mp (hf_sum.congr hf_eq), ?_⟩
    rw [← (finSuccEquiv_int d).tsum_eq]
    have h1 : (∑' p : ℤ × (Fin d → ℤ),
        Real.exp (-π / t * ∑ i : Fin (d + 1), (dualVec R (Fin.cons p.1 p.2) η i) ^ 2)) =
        ∑' p, f p := tsum_congr fun p => (hf_eq p).symm
    have h2 : ∑' p, f p = ∑' w0, ∑' w', f (w0, w') := hf_sum.tsum_prod' (fun w0 => (hinner w0).1)
    have h3 : (∑' w0, ∑' w', f (w0, w')) ≤
        ∑' (w0 : ℤ), Real.exp (-π / t * (((w0 : ℝ) + η 0) / r) ^ 2) * C' :=
      houter.tsum_le_tsum (fun w0 => (hinner w0).2) (hs0'.mul_right C')
    have h4 : (∑' (w0 : ℤ), Real.exp (-π / t * (((w0 : ℝ) + η 0) / r) ^ 2)) ≤ C0 := by
      simpa only [heq0] using hle0
    rw [tsum_mul_right] at h3
    change (∑' p : ℤ × (Fin d → ℤ),
        Real.exp (-π / t * ∑ i : Fin (d + 1), (dualVec R (Fin.cons p.1 p.2) η i) ^ 2)) ≤ C0 * C'
    linarith [mul_le_mul_of_nonneg_right h4 hC'_nn]

private theorem poisson_gauss_ut :
    ∀ (d : ℕ) (R : Fin d → Fin d → ℝ), (∀ i, 0 < R i i) →
      ∀ {t : ℝ}, 0 < t → ∀ (u η : Fin d → ℝ),
        (∑' z : Fin d → ℤ,
          cexp (-(π : ℂ) * (t : ℂ) * ((∑ i : Fin d, (utVec R z i + u i) ^ 2 : ℝ) : ℂ) +
            2 * (π : ℂ) * I * ((∑ i : Fin d, η i * (z i : ℝ) : ℝ) : ℂ))) =
        (t : ℂ) ^ (-(d : ℂ) / 2) * (∏ i : Fin d, (R i i : ℂ))⁻¹ *
          ∑' w : Fin d → ℤ,
            cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((∑ i : Fin d, (dualVec R w η i) ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * I * ((-(∑ i : Fin d, dualVec R w η i * u i) : ℝ) : ℂ))
  | 0, _, _, _, _, _, _ => by simp
  | d + 1, R, hdiag, t, ht, u, η => by
    let r := R 0 0
    have hr : 0 < r := hdiag 0
    let R' : Fin d → Fin d → ℝ := fun i j => R i.succ j.succ
    let u' : Fin d → ℝ := fun i => u i.succ
    let cOf : (Fin d → ℤ) → ℝ := fun z' => u 0 + ∑ j : Fin d, R 0 j.succ * (z' j : ℝ)
    let y0Of : ℤ → ℝ := fun m0 => ((m0 : ℝ) + η 0) / r
    let η' : ℤ → Fin d → ℝ := fun m0 i => η i.succ - y0Of m0 * R 0 i.succ
    have hpre_pow : (t : ℂ) ^ (-((d + 1 : ℕ) : ℂ) / 2) =
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * (t : ℂ) ^ (-(d : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
      congr 1; push_cast; ring
    have hprod_r : (∏ i : Fin (d + 1), (R i i : ℂ))⁻¹ =
        (r : ℂ)⁻¹ * (∏ i : Fin d, (R' i i : ℂ))⁻¹ := by
      rw [Fin.prod_univ_succ, mul_inv]
    -- Step 1: peel z0 via `poisson_gauss_1d`
    let gL : (Fin d → ℤ) × ℤ → ℂ := fun p =>
      cexp (-(π : ℂ) * (t : ℂ) * ((∑ i : Fin d, (utVec R' p.1 i + u' i) ^ 2 : ℝ) : ℂ) +
        2 * (π : ℂ) * I * ((∑ i : Fin d, η i.succ * (p.1 i : ℝ) : ℝ) : ℂ)) *
      cexp (-(π : ℂ) * (t : ℂ) * ((r : ℂ) * (p.2 : ℂ) + (cOf p.1 : ℂ)) ^ 2 +
        2 * (π : ℂ) * I * (η 0 : ℂ) * (p.2 : ℂ))
    obtain ⟨_, _, hsumU⟩ := summable_exp_ut (d + 1) R hdiag ht
    let eL : (Fin d → ℤ) × ℤ ≃ (Fin (d + 1) → ℤ) := (Equiv.prodComm _ _).trans (finSuccEquiv_int d)
    have hgL_eq : ∀ p : (Fin d → ℤ) × ℤ,
        gL p = cexp (-(π : ℂ) * (t : ℂ) * ((∑ i : Fin (d + 1), (utVec R (eL p) i + u i) ^ 2 : ℝ) : ℂ) +
          2 * (π : ℂ) * I * ((∑ i : Fin (d + 1), η i * ((eL p) i : ℝ) : ℝ) : ℂ)) := by
      intro ⟨z', z0⟩
      dsimp only [gL, eL]
      rw [← Complex.exp_add]
      congr 1
      have heL : eL (z', z0) = Fin.cons z0 z' := rfl
      rw [heL]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : utVec R (Fin.cons z0 z') 0 = r * (z0 : ℝ) + ∑ j : Fin d, R 0 j.succ * (z' j : ℝ) := by
        unfold utVec
        rw [show (Finset.Ici (0 : Fin (d + 1))) = Finset.univ by ext j; simp, Fin.sum_univ_succ]
        simp [r]
      have hs : ∀ i : Fin d, utVec R (Fin.cons z0 z') i.succ = utVec R' z' i := by
        intro i; unfold utVec
        rw [show Finset.Ici i.succ = (Finset.Ici i).map (Fin.succEmb d) by
          ext j; refine Fin.cases (by simp) (fun k => by simp [Fin.succ_le_succ_iff]) j,
          Finset.sum_map]; rfl
      simp only [h0, hs, Fin.cons_zero, Fin.cons_succ]
      dsimp only [u', cOf]; push_cast; ring
    have hgL_sum : Summable gL := by
      refine Summable.of_norm ?_
      have hs := (eL.summable_iff).mpr (hsumU u).1
      refine hs.congr fun p => ?_
      rw [hgL_eq p, cexp_gauss_norm]; rfl
    have hstep1 : (∑' z : Fin (d + 1) → ℤ,
        cexp (-(π : ℂ) * (t : ℂ) * ((∑ i, (utVec R z i + u i) ^ 2 : ℝ) : ℂ) +
          2 * (π : ℂ) * I * ((∑ i, η i * (z i : ℝ) : ℝ) : ℂ))) =
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * (r : ℂ)⁻¹ *
          ∑' z' : Fin d → ℤ, ∑' m0 : ℤ,
            cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (((y0Of m0) ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * I * ((-(y0Of m0 * u 0) : ℝ) : ℂ)) *
            cexp (-(π : ℂ) * (t : ℂ) * ((∑ i, (utVec R' z' i + u' i) ^ 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * I * ((∑ i, η' m0 i * (z' i : ℝ) : ℝ) : ℂ)) := by
      rw [← eL.tsum_eq]
      simp_rw [← hgL_eq, hgL_sum.tsum_prod' (fun z' => hgL_sum.comp_injective (fun a b h => (Prod.mk.inj h).2))]
      rw [← tsum_mul_left]
      refine tsum_congr fun z' => ?_
      dsimp only [gL]
      rw [tsum_mul_left, poisson_gauss_1d ht hr (cOf z') (η 0), mul_left_comm, ← tsum_mul_left]
      apply congrArg (fun s => (t : ℂ) ^ (-(1 / 2 : ℂ)) * (r : ℂ)⁻¹ * s)
      refine tsum_congr fun m0 => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp only [y0Of, cOf, η']
      have hsum_η : (∑ i : Fin d, (η i.succ - ((m0 : ℝ) + η 0) / r * R 0 i.succ) * (z' i : ℝ)) =
          (∑ i : Fin d, η i.succ * (z' i : ℝ)) -
            ((m0 : ℝ) + η 0) / r * (∑ i : Fin d, R 0 i.succ * (z' i : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_η]
      push_cast; ring
    -- Step 2: swap `∑' z'` and `∑' m0` via `tsum_comm'`
    let gM : (Fin d → ℤ) × ℤ → ℂ := fun p =>
      cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (((y0Of p.2) ^ 2 : ℝ) : ℂ) +
        2 * (π : ℂ) * I * ((-(y0Of p.2 * u 0) : ℝ) : ℂ)) *
      cexp (-(π : ℂ) * (t : ℂ) * ((∑ i, (utVec R' p.1 i + u' i) ^ 2 : ℝ) : ℂ) +
        2 * (π : ℂ) * I * ((∑ i, η' p.2 i * (p.1 i : ℝ) : ℝ) : ℂ))
    have hgM_sum : Summable gM := by
      obtain ⟨_, _, hsumU'⟩ := summable_exp_ut d R' (fun i => hdiag i.succ) ht
      have h1 := (hsumU' u').1
      obtain ⟨hs0, _⟩ := hasSum_gauss_1d_bound (a := 1 / (t * r ^ 2)) (by positivity) (-(η 0))
      have h2 : Summable (fun m0 : ℤ => Real.exp (-π * t⁻¹ * (y0Of m0) ^ 2)) :=
        hs0.congr fun m0 => by congr 1; dsimp only [y0Of]; field_simp [hr.ne', ht.ne']; ring
      refine Summable.of_norm ((h1.mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun p => ?_)
      dsimp only [gM]
      rw [norm_mul, cexp_gauss_norm, cexp_gauss_norm, mul_comm]
    have hgM_r : ∀ z', Summable (fun m0 => gM (z', m0)) := fun z' =>
      hgM_sum.comp_injective (i := fun m0 => (z', m0)) (fun _ _ h => (Prod.mk.inj h).2)
    have hgM_c : ∀ m0, Summable (fun z' => gM (z', m0)) := fun m0 =>
      hgM_sum.comp_injective (i := fun z' => (z', m0)) (fun _ _ h => (Prod.mk.inj h).1)
    have hcomm : (∑' z', ∑' m0, gM (z', m0)) = ∑' m0, ∑' z', gM (z', m0) :=
      (hgM_sum.tsum_prod' hgM_r).symm.trans <|
        ((Equiv.prodComm _ _).tsum_eq gM).symm.trans <|
          hgM_sum.prod_symm.tsum_prod' hgM_c
    -- Step 3: apply IH on each `m0` and combine via `finSuccEquiv_int`
    obtain ⟨_, _, hsumD⟩ := poisson_gauss_ut_summable_dual (d + 1) R hdiag ht
    let gR : ℤ × (Fin d → ℤ) → ℂ := fun p =>
      cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((∑ i, (dualVec R (Fin.cons p.1 p.2) η i) ^ 2 : ℝ) : ℂ) +
        2 * (π : ℂ) * I * ((-(∑ i, dualVec R (Fin.cons p.1 p.2) η i * u i) : ℝ) : ℂ))
    have hgR_sum : Summable gR := by
      refine Summable.of_norm (((finSuccEquiv_int d).summable_iff).mpr (hsumD η).1 |>.congr fun p => ?_)
      dsimp only [gR, Function.comp, finSuccEquiv_int, Equiv.coe_fn_mk]; rw [cexp_gauss_norm, div_eq_mul_inv]
    have hinner_eq : ∀ m0 : ℤ,
        (∑' z', gM (z', m0)) =
          (t : ℂ) ^ (-(d : ℂ) / 2) * (∏ i : Fin d, (R' i i : ℂ))⁻¹ * ∑' w', gR (m0, w') := by
      intro m0
      dsimp only [gM]
      rw [tsum_mul_left, poisson_gauss_ut d R' (fun i => hdiag i.succ) ht u' (η' m0),
        mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun w' => ?_
      dsimp only [gR]
      rw [← Complex.exp_add]
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [dualVec, Fin.cons_zero, Fin.cons_succ]
      dsimp only [y0Of, r, R', u', η']
      push_cast; ring
    rw [hstep1]
    change (t : ℂ) ^ (-(1 / 2 : ℂ)) * (r : ℂ)⁻¹ * (∑' z', ∑' m0, gM (z', m0)) = _
    rw [hcomm]
    simp_rw [hinner_eq]
    have hR_eq : (∑' w : Fin (d + 1) → ℤ,
        cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((∑ i, (dualVec R w η i) ^ 2 : ℝ) : ℂ) +
          2 * (π : ℂ) * I * ((-(∑ i, dualVec R w η i * u i) : ℝ) : ℂ))) =
        ∑' m0, ∑' w', gR (m0, w') := by
      rw [← (finSuccEquiv_int d).tsum_eq]
      exact hgR_sum.tsum_prod' (fun m0 => hgR_sum.comp_injective (fun a b h => (Prod.mk.inj h).2))
    rw [tsum_mul_left, hR_eq, hpre_pow, hprod_r]
    ring

/-! ## Section 4: Laguerre–Gaussian Poisson Summation & Cohn–Elkies Theorem -/

private theorem poisson_gauss_even_unit {m : ℕ} (R : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hdiag : ∀ i, 0 < R i i) (hdet : ∏ i, R i i = 1) {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin (2 * m) → ℤ, Real.exp (-π * t * ∑ i, (utVec R z i) ^ 2)) =
      ((t ^ m)⁻¹) * ∑' w : Fin (2 * m) → ℤ, Real.exp (-π * t⁻¹ * ∑ i, (dualVec R w 0 i) ^ 2) := by
  have h := congrArg Complex.re (poisson_gauss_ut (2 * m) R hdiag ht 0 0)
  have hprod : (∏ i : Fin (2 * m), (R i i : ℂ)) = 1 := by
    rw [← Complex.ofReal_prod, hdet, Complex.ofReal_one]
  have hpow : (t : ℂ) ^ (-((2 * m : ℕ) : ℂ) / 2) = (((t ^ m)⁻¹ : ℝ) : ℂ) := by
    have he : -((2 * m : ℕ) : ℂ) / 2 = -(m : ℂ) := by push_cast; ring
    rw [he, Complex.cpow_neg, Complex.cpow_natCast, ofReal_inv, ofReal_pow]
  rw [hprod, inv_one, mul_one, hpow] at h
  simp only [Pi.zero_apply, add_zero, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero,
    ofReal_zero, Complex.re_ofReal_mul] at h
  obtain ⟨_, _, hsU⟩ := summable_exp_ut (2 * m) R hdiag ht
  obtain ⟨_, _, hsD⟩ := poisson_gauss_ut_summable_dual (2 * m) R hdiag ht
  have hsU0 : Summable (fun z : Fin (2 * m) → ℤ => Real.exp (-π * t * ∑ i, (utVec R z i) ^ 2)) :=
    (hsU 0).1.congr fun z => by simp only [Pi.zero_apply, add_zero]
  have hsD0 : Summable (fun w : Fin (2 * m) → ℤ => Real.exp (-π * t⁻¹ * ∑ i, (dualVec R w 0 i) ^ 2)) :=
    (hsD 0).1.congr fun w => by ring_nf
  have hs1 : Summable (fun z : Fin (2 * m) → ℤ =>
      ((Real.exp (-π * t * ∑ i, (utVec R z i) ^ 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hsU0
  have hs2 : Summable (fun w : Fin (2 * m) → ℤ =>
      ((Real.exp (-π * t⁻¹ * ∑ i, (dualVec R w 0 i) ^ 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hsD0
  have hl : (∑' z : Fin (2 * m) → ℤ,
      cexp (-(π : ℂ) * (t : ℂ) * ((∑ i, (utVec R z i) ^ 2 : ℝ) : ℂ))).re =
      ∑' z : Fin (2 * m) → ℤ, Real.exp (-π * t * ∑ i, (utVec R z i) ^ 2) := by
    have heq : ∀ z, cexp (-(π : ℂ) * (t : ℂ) * ((∑ i, (utVec R z i) ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-π * t * ∑ i, (utVec R z i) ^ 2) : ℝ) : ℂ) := by
      intro z; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp_rw [heq]
    rw [Complex.re_tsum hs1]
    simp only [Complex.ofReal_re]
  have hr' : (∑' w : Fin (2 * m) → ℤ,
      cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((∑ i, (dualVec R w 0 i) ^ 2 : ℝ) : ℂ))).re =
      ∑' w : Fin (2 * m) → ℤ, Real.exp (-π * t⁻¹ * ∑ i, (dualVec R w 0 i) ^ 2) := by
    have heq : ∀ w, cexp (-(π : ℂ) * ((t⁻¹ : ℝ) : ℂ) * ((∑ i, (dualVec R w 0 i) ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-π * t⁻¹ * ∑ i, (dualVec R w 0 i) ^ 2) : ℝ) : ℂ) := by
      intro w; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp_rw [heq]
    rw [Complex.re_tsum hs2]
    simp only [Complex.ofReal_re]
  rw [hl, hr'] at h
  exact h

private theorem summable_lag_gauss {α : Type*} {q : α → ℝ} (hq_nn : ∀ a, 0 ≤ q a)
    (hq_sum : Summable (fun a => Real.exp (-(π / 2) * q a)))
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ 1 / 5) :
    Summable (fun p : α × ℕ =>
      Real.exp (-π * q p.1) * ((lagEval m p.2 (2 * π * q p.1) / (p.2.factorial : ℝ)) * x ^ p.2)) := by
  let g : α × ℕ → ℝ := fun p =>
    Real.exp (-π * q p.1) * ((lagEval m p.2 (2 * π * q p.1) / (p.2.factorial : ℝ)) * x ^ p.2)
  have hx1 : |x| < 1 := by linarith
  have h1mx : 0 < 1 - |x| := by linarith
  have hratio : |x| / (1 - |x|) ≤ 1 / 4 := by
    rw [div_le_iff₀ h1mx]; linarith
  have hrow_abs : ∀ a : α,
      Summable (fun k : ℕ => ‖g (a, k)‖) ∧
      (∑' k : ℕ, ‖g (a, k)‖) ≤ ((1 - |x|) ^ m)⁻¹ * Real.exp (-(π / 2) * q a) := by
    intro a
    have hnb := hasSum_laguerre_gen hm (-(2 * π * q a)) |x| (by simpa only [abs_abs] using hx1)
    have hdom_has := hnb.mul_left (Real.exp (-π * q a))
    have hle_k : ∀ k : ℕ, ‖g (a, k)‖ ≤
        Real.exp (-π * q a) * ((lagEval m k (-(2 * π * q a)) / (k.factorial : ℝ)) * |x| ^ k) := by
      intro k
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_div,
        abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k)), abs_pow]
      have hl := abs_lagEval_le (m := m) k (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hq_nn a))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg _) _))
        (Real.exp_pos _).le
    have hs := hdom_has.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_k
    refine ⟨hs, ?_⟩
    calc ∑' k, ‖g (a, k)‖
        ≤ Real.exp (-π * q a) * (((1 - |x|) ^ m)⁻¹ * Real.exp (-( -(2 * π * q a)) * |x| / (1 - |x|))) := by
          rw [← hdom_has.tsum_eq]
          exact hs.tsum_le_tsum hle_k hdom_has.summable
      _ = ((1 - |x|) ^ m)⁻¹ * (Real.exp (-π * q a) * Real.exp (2 * π * q a * (|x| / (1 - |x|)))) := by
          have : -( -(2 * π * q a)) * |x| / (1 - |x|) = 2 * π * q a * (|x| / (1 - |x|)) := by ring
          rw [this]; ring
      _ ≤ ((1 - |x|) ^ m)⁻¹ * Real.exp (-(π / 2) * q a) := by
          rw [← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
          have hpi : 0 ≤ π * q a := mul_nonneg Real.pi_pos.le (hq_nn a)
          nlinarith
  have houter : Summable (fun a => ∑' k, ‖g (a, k)‖) :=
    (hq_sum.mul_left (((1 - |x|) ^ m)⁻¹)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun a => (hrow_abs a).2)
  exact ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun a => (hrow_abs a).1, houter⟩).of_norm

private theorem poisson_laguerre_ut {m : ℕ} (hm : 1 ≤ m)
    (R : Fin (2 * m) → Fin (2 * m) → ℝ)
    (hdiag : ∀ i, 0 < R i i) (hdet : ∏ i, R i i = 1) (k : ℕ) :
    Summable (fun z : Fin (2 * m) → ℤ =>
      Real.exp (-π * ∑ i, (utVec R z i) ^ 2) * lagEval m k (2 * π * ∑ i, (utVec R z i) ^ 2)) ∧
    Summable (fun w : Fin (2 * m) → ℤ =>
      Real.exp (-π * ∑ i, (dualVec R w 0 i) ^ 2) * lagEval m k (2 * π * ∑ i, (dualVec R w 0 i) ^ 2)) ∧
    (∑' z : Fin (2 * m) → ℤ,
      Real.exp (-π * ∑ i, (utVec R z i) ^ 2) * lagEval m k (2 * π * ∑ i, (utVec R z i) ^ 2)) =
    (-1 : ℝ) ^ k * ∑' w : Fin (2 * m) → ℤ,
      Real.exp (-π * ∑ i, (dualVec R w 0 i) ^ 2) * lagEval m k (2 * π * ∑ i, (dualVec R w 0 i) ^ 2) := by
  let qL : (Fin (2 * m) → ℤ) → ℝ := fun z => ∑ i, (utVec R z i) ^ 2
  let qR : (Fin (2 * m) → ℤ) → ℝ := fun w => ∑ i, (dualVec R w 0 i) ^ 2
  have hqL_nn : ∀ z, 0 ≤ qL z := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqR_nn : ∀ w, 0 ≤ qR w := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, _, hsL0⟩ := summable_exp_ut (2 * m) R hdiag (t := 1 / 2) (by norm_num)
  obtain ⟨_, _, hsR0⟩ := poisson_gauss_ut_summable_dual (2 * m) R hdiag (t := 2) (by norm_num)
  have hqL_sum : Summable (fun z => Real.exp (-(π / 2) * qL z)) :=
    (hsL0 0).1.congr fun z => by congr 1; simp only [qL, Pi.zero_apply, add_zero]; ring
  have hqR_sum : Summable (fun w => Real.exp (-(π / 2) * qR w)) :=
    (hsR0 0).1.congr fun w => by congr 1; simp only [qR]; ring
  let a : ℕ → ℝ := fun j =>
    ∑' z, Real.exp (-π * qL z) * (lagEval m j (2 * π * qL z) / (j.factorial : ℝ))
  let b : ℕ → ℝ := fun j =>
    ∑' w, Real.exp (-π * qR w) * ((-1 : ℝ) ^ j * (lagEval m j (2 * π * qR w) / (j.factorial : ℝ)))
  have hfact_pos : ∀ j : ℕ, (0 : ℝ) < (j.factorial : ℝ) := fun j => Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hsumL_k : ∀ j, Summable (fun z => Real.exp (-π * qL z) * (lagEval m j (2 * π * qL z) / (j.factorial : ℝ))) := by
    intro j
    have hs := (summable_lag_gauss hqL_nn hqL_sum hm (x := (1 / 5 : ℝ)) (by norm_num)).comp_injective
      (i := fun z => (z, j)) (fun _ _ h => (Prod.mk.inj h).1)
    have hs' := hs.div_const ((1 / 5 : ℝ) ^ j)
    refine hs'.congr fun z => by
      change Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * (1 / 5 : ℝ) ^ j) / (1 / 5 : ℝ) ^ j = _
      rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hsumR_k : ∀ j, Summable (fun w => Real.exp (-π * qR w) * (lagEval m j (2 * π * qR w) / (j.factorial : ℝ))) := by
    intro j
    have hs := (summable_lag_gauss hqR_nn hqR_sum hm (x := (1 / 5 : ℝ)) (by norm_num)).comp_injective
      (i := fun w => (w, j)) (fun _ _ h => (Prod.mk.inj h).1)
    have hs' := hs.div_const ((1 / 5 : ℝ) ^ j)
    refine hs'.congr fun w => by
      change Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * (1 / 5 : ℝ) ^ j) / (1 / 5 : ℝ) ^ j = _
      rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have hseries_eq : ∀ x : ℝ, |x| ≤ 1 / 5 → ∑' j, a j * x ^ j = ∑' j, b j * x ^ j := by
    intro x hx
    have hx1 : |x| < 1 := by linarith
    have h1mx : 0 < 1 - x := by linarith [(abs_lt.mp hx1).2]
    have h1px : 0 < 1 + x := by linarith [(abs_lt.mp hx1).1]
    have hsL := summable_lag_gauss hqL_nn hqL_sum hm hx
    have hsR := summable_lag_gauss hqR_nn hqR_sum hm (x := -x) (by simpa only [abs_neg] using hx)
    have hLHS : (∑' j, a j * x ^ j) =
        ((1 - x) ^ m)⁻¹ * ∑' z, Real.exp (-π * ((1 + x) / (1 - x)) * qL z) := by
      have ha_eq : ∀ j, a j * x ^ j =
          ∑' z, Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * x ^ j) := by
        intro j; dsimp only [a]; rw [← tsum_mul_right]; refine tsum_congr fun z => by ring
      simp_rw [ha_eq]
      have hswL : (∑' j, ∑' z, Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * x ^ j)) =
          ∑' z, ∑' j, Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * x ^ j) := by
        have h1 := hsL.tsum_prod' (fun z => hsL.comp_injective (i := fun j => (z, j)) (fun _ _ h => (Prod.mk.inj h).2))
        have h2 := hsL.prod_symm.tsum_prod' (fun j => hsL.comp_injective (i := fun z => (z, j)) (fun _ _ h => (Prod.mk.inj h).1))
        have h3 := (Equiv.prodComm ℕ (Fin (2 * m) → ℤ)).tsum_eq
          (fun p => Real.exp (-π * qL p.1) * ((lagEval m p.2 (2 * π * qL p.1) / (p.2.factorial : ℝ)) * x ^ p.2))
        exact (h2.symm.trans (h3.trans h1))
      rw [hswL]
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [tsum_mul_left, (hasSum_laguerre_gen hm (2 * π * qL z) x hx1).tsum_eq, mul_left_comm]
      congr 1
      rw [← Real.exp_add]; congr 1; field_simp [h1mx.ne']; ring
    have hRHS : (∑' j, b j * x ^ j) =
        ((1 + x) ^ m)⁻¹ * ∑' w, Real.exp (-π * ((1 - x) / (1 + x)) * qR w) := by
      have hb_eq : ∀ j, b j * x ^ j =
          ∑' w, Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * (-x) ^ j) := by
        intro j; dsimp only [b]; rw [← tsum_mul_right]; refine tsum_congr fun w => ?_
        rw [show (-x) ^ j = (-1 : ℝ) ^ j * x ^ j by rw [← mul_pow, neg_one_mul]]; ring
      simp_rw [hb_eq]
      have hswR : (∑' j, ∑' w, Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * (-x) ^ j)) =
          ∑' w, ∑' j, Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * (-x) ^ j) := by
        have h1 := hsR.tsum_prod' (fun w => hsR.comp_injective (i := fun j => (w, j)) (fun _ _ h => (Prod.mk.inj h).2))
        have h2 := hsR.prod_symm.tsum_prod' (fun j => hsR.comp_injective (i := fun w => (w, j)) (fun _ _ h => (Prod.mk.inj h).1))
        have h3 := (Equiv.prodComm ℕ (Fin (2 * m) → ℤ)).tsum_eq
          (fun p => Real.exp (-π * qR p.1) * ((lagEval m p.2 (2 * π * qR p.1) / (p.2.factorial : ℝ)) * (-x) ^ p.2))
        exact (h2.symm.trans (h3.trans h1))
      rw [hswR]
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      rw [tsum_mul_left, (hasSum_laguerre_gen hm (2 * π * qR w) (-x) (by simpa only [abs_neg] using hx1)).tsum_eq,
        show (1 : ℝ) - -x = 1 + x by ring, mul_left_comm]
      congr 1
      rw [← Real.exp_add]; congr 1; field_simp [h1px.ne']; ring
    rw [hLHS, hRHS]
    have ht : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
    have hp := poisson_gauss_even_unit R hdiag hdet ht
    rw [hp, inv_div]
    have hcoeff : ((1 - x) ^ m)⁻¹ * (((1 + x) / (1 - x)) ^ m)⁻¹ = ((1 + x) ^ m)⁻¹ := by
      rw [div_pow, inv_div]
      field_simp [h1mx.ne', h1px.ne']
    rw [← mul_assoc, hcoeff]
  have hsa_abs : ∀ x : ℝ, |x| ≤ 1 / 5 → Summable (fun j => |a j| * |x| ^ j) := by
    intro x hx
    have hs := (summable_lag_gauss hqL_nn hqL_sum hm (x := |x|) (by simpa only [abs_abs] using hx)).norm
    have houter : Summable (fun j => ∑' z, ‖Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * |x| ^ j)‖) :=
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hs.prod_symm).2
    refine houter.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have hle : |a j| ≤ ∑' z, ‖Real.exp (-π * qL z) * (lagEval m j (2 * π * qL z) / (j.factorial : ℝ))‖ :=
      norm_tsum_le_tsum_norm (hsumL_k j).norm
    calc |a j| * |x| ^ j
        ≤ (∑' z, ‖Real.exp (-π * qL z) * (lagEval m j (2 * π * qL z) / (j.factorial : ℝ))‖) * |x| ^ j :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg _) _)
      _ = ∑' z, ‖Real.exp (-π * qL z) * ((lagEval m j (2 * π * qL z) / (j.factorial : ℝ)) * |x| ^ j)‖ := by
          rw [← tsum_mul_right]; refine tsum_congr fun z => ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]; ring
  have hsb_abs : ∀ x : ℝ, |x| ≤ 1 / 5 → Summable (fun j => |b j| * |x| ^ j) := by
    intro x hx
    have hs := (summable_lag_gauss hqR_nn hqR_sum hm (x := |x|) (by simpa only [abs_abs] using hx)).norm
    have houter : Summable (fun j => ∑' w, ‖Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * |x| ^ j)‖) :=
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hs.prod_symm).2
    refine houter.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have hle : |b j| ≤ ∑' w, ‖Real.exp (-π * qR w) * (lagEval m j (2 * π * qR w) / (j.factorial : ℝ))‖ := by
      have hs0 : Summable (fun w => Real.exp (-π * qR w) * ((-1 : ℝ) ^ j * (lagEval m j (2 * π * qR w) / (j.factorial : ℝ)))) :=
        ((hsumR_k j).mul_left ((-1 : ℝ) ^ j)).congr fun w => by ring
      have h1 := norm_tsum_le_tsum_norm hs0.norm
      refine h1.trans (le_of_eq (tsum_congr fun w => ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
    calc |b j| * |x| ^ j
        ≤ (∑' w, ‖Real.exp (-π * qR w) * (lagEval m j (2 * π * qR w) / (j.factorial : ℝ))‖) * |x| ^ j :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg _) _)
      _ = ∑' w, ‖Real.exp (-π * qR w) * ((lagEval m j (2 * π * qR w) / (j.factorial : ℝ)) * |x| ^ j)‖ := by
          rw [← tsum_mul_right]; refine tsum_congr fun w => ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]; ring
  have hab := power_series_coeff_eq k a b (1 / 5) (by norm_num) hsa_abs hsb_abs hseries_eq
  have hsl : Summable (fun z => Real.exp (-π * qL z) * lagEval m k (2 * π * qL z)) :=
    ((hsumL_k k).mul_right (k.factorial : ℝ)).congr fun z => by
      rw [mul_assoc, div_mul_cancel₀ _ (hfact_pos k).ne']
  have hsr : Summable (fun w => Real.exp (-π * qR w) * lagEval m k (2 * π * qR w)) :=
    ((hsumR_k k).mul_right (k.factorial : ℝ)).congr fun w => by
      rw [mul_assoc, div_mul_cancel₀ _ (hfact_pos k).ne']
  refine ⟨hsl, hsr, ?_⟩
  have hmul := congrArg (· * (k.factorial : ℝ)) hab
  dsimp only [a, b] at hmul
  rw [← tsum_mul_right, ← tsum_mul_right] at hmul
  have hl' : (∑' z, Real.exp (-π * qL z) * (lagEval m k (2 * π * qL z) / (k.factorial : ℝ)) * (k.factorial : ℝ)) =
      ∑' z, Real.exp (-π * qL z) * lagEval m k (2 * π * qL z) :=
    tsum_congr fun z => by rw [mul_assoc, div_mul_cancel₀ _ (hfact_pos k).ne']
  have hr' : (∑' w, Real.exp (-π * qR w) * ((-1 : ℝ) ^ k * (lagEval m k (2 * π * qR w) / (k.factorial : ℝ))) * (k.factorial : ℝ)) =
      (-1 : ℝ) ^ k * ∑' w, Real.exp (-π * qR w) * lagEval m k (2 * π * qR w) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun w => by
      have := (hfact_pos k).ne'
      field_simp [this]
  rw [hl', hr'] at hmul
  exact hmul

/-- **Master Cohn–Elkies Certificate Theorem**: any passing integer SOS certificate `ceCertCheck`
in even dimension `d = 2m ≥ 2` certifies `γ_{2m} ≤ gNum / gDen` for every upper-triangular
real basis `R` with positive diagonal. -/
theorem cohnElkies_upperTriangular_of_cert
    (m p0 q0 b1 b2 gNum gDen : ℕ) (cs A1 B1 A2 B2 : List ℤ)
    (hm : 1 ≤ m) (hq : 0 < q0) (hgDen : 0 < gDen)
    (hpi : p0 * gDen * 100000000 ≤ q0 * 2 * 314159265 * gNum)
    (hcert : ceCertCheck m p0 q0 b1 b2 cs A1 B1 A2 B2 = true)
    (R : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hdiag : ∀ u : Fin (2 * m), 0 < R u u) :
    ∃ z : Fin (2 * m) → ℤ, z ≠ 0 ∧
      ∑ u : Fin (2 * m), (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ u : Fin (2 * m), R u u ^ 2) ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ)) := by
  let D : ℝ := ∏ u : Fin (2 * m), R u u
  have hD_pos : 0 < D := Finset.prod_pos fun u _ => hdiag u
  have hdm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let sc : ℝ := D ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ))
  have hsc_pos : 0 < sc := Real.rpow_pos_of_pos hD_pos _
  have hsc_pow : sc ^ (2 * m) = D := by
    dsimp only [sc]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, one_div_mul_cancel hdm_pos.ne', Real.rpow_one]
  let R1 : Fin (2 * m) → Fin (2 * m) → ℝ := fun i j => R i j / sc
  have hdiag1 : ∀ i, 0 < R1 i i := fun i => div_pos (hdiag i) hsc_pos
  have hdet1 : ∏ i, R1 i i = 1 := by
    dsimp only [R1]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsc_pow,
      div_self hD_pos.ne']
  -- Unpack `ceCertCheck`
  set pq := buildLaguerrePair m cs
  set P := pq.1
  set Q := pq.2
  have hc' : decide (0 < polyConst P) = true ∧ decide (polyConst P ≤ polyConst Q) = true ∧
      polyAllNonneg (sosDiff b1 (polyScaleZ (-1) (polyShiftScaleZ (p0 : ℤ) (q0 : ℤ) P)) A1 B1) = true ∧
      polyHeadPos (sosDiff b1 (polyScaleZ (-1) (polyShiftScaleZ (p0 : ℤ) (q0 : ℤ) P)) A1 B1) = true ∧
      polyAllNonneg (sosDiff b2 Q A2 B2) = true := by
    unfold ceCertCheck at hcert
    dsimp only at hcert
    simp only [Bool.and_eq_true] at hcert
    exact ⟨hcert.1.1.1.1, hcert.1.1.1.2, hcert.1.1.2, hcert.1.2, hcert.2⟩
  have hP0_pos : 0 < polyEvalZ P 0 := by rw [polyEvalZ_zero]; exact_mod_cast (of_decide_eq_true hc'.1)
  have hPQ0 : polyEvalZ P 0 ≤ polyEvalZ Q 0 := by
    rw [polyEvalZ_zero, polyEvalZ_zero]; exact_mod_cast (of_decide_eq_true hc'.2.1)
  have hqR : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr hq
  have hP_neg : ∀ u : ℝ, (p0 : ℝ) / (q0 : ℝ) ≤ u → polyEvalZ P u < 0 := by
    intro u hu
    let t : ℝ := (q0 : ℝ) * u - (p0 : ℝ)
    have ht_nn : 0 ≤ t := by
      dsimp only [t]; rw [div_le_iff₀ hqR] at hu; linarith
    have hs := sos_pos hc'.2.2.1 hc'.2.2.2.1 ht_nn
    rw [polyEvalZ_scale, polyEvalZ_shiftScale (p0 : ℤ) (q0 : ℤ) P t (by exact_mod_cast hqR.ne')] at hs
    have hu_eq : (((p0 : ℤ) : ℝ) + t) / ((q0 : ℤ) : ℝ) = u := by
      push_cast; dsimp only [t]; field_simp [hqR.ne']; ring
    rw [hu_eq, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hs
    have hqpow : 0 < (q0 : ℝ) ^ (P.length - 1) := pow_pos hqR _
    nlinarith
  have hQ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ polyEvalZ Q u := fun u hu => sos_nonneg hc'.2.2.2.2 hu
  -- Poisson summation for `P` and `Q`
  let qL : (Fin (2 * m) → ℤ) → ℝ := fun z => ∑ i, (utVec R1 z i) ^ 2
  let qR : (Fin (2 * m) → ℤ) → ℝ := fun w => ∑ i, (dualVec R1 w 0 i) ^ 2
  let fL : (Fin (2 * m) → ℤ) → ℝ := fun z => Real.exp (-π * qL z) * polyEvalZ P (2 * π * qL z)
  let fR : (Fin (2 * m) → ℤ) → ℝ := fun w => Real.exp (-π * qR w) * polyEvalZ Q (2 * π * qR w)
  have hPQ_eval : ∀ u,
      polyEvalZ P u = ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * lagEval m k u ∧
      polyEvalZ Q u = ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * ((-1 : ℝ) ^ k * lagEval m k u) := by
    intro u
    simpa only [P, Q, pq, buildLaguerrePair, zero_add] using buildLaguerrePairAux_eval m 0 cs u
  have hfL_sum : Summable fL := by
    have h := summable_sum (s := Finset.range cs.length) fun k _ =>
      ((poisson_laguerre_ut hm R1 hdiag1 hdet1 k).1.mul_left (cs.getD k 0 : ℝ))
    refine h.congr fun z => by
      dsimp only [fL]; rw [(hPQ_eval _).1]; conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [qL]; ring
  have hfR_sum : Summable fR := by
    have h := summable_sum (s := Finset.range cs.length) fun k _ =>
      ((poisson_laguerre_ut hm R1 hdiag1 hdet1 k).2.1.mul_left ((cs.getD k 0 : ℝ) * (-1 : ℝ) ^ k))
    refine h.congr fun w => by
      dsimp only [fR]; rw [(hPQ_eval _).2]; conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [qR]; ring
  have hpoisson : ∑' z, fL z = ∑' w, fR w := by
    calc ∑' z, fL z
        = ∑' z, ∑ k ∈ Finset.range cs.length,
            (cs.getD k 0 : ℝ) * (Real.exp (-π * qL z) * lagEval m k (2 * π * qL z)) :=
          tsum_congr fun z => by
            dsimp only [fL]; rw [(hPQ_eval _).1]
            exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => by ring)
      _ = ∑ k ∈ Finset.range cs.length, ∑' z,
            (cs.getD k 0 : ℝ) * (Real.exp (-π * qL z) * lagEval m k (2 * π * qL z)) :=
          Summable.tsum_finsetSum fun k _ => (poisson_laguerre_ut hm R1 hdiag1 hdet1 k).1.mul_left _
      _ = ∑ k ∈ Finset.range cs.length, ∑' w,
            (cs.getD k 0 : ℝ) * (-1 : ℝ) ^ k * (Real.exp (-π * qR w) * lagEval m k (2 * π * qR w)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [tsum_mul_left, tsum_mul_left, (poisson_laguerre_ut hm R1 hdiag1 hdet1 k).2.2]; ring
      _ = ∑' w, ∑ k ∈ Finset.range cs.length,
            (cs.getD k 0 : ℝ) * (-1 : ℝ) ^ k * (Real.exp (-π * qR w) * lagEval m k (2 * π * qR w)) :=
          (Summable.tsum_finsetSum fun k _ => (poisson_laguerre_ut hm R1 hdiag1 hdet1 k).2.1.mul_left _).symm
      _ = ∑' w, fR w :=
          tsum_congr fun w => by
            dsimp only [fR]; rw [(hPQ_eval _).2]
            exact ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => by ring)).symm
  -- Suppose for contradiction every nonzero `z` exceeds `gNum / gDen` in scaled norm squared
  have hpi_lo : (314159265 : ℝ) / 100000000 < π := by
    have := Real.pi_gt_d20; norm_num at this; linarith
  have hu0_bound : (p0 : ℝ) / (q0 : ℝ) ≤ 2 * π * ((gNum : ℝ) / (gDen : ℝ)) := by
    have hgDenR : (0 : ℝ) < (gDen : ℝ) := Nat.cast_pos.mpr hgDen
    have hnat : (p0 : ℝ) * (gDen : ℝ) * 100000000 ≤ (q0 : ℝ) * 2 * 314159265 * (gNum : ℝ) := by
      exact_mod_cast hpi
    have h1 : (p0 : ℝ) / (q0 : ℝ) ≤ 2 * ((314159265 : ℝ) / 100000000) * ((gNum : ℝ) / (gDen : ℝ)) := by
      rw [div_le_iff₀ hqR]
      have : 2 * ((314159265 : ℝ) / 100000000) * ((gNum : ℝ) / (gDen : ℝ)) * (q0 : ℝ) =
          ((q0 : ℝ) * 2 * 314159265 * (gNum : ℝ)) / ((gDen : ℝ) * 100000000) := by ring
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    have hgn_nn : 0 ≤ (gNum : ℝ) / (gDen : ℝ) := by positivity
    nlinarith
  have hex : ∃ z : Fin (2 * m) → ℤ, z ≠ 0 ∧ qL z ≤ (gNum : ℝ) / (gDen : ℝ) := by
    by_contra hall
    push Not at hall
    let z0 : Fin (2 * m) → ℤ := fun i => if i.val = 0 then 1 else 0
    have hz0_ne : z0 ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp [z0] at this
    have hfL_le : ∀ z : Fin (2 * m) → ℤ, fL z ≤ if z = 0 then fL 0 else if z = z0 then fL z0 else 0 := by
      intro z
      by_cases h0 : z = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : z = z0
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have hgt := hall z h0
          have hu : (p0 : ℝ) / (q0 : ℝ) ≤ 2 * π * qL z := by
            have := Real.pi_pos; nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hP_neg _ hu).le
    have hfL_z0_neg : fL z0 < 0 := by
      have hgt := hall z0 hz0_ne
      have hu : (p0 : ℝ) / (q0 : ℝ) ≤ 2 * π * qL z0 := by
        have := Real.pi_pos; nlinarith
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hP_neg _ hu)
    let S : Finset (Fin (2 * m) → ℤ) := {0, z0}
    have hL_lt : ∑' z, fL z < fL 0 := by
      have hle_sum : ∑' z, fL z ≤ ∑' z, (if z = 0 then fL 0 else if z = z0 then fL z0 else 0) :=
        hfL_sum.tsum_le_tsum hfL_le <|
          (summable_of_ne_finset_zero (s := S) fun z hz => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            simp [hz.1, hz.2])
      have hfin_eq : (∑' z, (if z = 0 then fL 0 else if z = z0 then fL z0 else 0)) = fL 0 + fL z0 := by
        rw [tsum_eq_sum (s := S) fun z hz => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [hz.1, hz.2]]
        rw [Finset.sum_pair hz0_ne.symm]
        simp [hz0_ne]
      linarith
    have hR_ge : fR 0 ≤ ∑' w, fR w := by
      have hle : ∀ w, (if w = 0 then fR 0 else 0) ≤ fR w := by
        intro w
        by_cases h0 : w = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, fR]
          exact mul_nonneg (Real.exp_pos _).le (hQ_nn _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      calc fR 0 = ∑' w, (if w = 0 then fR 0 else 0) := (tsum_ite_eq (0 : Fin (2 * m) → ℤ) (fun _ => fR 0)).symm
        _ ≤ ∑' w, fR w := (summable_of_ne_finset_zero (s := {0}) fun w hw => by simp at hw; simp [hw]).tsum_le_tsum hle hfR_sum
    have hfL0 : fL 0 = polyEvalZ P 0 := by
      have h0 : qL 0 = 0 := by simp [qL, utVec]
      simp [fL, h0]
    have hfR0 : fR 0 = polyEvalZ Q 0 := by
      have h0 : qR 0 = 0 := by simp [qR, dualVec_zero]
      simp [fR, h0]
    linarith
  obtain ⟨z, hz_ne, hz_le⟩ := hex
  refine ⟨z, hz_ne, ?_⟩
  have hqL_scale : ∑ u : Fin (2 * m), (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 = sc ^ 2 * qL z := by
    dsimp only [qL, utVec, R1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hin : ∑ t ∈ Finset.Ici u, R u t / sc * (z t : ℝ) =
        (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) / sc := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hin, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hsc_pos.ne')]
  have hprod_eq : (∏ u : Fin (2 * m), R u u ^ 2) ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ)) = sc ^ 2 := by
    rw [Finset.prod_pow]
    dsimp only [sc, D]
    rw [← Real.rpow_natCast (∏ u, R u u) 2, ← Real.rpow_mul hD_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hD_pos.le, mul_comm]
  rw [hqL_scale, hprod_eq]
  nlinarith [sq_pos_of_pos hsc_pos]

#print axioms cohnElkies_upperTriangular_of_cert

end HermiteSVP.Bkz.CohnElkies

