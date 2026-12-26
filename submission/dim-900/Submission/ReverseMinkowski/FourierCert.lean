import Submission.ReverseMinkowski.Core

/-!
# Pure-Integer Sum-of-Squares Verifier for `(-1)`-Eigenfunction Reverse Minkowski Certificates

Defines a pure-`Int`/`Nat` executable certificate checker `checkRMOddCertI` (with zero `Rat`
reduction inside `decide`) and proves its end-to-end soundness theorem `checkRMOddCertI_sound`
against `Core.odd_eigenfunction_rm_bound`:

For dimension `d ≥ 1`, denominator `D > 0`, rational lower bound `u0Num / u0Den ≤ 2π`, and
odd Laguerre coefficients `bOdd : List Int`:
- `S_k(u) = (2^k · k!) · L_k^{(d/2 - 1)}(u) ∈ ℤ[u]` (`scaledLaguerreI d k`),
- `H(u) = ∑_{j} bOdd[j] · S_{2j+1}(u) ∈ ℤ[u]`,
- `F(y) = u0Den^{deg} · (2 · H(u0Num / u0Den + y) - D) ∈ ℤ[y]`,
- Exact pure-integer SOS identity on `y ∈ [0, ∞)`:
    `M · F(y) = (A(y)² + B(y)²) · N(y) + R(y)`   (`M > 0`, `N, R : List Nat`),
- Bound inequality:
    `(D - 2 · H(0)) · boundDen ≤ boundNum · D`.

Soundness conclusion: for EVERY unit-covolume upper-triangular lattice `R` in dimension `d`
with `λ₁(L) ≥ 1` and `λ₁(L^*) ≥ 1`, `ρ_1(L) ≤ boundNum / boundDen`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace ReverseMinkowski.FourierCert

open scoped BigOperators Nat
open ReverseMinkowski.PoissonLaguerre ReverseMinkowski.Core

/-! ## Section 1: Pure-Integer Polynomial Arithmetic & Real Evaluation -/

def polyEvalR : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * polyEvalR cs x

def polyAddI : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddI as bs

def polyScaleI (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

def polySubI (p q : List Int) : List Int :=
  polyAddI p (polyScaleI (-1) q)

def polyMulI : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddI (polyScaleI a q) (0 :: polyMulI as q)

def polyPowI (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMulI (polyPowI p n) p

def polyTrimI (p : List Int) : List Int :=
  (p.reverse.dropWhile (· == 0)).reverse

def polyOfNat (p : List Nat) : List Int :=
  p.map Int.ofNat

def polyEqI (p q : List Int) : Bool :=
  polyTrimI p == polyTrimI q

theorem polyEvalR_add (p q : List Int) (x : ℝ) :
    polyEvalR (polyAddI p q) x = polyEvalR p x + polyEvalR q x := by
  induction p generalizing q with
  | nil => simp [polyAddI, polyEvalR]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddI, polyEvalR]
    | cons b bs =>
      simp only [polyAddI, polyEvalR, Int.cast_add, ih bs]
      ring

theorem polyEvalR_scale (c : Int) (p : List Int) (x : ℝ) :
    polyEvalR (polyScaleI c p) x = (c : ℝ) * polyEvalR p x := by
  induction p with
  | nil => simp [polyScaleI, polyEvalR]
  | cons a as ih =>
    have hcons : polyScaleI c (a :: as) = (c * a) :: polyScaleI c as := rfl
    rw [hcons, polyEvalR, polyEvalR, Int.cast_mul, ih]
    ring

theorem polyEvalR_sub (p q : List Int) (x : ℝ) :
    polyEvalR (polySubI p q) x = polyEvalR p x - polyEvalR q x := by
  unfold polySubI
  rw [polyEvalR_add, polyEvalR_scale]
  norm_num; ring

theorem polyEvalR_mul (p q : List Int) (x : ℝ) :
    polyEvalR (polyMulI p q) x = polyEvalR p x * polyEvalR q x := by
  induction p with
  | nil => simp [polyMulI, polyEvalR]
  | cons a as ih =>
    simp only [polyMulI, polyEvalR_add, polyEvalR_scale, polyEvalR, Int.cast_zero, zero_add, ih]
    ring

theorem polyEvalR_pow (p : List Int) (n : Nat) (x : ℝ) :
    polyEvalR (polyPowI p n) x = (polyEvalR p x) ^ n := by
  induction n with
  | zero => simp [polyPowI, polyEvalR]
  | succ n ih => simp [polyPowI, polyEvalR_mul, ih, pow_succ]

theorem polyEvalR_append_zeros (p : List Int) (k : Nat) (x : ℝ) :
    polyEvalR (p ++ List.replicate k 0) x = polyEvalR p x := by
  induction p with
  | nil =>
    simp only [List.nil_append, polyEvalR]
    induction k with
    | zero => simp [polyEvalR]
    | succ k ihk => simp [List.replicate_succ, polyEvalR, ihk]
  | cons a as ih =>
    simp [polyEvalR, ih]

private theorem polyEvalR_dropLeading_rev (r : List Int) (x : ℝ) :
    polyEvalR (r.dropWhile (· == 0)).reverse x = polyEvalR r.reverse x := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha
      have hdw : ((0 : Int) :: as).dropWhile (· == 0) = as.dropWhile (· == 0) := by
        simp [List.dropWhile]
      rw [hdw, ih]
      have hrep : as.reverse ++ [0] = as.reverse ++ List.replicate 1 0 := rfl
      simpa [List.reverse_cons, hrep] using (polyEvalR_append_zeros as.reverse 1 x).symm
    · have hbeq : (a == 0) = false := beq_false_of_ne ha
      have hdw : (a :: as).dropWhile (· == 0) = a :: as := by
        simp [List.dropWhile, hbeq]
      rw [hdw]

theorem polyEvalR_trim (p : List Int) (x : ℝ) :
    polyEvalR (polyTrimI p) x = polyEvalR p x := by
  unfold polyTrimI
  simpa using polyEvalR_dropLeading_rev p.reverse x

theorem polyEvalR_ofNat_nonneg (p : List Nat) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ polyEvalR (polyOfNat p) x := by
  induction p with
  | nil => simp [polyOfNat, polyEvalR]
  | cons a as ih =>
    simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg hx ih)

theorem polyEvalR_eq_sum (p : List Int) (x : ℝ) :
    polyEvalR p x = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * x ^ j := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a as ih =>
    simp only [polyEvalR, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

theorem polyEvalR_zero (p : List Int) :
    polyEvalR p 0 = (p.headD 0 : ℝ) := by
  cases p <;> simp [polyEvalR]

theorem polyEvalR_of_polyEqI {p q : List Int} (h : polyEqI p q = true) (x : ℝ) :
    polyEvalR p x = polyEvalR q x := by
  have ht : polyTrimI p = polyTrimI q := beq_iff_eq.mp h
  rw [← polyEvalR_trim p x, ht, polyEvalR_trim]

/-! ## Section 2: Integer-Scaled Generalized Laguerre Polynomials `S_k` -/

def fallEven (d k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => fallEven d k m * (d + 2 * k - 2 - 2 * m)

private theorem fallEven_eq_real {d k m : Nat} (hd : 1 ≤ d) (hmk : m ≤ k) :
    (fallEven d k m : ℝ) =
      (2 : ℝ) ^ m * (m.factorial : ℝ) * Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) m := by
  induction m with
  | zero => simp [fallEven, Ring.choose]
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hmk)
    have hsmul := Ring.choose_smul_choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (Nat.le_succ m)
    have hch : Nat.choose (m + 1) m = m + 1 := Nat.choose_succ_self_right m
    have hsub : m.succ - m = 1 := by omega
    rw [hch, hsub, Ring.choose_one_right, nsmul_eq_mul] at hsmul
    have hsub_ge : 2 * m + 2 ≤ d + 2 * k := by omega
    have hcast_fac : ((d + 2 * k - 2 - 2 * m : Nat) : ℝ) =
        2 * (((d : ℝ) / 2 - 1 + (k : ℝ)) - (m : ℝ)) := by
      have h1 : d + 2 * k - 2 - 2 * m = d + 2 * k - (2 * m + 2) := by omega
      rw [h1, Nat.cast_sub hsub_ge]
      push_cast; ring
    simp only [fallEven, Nat.cast_mul, ih', hcast_fac, pow_succ, Nat.factorial_succ]
    push_cast
    calc
      (2 : ℝ) ^ m * (m.factorial : ℝ) * Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) m *
          (2 * ((d : ℝ) / 2 - 1 + (k : ℝ) - (m : ℝ)))
          = (2 : ℝ) ^ m * 2 * (m.factorial : ℝ) *
              (Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) m *
                ((d : ℝ) / 2 - 1 + (k : ℝ) - (m : ℝ))) := by ring
      _ = (2 : ℝ) ^ m * 2 * (m.factorial : ℝ) *
            (((m : ℝ) + 1) * Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (m + 1)) := by
          rw [← hsmul]; push_cast; ring
      _ = (2 : ℝ) ^ m * 2 * (((m : ℝ) + 1) * (m.factorial : ℝ)) *
            Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (m + 1) := by ring

/-- Exact integer polynomial `S_k(u) = (2^k · k!) · L_k^{(d/2 - 1)}(u) ∈ ℤ[u]`. -/
def scaledLaguerreI (d k : Nat) : List Int :=
  (List.range (k + 1)).map fun j =>
    let coeff : Int := (2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat)
    if j % 2 == 0 then coeff else -coeff

theorem polyEvalR_scaledLaguerreI {d : Nat} (hd : 1 ≤ d) (k : Nat) (u : ℝ) :
    polyEvalR (scaledLaguerreI d k) u =
      ((2 ^ k * k.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) k u := by
  rw [polyEvalR_eq_sum]
  unfold scaledLaguerreI laguerrePoly
  simp only [List.length_map, List.length_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k + 1 := Finset.mem_range.mp hj
  have hget : ((List.range (k + 1)).map fun j =>
      let coeff : Int := (2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat)
      if j % 2 == 0 then coeff else -coeff).getD j 0 =
      let coeff : Int := (2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat)
      if j % 2 == 0 then coeff else -coeff := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjk]
  rw [hget]
  have hsign : (if j % 2 == 0 then (1 : ℝ) else (-1 : ℝ)) = (-1 : ℝ) ^ j := by
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      simp [hmod, pow_succ, pow_mul]
  have hcoeff_cast :
      (((if j % 2 == 0 then
          ((2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat) : Int)
        else -((2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat) : Int)) : Int) : ℝ) =
      (-1 : ℝ) ^ j * ((2 : ℝ) ^ j * (Nat.choose k j : ℝ) * (fallEven d k (k - j) : ℝ)) := by
    split_ifs with h
    · have h1 : (-1 : ℝ) ^ j = 1 := by simpa [h] using hsign.symm
      rw [h1, one_mul]; push_cast; rfl
    · have h1 : (-1 : ℝ) ^ j = -1 := by simpa [h] using hsign.symm
      rw [h1]; push_cast; ring
  rw [hcoeff_cast, fallEven_eq_real hd (Nat.sub_le k j)]
  have hch_fac : (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) * (j.factorial : ℝ) =
      (k.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hjk)
    have hcast : ((k.choose j * j.factorial * (k - j).factorial : Nat) : ℝ) = (k.factorial : ℝ) :=
      by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hpow2 : (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hjk)]
  have hneg : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
  have hjfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hneg]
  push_cast
  have hstep :
      (2 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ)) =
        (2 : ℝ) ^ k * (k.factorial : ℝ) / (j.factorial : ℝ) := by
    rw [eq_div_iff hjfac_ne]
    calc
      (2 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ)) *
          (j.factorial : ℝ)
          = ((2 : ℝ) ^ j * (2 : ℝ) ^ (k - j)) *
              ((Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) * (j.factorial : ℝ)) := by ring
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by rw [hpow2, hch_fac]
  calc
    (-1 : ℝ) ^ j *
        ((2 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) *
            Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (k - j))) * u ^ j
        = (-1 : ℝ) ^ j *
            ((2 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ))) *
            Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (k - j) * u ^ j := by ring
    _ = (-1 : ℝ) ^ j * ((2 : ℝ) ^ k * (k.factorial : ℝ) / (j.factorial : ℝ)) *
          Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (k - j) * u ^ j := by rw [hstep]
    _ = (2 : ℝ) ^ k * (k.factorial : ℝ) *
          ((-1 : ℝ) ^ j * u ^ j / (j.factorial : ℝ) *
            Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) (k - j)) := by ring

/-! ## Section 3: Exact Shift-and-Clear `u0Den^deg · P(u0Num/u0Den + y)` -/

def shiftClearLoop (u0Num u0Den deg : Int) : List Int → Nat → List Int → List Int
  | [], _, _ => []
  | c :: cs, j, powBase =>
      let rem : Nat := deg.toNat - j
      let term := polyScaleI (c * u0Den ^ rem) powBase
      polyAddI term (shiftClearLoop u0Num u0Den deg cs (j + 1) (polyMulI powBase [u0Num, u0Den]))

/-- Exact integer polynomial `u0Den^{deg(p)} · p(u0Num / u0Den + y)`. -/
def shiftClearI (p : List Int) (u0Num u0Den : Int) : List Int :=
  let pt := polyTrimI p
  match pt with
  | [] => []
  | _ => shiftClearLoop u0Num u0Den (pt.length - 1 : Nat) pt 0 [1]

private theorem polyEvalR_shiftClearLoop (u0Num u0Den : Int) (hu0Den : (u0Den : ℝ) ≠ 0) :
    ∀ (cs : List Int) (j deg : Nat) (powBase : List Int) (y : ℝ),
      j + cs.length - 1 ≤ deg →
      polyEvalR powBase y = ((u0Num : ℝ) + (u0Den : ℝ) * y) ^ j →
      polyEvalR (shiftClearLoop u0Num u0Den (deg : Int) cs j powBase) y =
        (u0Den : ℝ) ^ (deg - j) *
          ((u0Num : ℝ) + (u0Den : ℝ) * y) ^ j *
          polyEvalR cs ((u0Num : ℝ) / (u0Den : ℝ) + y)
  | [], j, deg, powBase, y, _, _ => by simp [shiftClearLoop, polyEvalR]
  | c :: cs, j, deg, powBase, y, hdeg, hpow => by
    have hj_le : j ≤ deg := by simp at hdeg; omega
    have hpow_next : polyEvalR (polyMulI powBase [u0Num, u0Den]) y =
        ((u0Num : ℝ) + (u0Den : ℝ) * y) ^ (j + 1) := by
      rw [polyEvalR_mul, hpow, polyEvalR, polyEvalR, polyEvalR, mul_zero, add_zero, pow_succ]
      ring
    have hdeg_next : j + 1 + cs.length - 1 ≤ deg := by simp at hdeg; omega
    have hrem : (deg : Int).toNat - j = deg - j := by omega
    simp only [shiftClearLoop, polyEvalR_add, polyEvalR_scale, hrem]
    rw [hpow, polyEvalR_shiftClearLoop u0Num u0Den hu0Den cs (j + 1) deg
      (polyMulI powBase [u0Num, u0Den]) y hdeg_next hpow_next]
    simp only [polyEvalR]
    have hlin : (u0Num : ℝ) + (u0Den : ℝ) * y = (u0Den : ℝ) * ((u0Num : ℝ) / (u0Den : ℝ) + y) := by
      field_simp [hu0Den]
    cases cs with
    | nil =>
      simp only [polyEvalR, mul_zero, add_zero, Int.cast_mul, Int.cast_pow]
      ring
    | cons c' cs' =>
      have hj1_le : j + 1 ≤ deg := by simp at hdeg; omega
      have hpow_split : (u0Den : ℝ) ^ (deg - j) = (u0Den : ℝ) ^ (deg - (j + 1)) * (u0Den : ℝ) := by
        rw [← pow_succ, show deg - (j + 1) + 1 = deg - j by omega]
      push_cast
      rw [pow_succ, hlin]
      rw [hpow_split]
      ring

theorem polyEvalR_shiftClearI (p : List Int) (u0Num u0Den : Int) (hu0Den : (u0Den : ℝ) ≠ 0) (y : ℝ) :
    polyEvalR (shiftClearI p u0Num u0Den) y =
      (u0Den : ℝ) ^ ((polyTrimI p).length - 1) * polyEvalR p ((u0Num : ℝ) / (u0Den : ℝ) + y) := by
  unfold shiftClearI
  rw [← polyEvalR_trim p]
  generalize hpt : polyTrimI p = pt
  cases pt with
  | nil => simp [polyEvalR]
  | cons a as =>
    have hlen : 0 + (a :: as).length - 1 ≤ (a :: as).length - 1 := by simp
    have hpow0 : polyEvalR [1] y = ((u0Num : ℝ) + (u0Den : ℝ) * y) ^ 0 := by
      simp [polyEvalR]
    have h := polyEvalR_shiftClearLoop u0Num u0Den hu0Den (a :: as) 0 ((a :: as).length - 1) [1] y hlen hpow0
    simpa using h

/-! ## Section 4: Pure-Integer `(-1)`-Eigenfunction Reverse Minkowski Certificate & Soundness -/

def buildOddLaguerrePolyI (d : Nat) (bOdd : List Int) : List Int :=
  (bOdd.zipIdx).foldl
    (fun acc ⟨coeff, j⟩ => polyAddI acc (polyScaleI coeff (scaledLaguerreI d (2 * j + 1))))
    []

private theorem polyEvalR_buildOdd_aux (d : Nat) (hd : 1 ≤ d) (u : ℝ) :
    ∀ (l : List (Int × Nat)) (acc : List Int),
      polyEvalR (l.foldl
        (fun a ⟨coeff, j⟩ => polyAddI a (polyScaleI coeff (scaledLaguerreI d (2 * j + 1)))) acc) u =
      polyEvalR acc u +
        (l.map fun ⟨coeff, j⟩ =>
          (coeff : ℝ) * (((2 ^ (2 * j + 1) * (2 * j + 1).factorial : Nat) : ℝ) *
            laguerrePoly ((d : ℝ) / 2 - 1) (2 * j + 1) u)).sum
  | [], acc => by simp
  | ⟨coeff, j⟩ :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [polyEvalR_buildOdd_aux d hd u rest, polyEvalR_add, polyEvalR_scale,
      polyEvalR_scaledLaguerreI hd]
    ring

theorem polyEvalR_buildOddLaguerrePolyI {d : Nat} (hd : 1 ≤ d) (bOdd : List Int) (u : ℝ) :
    polyEvalR (buildOddLaguerrePolyI d bOdd) u =
      ∑ j : Fin bOdd.length,
        ((bOdd[j.val] : ℝ) * ((2 ^ (2 * j.val + 1) * (2 * j.val + 1).factorial : Nat) : ℝ)) *
          laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) u := by
  unfold buildOddLaguerrePolyI
  rw [polyEvalR_buildOdd_aux d hd u bOdd.zipIdx [], polyEvalR, zero_add]
  have hfin_eq :
      (∑ j : Fin bOdd.length,
        ((bOdd[j.val] : ℝ) * ((2 ^ (2 * j.val + 1) * (2 * j.val + 1).factorial : Nat) : ℝ)) *
          laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) u) =
      ∑ j ∈ Finset.range bOdd.length,
        if hj : j < bOdd.length then
          ((bOdd[j] : ℝ) * ((2 ^ (2 * j + 1) * (2 * j + 1).factorial : Nat) : ℝ)) *
            laguerrePoly ((d : ℝ) / 2 - 1) (2 * j + 1) u
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [hfin_eq]
  -- Convert List.sum of map over zipIdx to Finset.sum over range
  have hzip : ∀ (l : List Int) (k : Nat),
      ((l.zipIdx k).map fun ⟨coeff, j⟩ =>
        (coeff : ℝ) * (((2 ^ (2 * j + 1) * (2 * j + 1).factorial : Nat) : ℝ) *
          laguerrePoly ((d : ℝ) / 2 - 1) (2 * j + 1) u)).sum =
      ∑ i ∈ Finset.range l.length,
        if hi : i < l.length then
          ((l[i] : ℝ) * ((2 ^ (2 * (k + i) + 1) * (2 * (k + i) + 1).factorial : Nat) : ℝ)) *
            laguerrePoly ((d : ℝ) / 2 - 1) (2 * (k + i) + 1) u
        else 0 := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons x xs ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', Nat.add_zero]
      rw [ih (k + 1), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < xs.length := Finset.mem_range.mp hi
        have hi1 : i + 1 < xs.length + 1 := Nat.succ_lt_succ hi'
        simp only [dite_eq_left hi', dite_eq_left hi1, List.getElem_cons_succ,
          show k + 1 + i = k + (i + 1) by omega]
      · simp only [dite_eq_left (Nat.zero_lt_succ xs.length), List.getElem_cons_zero]
        ring
  simpa using hzip bOdd 0

structure RMOddCertI where
  d : Nat
  u0Num : Int
  u0Den : Int
  D : Int
  bOdd : List Int
  M : Int
  A : List Int
  B : List Int
  N : List Nat
  R : List Nat
  boundNum : Int
  boundDen : Int

def checkRMOddCertI (c : RMOddCertI) : Bool :=
  let H := buildOddLaguerrePolyI c.d c.bOdd
  let target := polySubI (polyScaleI 2 H) [c.D]
  let F := shiftClearI target c.u0Num c.u0Den
  let lhs := polyScaleI c.M F
  let ab2 := polyAddI (polyMulI c.A c.A) (polyMulI c.B c.B)
  let rhs := polyAddI (polyMulI ab2 (polyOfNat c.N)) (polyOfNat c.R)
  decide (0 < c.d) &&
  decide (0 < c.u0Den) &&
  decide (0 < c.D) &&
  decide (0 < c.M) &&
  decide (0 < c.boundDen) &&
  polyEqI lhs rhs &&
  decide ((c.D - 2 * H.headD 0) * c.boundDen ≤ c.boundNum * c.D)

/-- **End-to-End Soundness Theorem for Pure-Integer Reverse Minkowski SOS Certificates**:
    If `checkRMOddCertI c = true` (verified inside Lean's kernel by `decide`) and
    `c.u0Num / c.u0Den ≤ 2π`, then for EVERY unit-covolume upper-triangular lattice `R` in
    dimension `c.d` with `λ₁(L) ≥ 1` and `λ₁(L^*) ≥ 1`:
      `ρ_1(L) ≤ c.boundNum / c.boundDen`. -/
theorem checkRMOddCertI_sound (c : RMOddCertI)
    (hok : checkRMOddCertI c = true)
    (hu0 : (c.u0Num : ℝ) / (c.u0Den : ℝ) ≤ 2 * Real.pi)
    (R : Fin c.d → Fin c.d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0)
    (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin c.d → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin c.d → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0) :
    rhoPrimal R 1 ≤ (c.boundNum : ℝ) / (c.boundDen : ℝ) := by
  unfold checkRMOddCertI at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hd_pos, hu0Den_pos⟩, hD_pos⟩, hM_pos⟩, hBden_pos⟩, hpoly_eq⟩, hbound_int⟩
  have hu0DenR : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0Den_pos
  have hDR : (0 : ℝ) < (c.D : ℝ) := by exact_mod_cast hD_pos
  have hMR : (0 : ℝ) < (c.M : ℝ) := by exact_mod_cast hM_pos
  have hBdenR : (0 : ℝ) < (c.boundDen : ℝ) := by exact_mod_cast hBden_pos
  let H := buildOddLaguerrePolyI c.d c.bOdd
  let coeffR : Fin c.bOdd.length → ℝ := fun j =>
    ((c.bOdd[j.val] : ℝ) * ((2 ^ (2 * j.val + 1) * (2 * j.val + 1).factorial : Nat) : ℝ)) / (c.D : ℝ)
  have hsum_eq : ∀ u : ℝ,
      (∑ j : Fin c.bOdd.length, coeffR j * laguerrePoly ((c.d : ℝ) / 2 - 1) (2 * j.val + 1) u) =
      polyEvalR H u / (c.D : ℝ) := by
    intro u
    rw [polyEvalR_buildOddLaguerrePolyI hd_pos c.bOdd u, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [coeffR]; ring
  have hH_ge : ∀ u : ℝ, 2 * Real.pi ≤ u →
      (1 : ℝ) / 2 ≤ ∑ j : Fin c.bOdd.length,
        coeffR j * laguerrePoly ((c.d : ℝ) / 2 - 1) (2 * j.val + 1) u := by
    intro u hu
    rw [hsum_eq u]
    let y : ℝ := u - (c.u0Num : ℝ) / (c.u0Den : ℝ)
    have hy : 0 ≤ y := by dsimp only [y]; linarith
    have hu_eq : (c.u0Num : ℝ) / (c.u0Den : ℝ) + y = u := by dsimp only [y]; ring
    have heval := polyEvalR_of_polyEqI hpoly_eq y
    rw [polyEvalR_scale, polyEvalR_shiftClearI _ _ _ hu0DenR.ne' y, hu_eq,
      polyEvalR_sub, polyEvalR_scale, polyEvalR, polyEvalR, mul_zero, add_zero] at heval
    have hrhs_nn : 0 ≤ polyEvalR (polyAddI
        (polyMulI (polyAddI (polyMulI c.A c.A) (polyMulI c.B c.B)) (polyOfNat c.N))
        (polyOfNat c.R)) y := by
      rw [polyEvalR_add, polyEvalR_mul, polyEvalR_add, polyEvalR_mul, polyEvalR_mul]
      have hsq : 0 ≤ polyEvalR c.A y * polyEvalR c.A y + polyEvalR c.B y * polyEvalR c.B y :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      exact add_nonneg (mul_nonneg hsq (polyEvalR_ofNat_nonneg c.N hy))
        (polyEvalR_ofNat_nonneg c.R hy)
    have hlhs_nn : 0 ≤ (c.M : ℝ) * ((c.u0Den : ℝ) ^
        ((polyTrimI (polySubI (polyScaleI 2 H) [c.D])).length - 1) *
        ((2 : ℝ) * polyEvalR H u - (c.D : ℝ))) := by
      simpa using heval.symm ▸ hrhs_nn
    have hfac_pos : 0 < (c.M : ℝ) * (c.u0Den : ℝ) ^
        ((polyTrimI (polySubI (polyScaleI 2 H) [c.D])).length - 1) :=
      mul_pos hMR (pow_pos hu0DenR _)
    have hsub_nn : 0 ≤ (2 : ℝ) * polyEvalR H u - (c.D : ℝ) := by
      by_contra hneg
      have hlt : (2 : ℝ) * polyEvalR H u - (c.D : ℝ) < 0 := not_le.mp hneg
      have hprod_lt : (c.M : ℝ) * ((c.u0Den : ℝ) ^
          ((polyTrimI (polySubI (polyScaleI 2 H) [c.D])).length - 1) *
          ((2 : ℝ) * polyEvalR H u - (c.D : ℝ))) < 0 := by
        rw [← mul_assoc]
        exact mul_neg_of_pos_of_neg hfac_pos hlt
      linarith
    rw [le_div_iff₀ hDR]
    linarith
  have hmain := odd_eigenfunction_rm_bound hd_pos R hR_upper hR_pos hdet hprimal1 hdual1 coeffR hH_ge
  rw [hsum_eq 0, polyEvalR_zero] at hmain
  have hboundR : ((c.D : ℝ) - 2 * (H.headD 0 : ℝ)) * (c.boundDen : ℝ) ≤
      (c.boundNum : ℝ) * (c.D : ℝ) := by
    exact_mod_cast hbound_int
  have hfinal : 1 - 2 * ((H.headD 0 : ℝ) / (c.D : ℝ)) ≤ (c.boundNum : ℝ) / (c.boundDen : ℝ) := by
    rw [show (1 : ℝ) - 2 * ((H.headD 0 : ℝ) / (c.D : ℝ)) =
      ((c.D : ℝ) - 2 * (H.headD 0 : ℝ)) / (c.D : ℝ) by field_simp [hDR.ne']]
    rw [div_le_div_iff₀ hDR hBdenR]
    exact hboundR
  linarith

end ReverseMinkowski.FourierCert
