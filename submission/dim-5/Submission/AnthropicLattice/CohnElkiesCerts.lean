/-
Copyright (c) 2026 Anthropic, PBC / Google DeepMind (adapted for `HermiteSVP`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Fast kernel-verified pure-integer (`List ℤ`) Cohn-Elkies radial Laguerre certificates
for dimensions:
  - 8  (deg-19, `≤ 1.414475`, near-E8)
  - 16 (deg-23, `≤ 1.740116`, above `Blichfeldt(15)`)
  - 23 (deg-15, `≤ 1.983406`, half-integer `α = 21/2`)
  - 24 (deg-27, `≤ 2.001801`, near-Leech)
  - 31 (deg-15, `≤ 2.225283`, half-integer `α = 29/2`)
  - 32 (deg-27, `≤ 2.229117`)
Uses pure integer polynomial arithmetic reduced in the kernel via `decide` (zero `native_decide`,
zero custom axioms, zero `ring` blowup).
-/
import Submission.AnthropicLattice.CohnElkies

namespace HermiteSVP.AnthropicLattice.CohnElkies

open scoped FourierTransform Polynomial
open MeasureTheory Real

/-! ## Pure-Integer (`List ℤ`) Polynomial Evaluator and Laguerre Engine -/

/-- Evaluate an integer polynomial `a_0 + a_1 t + ... + a_k t^k` at `t : ℝ`. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, t => (a : ℝ) + t * evalZ as t

private theorem evalZ_nil (t : ℝ) : evalZ [] t = 0 := rfl

private theorem evalZ_cons (a : ℤ) (as : List ℤ) (t : ℝ) :
    evalZ (a :: as) t = (a : ℝ) + t * evalZ as t := rfl

private theorem evalZ_zero (p : List ℤ) : evalZ p 0 = (p.headD 0 : ℝ) := by
  cases p with
  | nil => simp [evalZ]
  | cons a as => simp [evalZ]

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : ℤ) : List ℤ → List ℤ :=
  List.map (fun a => c * a)

def polyNeg : List ℤ → List ℤ :=
  List.map (fun a => -a)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyMulXPow : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => 0 :: polyMulXPow k p

def polyTrimRev : List ℤ → List ℤ
  | [] => []
  | 0 :: xs => polyTrimRev xs
  | xs => xs

def polyTrim (p : List ℤ) : List ℤ :=
  (polyTrimRev p.reverse).reverse

private theorem evalZ_polyAdd (p q : List ℤ) (t : ℝ) :
    evalZ (polyAdd p q) t = evalZ p t + evalZ q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalZ]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalZ]
    | cons b qs =>
      simp only [polyAdd, evalZ, ih, Int.cast_add]
      ring

private theorem evalZ_polyScale (c : ℤ) (p : List ℤ) (t : ℝ) :
    evalZ (polyScale c p) t = (c : ℝ) * evalZ p t := by
  induction p with
  | nil => simp [polyScale, evalZ]
  | cons a ps ih =>
    simp only [polyScale, List.map_cons, evalZ, Int.cast_mul]
    rw [show evalZ (List.map (fun a => c * a) ps) t = evalZ (polyScale c ps) t from rfl, ih]
    ring

private theorem evalZ_polyNeg (p : List ℤ) (t : ℝ) :
    evalZ (polyNeg p) t = -evalZ p t := by
  induction p with
  | nil => simp [polyNeg, evalZ]
  | cons a ps ih =>
    simp only [polyNeg, List.map_cons, evalZ, Int.cast_neg]
    rw [show evalZ (List.map (fun a => -a) ps) t = evalZ (polyNeg ps) t from rfl, ih]
    ring

private theorem evalZ_polyMul (p q : List ℤ) (t : ℝ) :
    evalZ (polyMul p q) t = evalZ p t * evalZ q t := by
  induction p with
  | nil => simp [polyMul, evalZ]
  | cons a ps ih =>
    simp only [polyMul, evalZ_polyAdd, evalZ_polyScale, evalZ_cons, Int.cast_zero, zero_add, ih]
    ring

private theorem evalZ_polyMulXPow (k : ℕ) (p : List ℤ) (t : ℝ) :
    evalZ (polyMulXPow k p) t = t ^ k * evalZ p t := by
  induction k with
  | zero => simp [polyMulXPow]
  | succ m ih =>
    simp only [polyMulXPow, evalZ_cons, Int.cast_zero, zero_add, ih, pow_succ']
    ring

private theorem evalZ_append_zero (p : List ℤ) (t : ℝ) :
    evalZ (p ++ [0]) t = evalZ p t := by
  induction p with
  | nil => simp [evalZ]
  | cons a ps ih => simp [evalZ, ih]

private theorem evalZ_polyTrim (p : List ℤ) (t : ℝ) :
    evalZ (polyTrim p) t = evalZ p t := by
  unfold polyTrim
  suffices ∀ r : List ℤ, evalZ (polyTrimRev r).reverse t = evalZ r.reverse t by
    simpa [List.reverse_reverse] using this p.reverse
  intro r
  induction r with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | ofNat n =>
      cases n with
      | zero =>
        have hzero : Int.ofNat 0 = 0 := rfl
        rw [hzero, polyTrimRev, List.reverse_cons, evalZ_append_zero, ih]
      | succ m => rfl
    | negSucc m => rfl

/-- Exact integer polynomial `lagZ α k` representing `k! * L_k^(α)(t)` for integer `α`. -/
def lagZAux (α : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1 + α, -1])
  | k + 1 =>
    let (p0, p1) := lagZAux α k
    let c1 : ℤ := 2 * (k : ℤ) + 3 + α
    let c0 : ℤ := ((k : ℤ) + 1) * ((k : ℤ) + 1 + α)
    let p2 := polyAdd (polyMul [c1, -1] p1) (polyScale (-c0) p0)
    (p1, p2)

def lagZ (α : ℤ) (k : ℕ) : List ℤ :=
  (lagZAux α k).1

private theorem evalZ_lagZAux (α : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagZAux α k).1 t = (k.factorial : ℝ) * (genLaguerre (α : ℝ) k).eval t ∧
    evalZ (lagZAux α k).2 t = ((k + 1).factorial : ℝ) * (genLaguerre (α : ℝ) (k + 1)).eval t := by
  induction k with
  | zero =>
    constructor
    · simp [lagZAux, evalZ, genLaguerre_zero]
    · simp [lagZAux, evalZ, genLaguerre_one]; ring
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    simp only [lagZAux, evalZ_polyAdd, evalZ_polyMul, evalZ_polyScale, evalZ_cons, evalZ_nil,
      mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    rw [ih0, ih1]
    have hrec := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ (α : ℝ) m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at hrec
    have hrec' : ((m : ℝ) + 2) * (genLaguerre (α : ℝ) (m + 2)).eval t =
        (2 * (m : ℝ) + 3 + (α : ℝ) - t) * (genLaguerre (α : ℝ) (m + 1)).eval t -
          ((m : ℝ) + 1 + (α : ℝ)) * (genLaguerre (α : ℝ) m).eval t := by
      push_cast at hrec
      linarith
    have hfac1 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + 2).factorial : ℕ) : ℝ) = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac2]
    calc ((2 * (m : ℝ) + 3 + (α : ℝ)) + t * -1) *
            ((((m + 1).factorial : ℕ) : ℝ) * (genLaguerre (α : ℝ) (m + 1)).eval t) +
          -(((m : ℝ) + 1) * ((m : ℝ) + 1 + (α : ℝ))) *
            ((m.factorial : ℝ) * (genLaguerre (α : ℝ) m).eval t)
        = (((m + 1).factorial : ℕ) : ℝ) *
            ((2 * (m : ℝ) + 3 + (α : ℝ) - t) * (genLaguerre (α : ℝ) (m + 1)).eval t -
              ((m : ℝ) + 1 + (α : ℝ)) * (genLaguerre (α : ℝ) m).eval t) := by
            rw [hfac1]; ring
      _ = (((m + 1).factorial : ℕ) : ℝ) *
            (((m : ℝ) + 2) * (genLaguerre (α : ℝ) (m + 2)).eval t) := by
            rw [← hrec']
      _ = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) *
            (genLaguerre (α : ℝ) (m + 2)).eval t := by ring

private theorem evalZ_lagZ (α : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagZ α k) t = (k.factorial : ℝ) * (genLaguerre (α : ℝ) k).eval t :=
  (evalZ_lagZAux α k t).1

/-- Exact integer polynomial `lagHalfZ a k` representing `2^k * k! * L_k^(a/2)(t)`
for odd-dimension half-integer Laguerre parameter `α = a / 2`. -/
def lagHalfZAux (a : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [2 + a, -2])
  | k + 1 =>
    let (p0, p1) := lagHalfZAux a k
    let c1 : ℤ := 4 * (k : ℤ) + 6 + a
    let c0 : ℤ := 2 * ((k : ℤ) + 1) * (2 * (k : ℤ) + 2 + a)
    let p2 := polyAdd (polyMul [c1, -2] p1) (polyScale (-c0) p0)
    (p1, p2)

def lagHalfZ (a : ℤ) (k : ℕ) : List ℤ :=
  (lagHalfZAux a k).1

private theorem evalZ_lagHalfZAux (a : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagHalfZAux a k).1 t =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) k).eval t ∧
    evalZ (lagHalfZAux a k).2 t =
      (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) (k + 1)).eval t := by
  induction k with
  | zero =>
    constructor
    · simp [lagHalfZAux, evalZ, genLaguerre_zero]
    · simp [lagHalfZAux, evalZ, genLaguerre_one]; ring
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    simp only [lagHalfZAux, evalZ_polyAdd, evalZ_polyMul, evalZ_polyScale, evalZ_cons, evalZ_nil,
      mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    rw [ih0, ih1]
    have hrec := congrArg (fun q : ℝ[X] => q.eval t) (genLaguerre_succ_succ ((a : ℝ) / 2) m)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at hrec
    have hrec' : ((m : ℝ) + 2) * (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t =
        (2 * (m : ℝ) + 3 + (a : ℝ) / 2 - t) * (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t -
          ((m : ℝ) + 1 + (a : ℝ) / 2) * (genLaguerre ((a : ℝ) / 2) m).eval t := by
      push_cast at hrec
      linarith
    have hfac1 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + 2).factorial : ℕ) : ℝ) = ((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
    have hpow2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
    rw [hfac2, hpow2]
    calc ((4 * (m : ℝ) + 6 + (a : ℝ)) + t * -2) *
            ((2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
              (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t) +
          -(2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 2 + (a : ℝ))) *
            ((2 : ℝ) ^ m * (m.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) m).eval t)
        = 2 * (2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
            ((2 * (m : ℝ) + 3 + (a : ℝ) / 2 - t) * (genLaguerre ((a : ℝ) / 2) (m + 1)).eval t -
              ((m : ℝ) + 1 + (a : ℝ) / 2) * (genLaguerre ((a : ℝ) / 2) m).eval t) := by
            rw [hfac1, hpow1]; ring
      _ = 2 * (2 : ℝ) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) *
            (((m : ℝ) + 2) * (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t) := by
            rw [← hrec']
      _ = 2 * (2 : ℝ) ^ (m + 1) * (((m : ℝ) + 2) * (((m + 1).factorial : ℕ) : ℝ)) *
            (genLaguerre ((a : ℝ) / 2) (m + 2)).eval t := by ring

private theorem evalZ_lagHalfZ (a : ℤ) (k : ℕ) (t : ℝ) :
    evalZ (lagHalfZ a k) t =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (genLaguerre ((a : ℝ) / 2) k).eval t :=
  (evalZ_lagHalfZAux a k t).1

def primalComboAux (α : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    polyAdd (primalComboAux α cs k) (polyScale (cs.getD k 0) (lagZ α k))

def dualComboAux (α : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    polyAdd (dualComboAux α cs k) (polyScale (sgn * cs.getD k 0) (lagZ α k))

def primalComboZ (α : ℤ) (cs : List ℤ) : List ℤ :=
  primalComboAux α cs cs.length

def dualComboZ (α : ℤ) (cs : List ℤ) : List ℤ :=
  dualComboAux α cs cs.length

def primalHalfComboAux (a : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    polyAdd (primalHalfComboAux a cs k) (polyScale (cs.getD k 0) (lagHalfZ a k))

def dualHalfComboAux (a : ℤ) (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    polyAdd (dualHalfComboAux a cs k) (polyScale (sgn * cs.getD k 0) (lagHalfZ a k))

def primalHalfComboZ (a : ℤ) (cs : List ℤ) : List ℤ :=
  primalHalfComboAux a cs cs.length

def dualHalfComboZ (a : ℤ) (cs : List ℤ) : List ℤ :=
  dualHalfComboAux a cs cs.length

private theorem evalZ_primalComboAux (α : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (primalComboAux α cs m) t =
      ∑ k ∈ Finset.range m, ((cs.getD k 0 : ℝ) * (k.factorial : ℝ)) * (genLaguerre (α : ℝ) k).eval t := by
  induction m with
  | zero => simp [primalComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, primalComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagZ]
    ring

private theorem evalZ_dualComboAux (α : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (dualComboAux α cs m) t =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * ((cs.getD k 0 : ℝ) * (k.factorial : ℝ)) * (genLaguerre (α : ℝ) k).eval t := by
  induction m with
  | zero => simp [dualComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, dualComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagZ]
    have hsgn : (if k % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · simp [pow_add, pow_mul]
    push_cast
    rw [hsgn]
    ring

private theorem evalZ_primalHalfComboAux (a : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (primalHalfComboAux a cs m) t =
      ∑ k ∈ Finset.range m,
        ((cs.getD k 0 : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          (genLaguerre ((a : ℝ) / 2) k).eval t := by
  induction m with
  | zero => simp [primalHalfComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, primalHalfComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagHalfZ]
    ring

private theorem evalZ_dualHalfComboAux (a : ℤ) (cs : List ℤ) (m : ℕ) (t : ℝ) :
    evalZ (dualHalfComboAux a cs m) t =
      ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * ((cs.getD k 0 : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          (genLaguerre ((a : ℝ) / 2) k).eval t := by
  induction m with
  | zero => simp [dualHalfComboAux, evalZ]
  | succ k ih =>
    rw [Finset.sum_range_succ, dualHalfComboAux, evalZ_polyAdd, ih, evalZ_polyScale, evalZ_lagHalfZ]
    have hsgn : (if k % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul, pow_mul]
      · simp [pow_add, pow_mul]
    push_cast
    rw [hsgn]
    ring

/-- Shift `P(u_num / u_den + s)` scaled by `u_den ^ (P.length - 1)` into pure `List ℤ` in `s`. -/
def polyShiftRatAux (u_num u_den : ℤ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: as =>
    let recPoly := polyShiftRatAux u_num u_den as
    let degRest := as.length - 1
    let powDen : ℤ := u_den ^ (degRest + 1)
    polyAdd [a * powDen] (polyMul [u_num, u_den] recPoly)

def polyShiftRat (u_num u_den : ℤ) (p : List ℤ) : List ℤ :=
  polyShiftRatAux u_num u_den p

private theorem evalZ_polyShiftRatAux (u_num u_den : ℤ) (hden : (u_den : ℝ) ≠ 0)
    (p : List ℤ) (hp : p ≠ []) (s : ℝ) :
    evalZ (polyShiftRatAux u_num u_den p) s =
      (u_den : ℝ) ^ (p.length - 1) * evalZ p ((u_num : ℝ) / (u_den : ℝ) + s) := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a as ih =>
    cases as with
    | nil => simp [polyShiftRatAux, evalZ]
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hrec := ih hne
      simp only [polyShiftRatAux, evalZ_polyAdd, evalZ_polyMul, evalZ_cons, evalZ_nil,
        mul_zero, add_zero, hrec, List.length_cons, Nat.add_sub_cancel]
      push_cast
      have hlin : (u_num : ℝ) + s * (u_den : ℝ) = (u_den : ℝ) * ((u_num : ℝ) / (u_den : ℝ) + s) := by
        field_simp
      rw [hlin, pow_succ']
      ring

/-- Build `∏ (d_i * t - n_i)^2` in `List ℤ`. -/
def sqRootsPoly : List (ℤ × ℤ) → List ℤ
  | [] => [1]
  | (d, n) :: rs => polyMul [n * n, -2 * d * n, d * d] (sqRootsPoly rs)

private theorem evalZ_sqRootsPoly_nonneg (rs : List (ℤ × ℤ)) (t : ℝ) :
    0 ≤ evalZ (sqRootsPoly rs) t := by
  induction rs with
  | nil => simp [sqRootsPoly, evalZ]
  | cons r rs ih =>
    rcases r with ⟨d, n⟩
    simp only [sqRootsPoly, evalZ_polyMul, evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hsq : (n * n : ℤ) + t * ((-2 * d * n : ℤ) + t * (d * d : ℤ)) =
        ((d : ℝ) * t - (n : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) ih

/-- Build `∏ (a_i * s + b_i)^2` in `List ℤ`. -/
def sqShiftPoly : List (ℤ × ℤ) → List ℤ
  | [] => [1]
  | (a, b) :: rs => polyMul [b * b, 2 * a * b, a * a] (sqShiftPoly rs)

private theorem evalZ_sqShiftPoly_nonneg (rs : List (ℤ × ℤ)) (s : ℝ) :
    0 ≤ evalZ (sqShiftPoly rs) s := by
  induction rs with
  | nil => simp [sqShiftPoly, evalZ]
  | cons r rs ih =>
    rcases r with ⟨a, b⟩
    simp only [sqShiftPoly, evalZ_polyMul, evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hsq : (b * b : ℤ) + s * ((2 * a * b : ℤ) + s * (a * a : ℤ)) =
        ((a : ℝ) * s + (b : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) ih

/-- Build `∑ w_i * t^{e_i} * (d_i * t - n_i)^2 + rem(t)` in `List ℤ`. -/
def sosPolyZ (sqs : List (ℕ × ℤ × ℤ × ℤ)) (rem : List ℤ) : List ℤ :=
  sqs.foldr (fun ⟨e, w, d, n⟩ acc =>
    polyAdd (polyScale w (polyMulXPow e [n * n, -2 * d * n, d * d])) acc) rem

private theorem evalZ_nonneg_of_all (p : List ℤ) (hall : p.all (fun x => decide (0 ≤ x)) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ evalZ p t := by
  induction p with
  | nil => simp [evalZ]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    rw [evalZ_cons]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hall.1
    exact add_nonneg ha (mul_nonneg ht (ih hall.2))

private theorem evalZ_sosPolyZ_nonneg (sqs : List (ℕ × ℤ × ℤ × ℤ)) (rem : List ℤ)
    (hsq : sqs.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem : rem.all (fun x => decide (0 ≤ x)) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ evalZ (sosPolyZ sqs rem) t := by
  induction sqs with
  | nil => exact evalZ_nonneg_of_all rem hrem ht
  | cons item rest ih =>
    rcases item with ⟨e, w, d, n⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsq
    simp only [sosPolyZ, List.foldr_cons, evalZ_polyAdd, evalZ_polyScale, evalZ_polyMulXPow,
      evalZ_cons, evalZ_nil, mul_zero, add_zero]
    have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hsq.1
    have hq : (n * n : ℤ) + t * ((-2 * d * n : ℤ) + t * (d * d : ℤ)) =
        ((d : ℝ) * t - (n : ℝ)) ^ 2 := by
      push_cast; ring
    rw [hq]
    exact add_nonneg (mul_nonneg hw (mul_nonneg (pow_nonneg ht e) (sq_nonneg _))) (ih hsq.2)

/-- Generic builder converting a verified pure-`List ℤ` certificate (even `n`, integer `α`)
into a `CohnElkiesWitness n`. -/
noncomputable def mkIntLaguerreWitness {n M : ℕ} {α : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (α : ℝ))
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualComboZ α cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0) (hP0 : (primalComboZ α cs).headD 0 = D0)
    (hQ0 : (dualComboZ α cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalComboZ α cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true) :
    CohnElkiesWitness n := by
  let cR : Fin (M + 1) → ℝ := fun k => (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ)
  have hprimal_eval : ∀ t : ℝ, (laguerreCombo (α : ℝ) M cR).eval t = evalZ (primalComboZ α cs) t := by
    intro t
    rw [laguerreCombo, Polynomial.eval_finsetSum, primalComboZ, hlen, evalZ_primalComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hdual_eval : ∀ t : ℝ, (laguerreDualCombo (α : ℝ) M cR).eval t = evalZ (dualComboZ α cs) t := by
    intro t
    rw [laguerreDualCombo, Polynomial.eval_finsetSum, dualComboZ, hlen, evalZ_dualComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hu0_pos : (0 : ℝ) < (u_num : ℝ) / (u_den : ℝ) := by
    exact div_pos (by exact_mod_cast hu_num) (by exact_mod_cast hu_den)
  have hSQ_pos : (0 : ℝ) < (S_Q : ℝ) := by exact_mod_cast hSQ
  have hLP_pos : (0 : ℝ) < (L_P : ℝ) := by exact_mod_cast hLP
  have huden_pos : (0 : ℝ) < (u_den : ℝ) := by exact_mod_cast hu_den
  refine mkLaguerreWitness cR ((u_num : ℝ) / (u_den : ℝ)) hu0_pos ?_ ?_ ?_
  · intro t ht
    rw [hα, hdual_eval]
    have hEq := congrArg (fun p => evalZ p t) hdual_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, evalZ_polyMul] at hEq
    have hrhs : 0 ≤ evalZ (sqRootsPoly qRoots) t * evalZ (sosPolyZ qSq qRem) t :=
      mul_nonneg (evalZ_sqRootsPoly_nonneg qRoots t) (evalZ_sosPolyZ_nonneg qSq qRem hsq_nn hrem_nn ht)
    rw [← hEq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hSQ_pos
  · rw [hα, hdual_eval, evalZ_zero, hQ0]
    exact_mod_cast hD0
  · intro t ht
    rw [hα, hprimal_eval]
    set s : ℝ := t - (u_num : ℝ) / (u_den : ℝ)
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    have ht_eq : t = (u_num : ℝ) / (u_den : ℝ) + s := by ring
    rw [ht_eq]
    have hPne : primalComboZ α cs ≠ [] := by
      intro hnil
      rw [hnil] at hP0
      simp only [List.headD_nil] at hP0
      omega
    have hEq := congrArg (fun p => evalZ p s) hprimal_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, polyShiftRat,
      evalZ_polyShiftRatAux u_num u_den huden_pos.ne' _ hPne s,
      evalZ_polyNeg, evalZ_polyMul] at hEq
    have hpos : 0 ≤ evalZ (sqShiftPoly pRoots) s * evalZ pRem s :=
      mul_nonneg (evalZ_sqShiftPoly_nonneg pRoots s) (evalZ_nonneg_of_all pRem hp_nn hs)
    have hprod_le : (L_P : ℝ) * ((u_den : ℝ) ^ ((primalComboZ α cs).length - 1) *
        evalZ (primalComboZ α cs) ((u_num : ℝ) / (u_den : ℝ) + s)) ≤ 0 := by
      linarith
    have hfac_pos : 0 < (L_P : ℝ) * (u_den : ℝ) ^ ((primalComboZ α cs).length - 1) :=
      mul_pos hLP_pos (pow_pos huden_pos _)
    have hprod_le' : ((L_P : ℝ) * (u_den : ℝ) ^ ((primalComboZ α cs).length - 1)) *
        evalZ (primalComboZ α cs) ((u_num : ℝ) / (u_den : ℝ) + s) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_le' hfac_pos

private theorem hermiteFactor_mkIntLaguerreWitness_le {n M a b : ℕ} {α : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (α : ℝ))
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualComboZ α cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0)
    (hP0 : (primalComboZ α cs).headD 0 = D0)
    (hQ0 : (dualComboZ α cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalComboZ α cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true)
    (ha : 0 ≤ (a : ℝ)) (hb : 0 < (b : ℝ))
    (hbound : ((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi) ≤ ((a : ℝ) / (b : ℝ)) ^ 2) :
    (mkIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
      hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn).hermiteFactor ≤
      (a : ℝ) / (b : ℝ) := by
  let w := mkIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
    hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn
  have hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
    unfold w mkIntLaguerreWitness mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα]
    have hpe : (laguerreCombo (α : ℝ) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ))).eval 0 = (D0 : ℝ) := by
      rw [laguerreCombo, Polynomial.eval_finsetSum, ← hP0, ← evalZ_zero]
      rw [primalComboZ, hlen, evalZ_primalComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hqe : (laguerreDualCombo (α : ℝ) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * (k.val.factorial : ℝ))).eval 0 = (D0 : ℝ) := by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, ← hQ0, ← evalZ_zero]
      rw [dualComboZ, hlen, evalZ_dualComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hpe, hqe]
  refine (w.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt (((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi)) ≤ (a : ℝ) / (b : ℝ)
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg ha hb.le, hbound⟩

/-- Generic builder converting a verified pure-`List ℤ` half-integer certificate (odd `n`,
`α = twoAlpha / 2`) into a `CohnElkiesWitness n`. -/
noncomputable def mkHalfIntLaguerreWitness {n M : ℕ} {twoAlpha : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (twoAlpha : ℝ) / 2)
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualHalfComboZ twoAlpha cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0) (hP0 : (primalHalfComboZ twoAlpha cs).headD 0 = D0)
    (hQ0 : (dualHalfComboZ twoAlpha cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalHalfComboZ twoAlpha cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true) :
    CohnElkiesWitness n := by
  let cR : Fin (M + 1) → ℝ :=
    fun k => (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ))
  have hprimal_eval : ∀ t : ℝ,
      (laguerreCombo ((twoAlpha : ℝ) / 2) M cR).eval t = evalZ (primalHalfComboZ twoAlpha cs) t := by
    intro t
    rw [laguerreCombo, Polynomial.eval_finsetSum, primalHalfComboZ, hlen, evalZ_primalHalfComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hdual_eval : ∀ t : ℝ,
      (laguerreDualCombo ((twoAlpha : ℝ) / 2) M cR).eval t = evalZ (dualHalfComboZ twoAlpha cs) t := by
    intro t
    rw [laguerreDualCombo, Polynomial.eval_finsetSum, dualHalfComboZ, hlen, evalZ_dualHalfComboAux,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cR]
  have hu0_pos : (0 : ℝ) < (u_num : ℝ) / (u_den : ℝ) := by
    exact div_pos (by exact_mod_cast hu_num) (by exact_mod_cast hu_den)
  have hSQ_pos : (0 : ℝ) < (S_Q : ℝ) := by exact_mod_cast hSQ
  have hLP_pos : (0 : ℝ) < (L_P : ℝ) := by exact_mod_cast hLP
  have huden_pos : (0 : ℝ) < (u_den : ℝ) := by exact_mod_cast hu_den
  refine mkLaguerreWitness cR ((u_num : ℝ) / (u_den : ℝ)) hu0_pos ?_ ?_ ?_
  · intro t ht
    rw [hα, hdual_eval]
    have hEq := congrArg (fun p => evalZ p t) hdual_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, evalZ_polyMul] at hEq
    have hrhs : 0 ≤ evalZ (sqRootsPoly qRoots) t * evalZ (sosPolyZ qSq qRem) t :=
      mul_nonneg (evalZ_sqRootsPoly_nonneg qRoots t) (evalZ_sosPolyZ_nonneg qSq qRem hsq_nn hrem_nn ht)
    rw [← hEq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hSQ_pos
  · rw [hα, hdual_eval, evalZ_zero, hQ0]
    exact_mod_cast hD0
  · intro t ht
    rw [hα, hprimal_eval]
    set s : ℝ := t - (u_num : ℝ) / (u_den : ℝ)
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    have ht_eq : t = (u_num : ℝ) / (u_den : ℝ) + s := by ring
    rw [ht_eq]
    have hPne : primalHalfComboZ twoAlpha cs ≠ [] := by
      intro hnil
      rw [hnil] at hP0
      simp only [List.headD_nil] at hP0
      omega
    have hEq := congrArg (fun p => evalZ p s) hprimal_eq
    rw [evalZ_polyTrim, evalZ_polyTrim, evalZ_polyScale, polyShiftRat,
      evalZ_polyShiftRatAux u_num u_den huden_pos.ne' _ hPne s,
      evalZ_polyNeg, evalZ_polyMul] at hEq
    have hpos : 0 ≤ evalZ (sqShiftPoly pRoots) s * evalZ pRem s :=
      mul_nonneg (evalZ_sqShiftPoly_nonneg pRoots s) (evalZ_nonneg_of_all pRem hp_nn hs)
    have hprod_le : (L_P : ℝ) * ((u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1) *
        evalZ (primalHalfComboZ twoAlpha cs) ((u_num : ℝ) / (u_den : ℝ) + s)) ≤ 0 := by
      linarith
    have hfac_pos : 0 < (L_P : ℝ) * (u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1) :=
      mul_pos hLP_pos (pow_pos huden_pos _)
    have hprod_le' : ((L_P : ℝ) * (u_den : ℝ) ^ ((primalHalfComboZ twoAlpha cs).length - 1)) *
        evalZ (primalHalfComboZ twoAlpha cs) ((u_num : ℝ) / (u_den : ℝ) + s) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_le' hfac_pos

private theorem hermiteFactor_mkHalfIntLaguerreWitness_le {n M a b : ℕ} {twoAlpha : ℤ}
    (hα : (n : ℝ) / 2 - 1 = (twoAlpha : ℝ) / 2)
    (cs : List ℤ) (hlen : cs.length = M + 1)
    (u_num u_den : ℤ) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (S_Q : ℤ) (hSQ : 0 < S_Q)
    (qRoots : List (ℤ × ℤ)) (qSq : List (ℕ × ℤ × ℤ × ℤ)) (qRem : List ℤ)
    (hdual_eq : polyTrim (polyScale S_Q (dualHalfComboZ twoAlpha cs)) =
      polyTrim (polyMul (sqRootsPoly qRoots) (sosPolyZ qSq qRem)))
    (hsq_nn : qSq.all (fun x => decide (0 ≤ x.2.1)) = true)
    (hrem_nn : qRem.all (fun x => decide (0 ≤ x)) = true)
    (D0 : ℤ) (hD0 : 0 < D0)
    (hP0 : (primalHalfComboZ twoAlpha cs).headD 0 = D0)
    (hQ0 : (dualHalfComboZ twoAlpha cs).headD 0 = D0)
    (L_P : ℤ) (hLP : 0 < L_P)
    (pRoots : List (ℤ × ℤ)) (pRem : List ℤ)
    (hprimal_eq : polyTrim (polyScale L_P (polyShiftRat u_num u_den (primalHalfComboZ twoAlpha cs))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pRoots) pRem)))
    (hp_nn : pRem.all (fun x => decide (0 ≤ x)) = true)
    (ha : 0 ≤ (a : ℝ)) (hb : 0 < (b : ℝ))
    (hbound : ((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi) ≤ ((a : ℝ) / (b : ℝ)) ^ 2) :
    (mkHalfIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
      hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn).hermiteFactor ≤
      (a : ℝ) / (b : ℝ) := by
  let w := mkHalfIntLaguerreWitness hα cs hlen u_num u_den hu_num hu_den S_Q hSQ qRoots qSq qRem
    hdual_eq hsq_nn hrem_nn D0 hD0 hP0 hQ0 L_P hLP pRoots pRem hprimal_eq hp_nn
  have hnorm : w.fn 0 ≤ (𝓕 (ofRealSchwartz w.fn : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
    unfold w mkHalfIntLaguerreWitness mkLaguerreWitness
    dsimp only
    rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply, radialPolyGaussian_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, hα]
    have hpe : (laguerreCombo ((twoAlpha : ℝ) / 2) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ)))).eval 0 = (D0 : ℝ) := by
      rw [laguerreCombo, Polynomial.eval_finsetSum, ← hP0, ← evalZ_zero]
      rw [primalHalfComboZ, hlen, evalZ_primalHalfComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hqe : (laguerreDualCombo ((twoAlpha : ℝ) / 2) M (fun k : Fin (M + 1) =>
        (cs.getD k.val 0 : ℝ) * ((2 : ℝ) ^ k.val * (k.val.factorial : ℝ)))).eval 0 = (D0 : ℝ) := by
      rw [laguerreDualCombo, Polynomial.eval_finsetSum, ← hQ0, ← evalZ_zero]
      rw [dualHalfComboZ, hlen, evalZ_dualHalfComboAux, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hpe, hqe]
  refine (w.hermiteFactor_le_radius hnorm).trans ?_
  change Real.sqrt (((u_num : ℝ) / (u_den : ℝ)) / (2 * Real.pi)) ≤ (a : ℝ) / (b : ℝ)
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg ha hb.le, hbound⟩


/-! ### Dimension 6 Certified Degree-19 Cohn-Elkies Witness (`1315422/1000000`) -/

private def coeffsZ_dim6_tight : List ℤ :=
  [603744774030107386956324323638005516803492106023946447095877781918611719888825500793788775566950489914636989715786946500912209394688, -26253333340855659875829906279486083412587912770895225911577006244885631307200461638230241811021088719448023684594453360016904847360, -12991737569475621368193193035084329459833350522348410196127880598223912917784798395282913008923155103768935524701958253896492197376, 1697804556465394580318516604010750657283135898084865184270823450918742123840319689481214465719169813890573541334847154755377508352, 77373521500532575267332184112043477716835249134081433003559955459516487211933574170514146531607532619196736750616368414072663936, -12584236181811136588474249738269452702566960793364961574215221579753863741712762345179453399733409231356427319877638220099446784, -281451350346521722443085516984207416446546068797872868932963947793729081939083596043435180707177607672816401319754260708873152, 62399865774801569494325072272640785161506185012142440357877502065292965564780218743587117632410782309319481921043976183238656, 707810171199666768295847586152988293589918872905070882253147995010162458125876279702902251308917283162678597863285678445848, -199096254307201207556844690179755798618974351426246016844766314967751397610234389378104571316063942524737211458626605790720, -1375809269077325394421292981015629578230352315565463143320655273719937127992322182268325944494667453215317525424489094988, 527829825906278233529162735575545774127468766190451541694706721619736482750151240469291578832310635810283268382473824480, 2081612959053097673793890294573851742108956971776103432257141265742829276551246708797083036519994025446739171974450701, -1020642291280804245513914894019640044494622165166517639263658719536837873769439461986272262649688871667438016725808592, -2610344580585302339761288950949284950720212811899249754562376523375264888693831794772972899721331823170615131929731, 1896542663565993153020907312380287866593037958429278522958642429545791538555723044794031966441379644439934514879034, 2415357718298864052526397406002617031254700387901121874111100847184513660350107656747048787873234793038229449027, -2328170086508294462138960237406298531026550588237819801869367229991478715134029458768541105584429952127508170116, -1754924406875980213653655608479715854947778959616100111044311039252819562672659310758392911292327614730150353, 3290607887193476589861726451828681743740341113215568040731443469132074014408018586890998398446008017483615010]

private def qRoots_dim6_tight : List (ℤ × ℤ) :=
  [(1, 11), (1, 24), (1, 36), (1, 49), (1, 66)]

private def qSosSq_dim6_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 55809608402401256555557626919209869041430761801223697393913766239222039488878958070147844058163055146564476373967393, 858, 25229), (5, 7367943527457572003550407924729882167643603011594796707329467316011830106402170834671718758595906061910983493985905262, 993, 20471)]

private def qSosRem_dim6_tight : List ℤ :=
  [13297318075278963809801900961564540227018350685193141377227335942003453869759593586065109633660146410580664802487787566926148399104, 8523242067524856471560048309416039170391113749862736291428377836801784661112494605669267981476329724005382979044913725996129536000, 1998563649177853106532888442390472116834762041627463078429261989844854314603919106801077144135904409927017101784876578775562592768, 318488948173599354491677098467236124265678587197493477369343172533906626132523769505880984289193829088484117873965201188037731456, 21007921059486547069718778480450260545586137552469120683538267256655608559522166039613705633041865013961491586854288922073411792, 1900231804610189942390718871837279101678350952327959859828282208380017813847282158883534058697053030730258160378690394294160930, 0, 11626550508104863901761668062221968310712945416523729303562334954465636618348412756150001382118162935386387101898187325631961, 0, 46669157278339573632318634364482455551220084706936989617097163876764066787263678070837105303172260368446888523156126232788]

private def pShiftRoots_dim6_tight : List (ℤ × ℤ) :=
  [(125, -1641), (125, -3141), (125, -4766), (125, -6891)]

private def pShiftRem_dim6_tight : List ℤ :=
  [12535488104850838906033745005768485309904775938397821509752276627527375696738576919881104481457113426840867612374960141247095088040150648872850973920833044480, 11875949417739028010713263929921432013649875702521293726687369725962785785818293267442819609845433975697883918403571425461059068429368494675471418886706954240000, 5259515125602474837722328158236528051769478329942399735789797945063479271727646510070469133521443917319440709767840235159826005373668408144965349775769600000000, 1131449753859955153790816226224948804933118235633153880474440279938915395316969571792301205552549769024773163051306321667772607261381013118585824870400000000000, 156601743303645357548755861219554276416328599348993590094734400166811775890344714167415799726297152338105295699437327021701844742349432235124326400000000000000, 15622509773933821867512147023236009685249526547144183492921715521671549248722626521815026081867324867060726468165721564001939856693898436935680000000000000000, 1194367257043766375486666936101500690202456699267569393538903934160408012535099453959468139340564738221200160096886154676914660392241725440000000000000000000, 72757230744765032280543814293470779714736127010683845063383837637121039246139714950305051639054430534787074527957820196055371533516800000000000000000000000, 3603939227635492471473179116617478776221500334699588086782966729988026580986644739741822157503012018793572703924723869839209267200000000000000000000000000, 141765015639888338672233253192288146718360448474462174998016303732301626665701055730705031523269171514897267862886352630579200000000000000000000000000000, 3926632182132722708589064894530736913273381213888495398816562696259462249006200120509814831495550661410355694243906846720000000000000000000000000000000, 55207239294748590539053594815243388609988350770098039582048225073418138267710439964285048586382740847054385483612160000000000000000000000000000000000]

private theorem dual_eq_dim6_tight :
    polyTrim (polyScale 26668076187324 (dualComboZ 2 coeffsZ_dim6_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim6_tight) (sosPolyZ qSosSq_dim6_tight qSosRem_dim6_tight)) := by
  decide

private theorem dual_nonneg_check_dim6_tight :
    qSosSq_dim6_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim6_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim6_tight :
    polyTrim (polyScale 1 (polyShiftRat 10872 1000 (primalComboZ 2 coeffsZ_dim6_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim6_tight) pShiftRem_dim6_tight)) := by
  decide

private theorem primal_nonneg_check_dim6_tight :
    pShiftRem_dim6_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim6_tight :
    (primalComboZ 2 coeffsZ_dim6_tight).headD 0 = 471048100184212538357462987948152900230093761997719428512272332792877877317463764176659055793971754856858952212116791130245841289216 ∧
      (dualComboZ 2 coeffsZ_dim6_tight).headD 0 = 471048100184212538357462987948152900230093761997719428512272332792877877317463764176659055793971754856858952212116791130245841289216 := by
  decide

private theorem len_coeffs_dim6_tight : coeffsZ_dim6_tight.length = 20 := by decide

noncomputable def cohnElkiesWitness_dim6_tight : CohnElkiesWitness 6 :=
  mkIntLaguerreWitness (n := 6) (α := 2) (M := 19)
    (by norm_num) coeffsZ_dim6_tight len_coeffs_dim6_tight
    10872 1000 (by norm_num) (by norm_num)
    26668076187324 (by norm_num) qRoots_dim6_tight qSosSq_dim6_tight qSosRem_dim6_tight
    dual_eq_dim6_tight dual_nonneg_check_dim6_tight.1 dual_nonneg_check_dim6_tight.2
    471048100184212538357462987948152900230093761997719428512272332792877877317463764176659055793971754856858952212116791130245841289216 (by norm_num) zero_vals_dim6_tight.1 zero_vals_dim6_tight.2
    1 (by norm_num) pShiftRoots_dim6_tight pShiftRem_dim6_tight
    primal_eq_dim6_tight primal_nonneg_check_dim6_tight

theorem hermiteFactor_dim6_tight_le :
    cohnElkiesWitness_dim6_tight.hermiteFactor ≤ (1315422 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 6) (α := 2) (M := 19) (hα := by norm_num)
    (cs := coeffsZ_dim6_tight) (hlen := len_coeffs_dim6_tight)
    (u_num := 10872) (u_den := 1000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 26668076187324) (hSQ := by norm_num)
    (qRoots := qRoots_dim6_tight) (qSq := qSosSq_dim6_tight) (qRem := qSosRem_dim6_tight)
    (hdual_eq := dual_eq_dim6_tight)
    (hsq_nn := dual_nonneg_check_dim6_tight.1) (hrem_nn := dual_nonneg_check_dim6_tight.2)
    (D0 := 471048100184212538357462987948152900230093761997719428512272332792877877317463764176659055793971754856858952212116791130245841289216) (hD0 := by norm_num)
    (hP0 := zero_vals_dim6_tight.1) (hQ0 := zero_vals_dim6_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim6_tight) (pRem := pShiftRem_dim6_tight)
    (hprimal_eq := primal_eq_dim6_tight) (hp_nn := primal_nonneg_check_dim6_tight)
    (a := 1315422) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim6_tight {B : Basis 6} (hB : B.det ≠ 0) :
    ∃ v : Vector 6, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1315422 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 6) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim6_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim6_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim6_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim6_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim6_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim6_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (6 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 6) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

/-! ### Dimension 7 Certified Degree-19 Cohn-Elkies Witness (`1366458/1000000`) -/

private def coeffsZ_dim7_tight : List ℤ :=
  [772340916045990028725157196722111344240529315319313198654264639535201790107099013134697565277180691201533736473490526663116366361526374880777790312672033910240070848302463042272, -19204847223847003975243494396690770344717974557162112166184814232075502392179955920715806535428959244160752996372914206412729527319719019207004407390936041482704823798165039168, -3755295487320741556504377430601330218872647456532834811598525198432996776807929254368063268691802755552685754961631828374057793181293269563235366537392665494865507647497306288, 257551846857800106608374788836588232652453530613502899573204134194463733232585854695145582311888522480646260628093380590025313910012015264233342016053049983449540988140290112, 5444340231441679400594511729093794982495547409152351655554460734828617477452435158024518184390795954384906872334471630667344654837297973757489350251100817994863907874772496, -465615671797687238804754482630750523388357208764677110817842383174653604919059983425421249295439167013488407885837371742466343033605781863209370567206611334882011050832160, -4896433588743521206017086159255499044992004614393416982956811981105067286829938904482136210514461027159329702307017785856015476964028655618771153196058505079138565799048, 583431189334316331609572604889606946738649786185772548207824953434834976396439732313124565277185653439612818356962593745838890944233367452932291086172495158951778551232, 3026816353326345980994789188096879873242628589295293597269726935592237165378029042762185277581673158592669807762508064960513123059649576642917332471545728812049280374, -462965334952796750947390623072985875651483578904768439552473435312190617151732846558628949981277934949823121380058105222022946295368701099919129287096253071326582980, -1433282154196121655645087724664905832090306529954659033024120140108935251517347151255220218570050244049671961478634184776587069029335914384241314320852477804194287, 300143689486093078788012486488437916344295469996072946232565544549104161390106888419618717018846160746989823949255612657388547702724992643694720171097660760702268, 521652715233859026828972616284397519964065310310864299740370453746428568138504342128678926132242343749843985163529175323972404680639964391111375124848569356808, -141284203245065019344531979570082532243487823616188457239767617066029286231657589665682467802077014486915794941569372454367167006502260303391791688655617775112, -153757418269855288902125025307341053464917238628530422860148827883088009549994140031505167188826021513018990294296649524199747589414221724974171050875082026, 60361024292629761833391052320152688098074871067300961293742289963040099055383657550349636779098432884771390399401816224239600386061807394407710306500323320, 32847578002883013967364261592053077867858122169754516142488279954390605913258882310363068979148192313684796233105181601342377808559737955910390315798538, -17374396061346396258015168095886113372426696096860962304738624109324834825200058457992802798805288371692166473600227402668245902666124690563944328641172, -5113172633110932108506002219260265452784510124350958253784618816302181565739173711986522480080432507920043153256971091101154255895715692736368835639, 4807289026502758244117407492150745460732416324689655218680845838738092525966021358706554381620137858380462615858273655665208490634848860971510235660]

private def qRoots_dim7_tight : List (ℤ × ℤ) :=
  [(2, 23), (2, 49), (1, 37), (2, 101), (1, 68)]

private def qSosSq_dim7_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 547979015772651149507036259716755468888324633774774602205790353665736506547105990969520232383293915543160771634830277429068421853178825335627365492448019586048, 915, 27818), (5, 132880798169236924562513444642679744045037600418160674156302911203695846575896108432933891962874658971657078813075855491823776175827931276854977639279196320181760, 743, 17266)]

private def qSosRem_dim7_tight : List ℤ :=
  [191011983059746061932471137087526901389427435232170418042015884375619368529480758195600170989808452532150772786237790881724903802785802226856866819102086131587003515887101440, 123390911124393758576958095269686068979617104893417141015376731537375174367783736770504155443936304612582811334837024719825342352930342630041621067236297765708802190022169600, 28403238594575475759465647840540678194540699140044818630752054172342914606982120360576519489786196184066840598793429446995549503323287381290650344678185825943100525433521920, 4547306885795225282593299561470578437551186081365946153979706243144321568048640218321014634453277854252572198553075295672897138105042530980339046376122288860100254334845440, 301914467148443573539894641458203751296261183692488220423046768666076078854984283667388135303812741089816381641912913756403036216547897985411808752133446609291731878352640, 27630664750659050761226005216353381288076901405789685902084349844051406699021677043883914979304763523447620238330879309605873999204855409754310296120768314556084261304320, 0, 169146522853292958341508515609048475408903967938601164328665702176449273999300674552913823375004268580856517574075728646491811230624234915913312600760591072827336360448, 0, 612827579843727695987964695749196889542657436555308059379678359823354797050023763455540606683360906779749549258158437060177532943411335295476728054002195023406924800]

private def pShiftRoots_dim7_tight : List (ℤ × ℤ) :=
  [(125, -1596), (250, -6317), (125, -4846), (250, -14067)]

private def pShiftRem_dim7_tight : List ℤ :=
  [1340006692309482187745825122087945182920141112136993077788427240206203786591827040989889226688423069256039738338073895675571421273959135344171208861181740521540397678590839709297814079034804367985213440, 925685492668193233736457098513992392875662134619379245150657688649657603151403825115956593165530145794577096846556821981208721084702103210862418168594908602191929105548345071764880780862109714082693120000, 406007020433215611575092200591790753769199098131890377516283097459484401097355281288789438728401691574874174519293294294139359123400579442695365794653310765813605761764728681384581180010949037260800000000, 86361201076183095675767514027880877510259575916631069087769182023738189822359259883771545689609485140314554540941315546384581553892738082083070170943597239488626309735061333928679710039159603200000000000, 11794270540680831385618915769650517934577618936627249868746681360890070381449909942026898915094058850087528518162111001304337507270408297943680547960008945421113428119155503768334337520435200000000000000, 1157514487359174192147883202235291978567383792933250254071626063625233143052889744147676078894538387535041556568311997127112359453428980071423810152401549004617419715115451162341450711040000000000000000, 86641040381950456622247646651860929209333128644537749773535089946938125272921114570814735172701547028233922362389302895193018133282021923314867738750164287797834224146110917346590720000000000000000000, 5115190610541628753852793290353032641564969836609537477582410456620646078011472221022014028741932984899409866790508529683175746268874773042297712527640974395415111466825967206400000000000000000000000, 240379332314426378617843920312375174988431099016014687958645283913160588505490681277353042774001513273507357732816131554402127224898716401286986571900821100032562610936217600000000000000000000000000, 8684308768593781721973166658151457791160823982490952328115546554159758862894799441863325257585234497439524138526972611690950383334128112548004022324464742972727597465600000000000000000000000000000, 214291150470453530144630346378491731007094605929618364200796156504380495299724999564001834502141924844208680023833648114941790068386062499378610355518271001890652160000000000000000000000000000000, 2642835091359875060771667144075882042350871081164619073759995025791718055481099845488913399027711436384712506939122729228855755814169361379262367985785980846080000000000000000000000000000000000]

private theorem dual_eq_dim7_tight :
    polyTrim (polyScale 27211112706155 (dualHalfComboZ 5 coeffsZ_dim7_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim7_tight) (sosPolyZ qSosSq_dim7_tight qSosRem_dim7_tight)) := by
  decide

private theorem dual_nonneg_check_dim7_tight :
    qSosSq_dim7_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim7_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim7_tight :
    polyTrim (polyScale 1 (polyShiftRat 11732 1000 (primalHalfComboZ 5 coeffsZ_dim7_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim7_tight) pShiftRem_dim7_tight)) := by
  decide

private theorem primal_nonneg_check_dim7_tight :
    pShiftRem_dim7_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim7_tight :
    (primalHalfComboZ 5 coeffsZ_dim7_tight).headD 0 = 575739684473698838725723298039898789371271223472390697422415156798988416367456848727105131135064735154691474069358021280086053116509371621193702440447332618817828785978208100352 ∧
      (dualHalfComboZ 5 coeffsZ_dim7_tight).headD 0 = 575739684473698838725723298039898789371271223472390697422415156798988416367456848727105131135064735154691474069358021280086053116509371621193702440447332618817828785978208100352 := by
  decide

private theorem len_coeffs_dim7_tight : coeffsZ_dim7_tight.length = 20 := by decide

noncomputable def cohnElkiesWitness_dim7_tight : CohnElkiesWitness 7 :=
  mkHalfIntLaguerreWitness (n := 7) (twoAlpha := 5) (M := 19)
    (by norm_num) coeffsZ_dim7_tight len_coeffs_dim7_tight
    11732 1000 (by norm_num) (by norm_num)
    27211112706155 (by norm_num) qRoots_dim7_tight qSosSq_dim7_tight qSosRem_dim7_tight
    dual_eq_dim7_tight dual_nonneg_check_dim7_tight.1 dual_nonneg_check_dim7_tight.2
    575739684473698838725723298039898789371271223472390697422415156798988416367456848727105131135064735154691474069358021280086053116509371621193702440447332618817828785978208100352 (by norm_num) zero_vals_dim7_tight.1 zero_vals_dim7_tight.2
    1 (by norm_num) pShiftRoots_dim7_tight pShiftRem_dim7_tight
    primal_eq_dim7_tight primal_nonneg_check_dim7_tight

theorem hermiteFactor_dim7_tight_le :
    cohnElkiesWitness_dim7_tight.hermiteFactor ≤ (1366458 : ℝ) / 1000000 :=
  hermiteFactor_mkHalfIntLaguerreWitness_le
    (n := 7) (twoAlpha := 5) (M := 19) (hα := by norm_num)
    (cs := coeffsZ_dim7_tight) (hlen := len_coeffs_dim7_tight)
    (u_num := 11732) (u_den := 1000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 27211112706155) (hSQ := by norm_num)
    (qRoots := qRoots_dim7_tight) (qSq := qSosSq_dim7_tight) (qRem := qSosRem_dim7_tight)
    (hdual_eq := dual_eq_dim7_tight)
    (hsq_nn := dual_nonneg_check_dim7_tight.1) (hrem_nn := dual_nonneg_check_dim7_tight.2)
    (D0 := 575739684473698838725723298039898789371271223472390697422415156798988416367456848727105131135064735154691474069358021280086053116509371621193702440447332618817828785978208100352) (hD0 := by norm_num)
    (hP0 := zero_vals_dim7_tight.1) (hQ0 := zero_vals_dim7_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim7_tight) (pRem := pShiftRem_dim7_tight)
    (hprimal_eq := primal_eq_dim7_tight) (hp_nn := primal_nonneg_check_dim7_tight)
    (a := 1366458) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim7_tight {B : Basis 7} (hB : B.det ≠ 0) :
    ∃ v : Vector 7, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1366458 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 7) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim7_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim7_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim7_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim7_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim7_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim7_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (7 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 7) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

end HermiteSVP.AnthropicLattice.CohnElkies
