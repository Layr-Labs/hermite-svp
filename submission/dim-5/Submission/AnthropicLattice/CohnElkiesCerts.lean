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


/-! ### Dimension 4 Certified Degree-19 Cohn-Elkies Witness (`1204053/1000000`) -/

private def coeffsZ_dim4_tight : List ℤ :=
  [3192373849798391626688187853226861512100339040467076734803768367214604563953479787811493109279970834995985665345243523371632933341082662340285031359333677931650919320, -154701952398445786936698823249871037110630325332161755345876145910390902210597301929720455570737015987469016867859350242466069946979293573463727954857209181801792000, -86521404246336243189985376260933228200860082935018429797074210453211115586611753417184148237214194052376516443087932225179356789085604570130193729923722692333531840, 15787440735198568081778132277885575586037185228526589811062865717970894043354596291415606023491267065871983721955292433512902665718533435744747093027979449402960000, 561311437072008720635344359388890025191421901825560412933690800463254108998601354818573661932722271330936223935934090010396836166502567507915079355431893400683897, -126399508631126459458381781135854114165287716646851031422429002114659006336847118427213592195232077493497379222455175634399490014632989590490145490204738422270400, -2193385539432576041025397169495345694194730117369955722681225595059037678129533736279736099777661786791498145265946466885805925079807916150973223292809039146991, 668311530761497281171490947302286863022671412694132481729384111396298811224694133761432538892778499770986650362420098887233199807485365933273219563635566653400, 5968612789033944874670381176874133659168793489587986307001220023454414963954083647408707323801813836930132089731842758579157888212964894447194056499711744119, -2238686458445771366180264340019527468344897865591064331346604498638852388114642467106711864681642671928658288362425267156394136220100408843461988468682289120, -12975057347561937917762740137316390046201697914324898119248725074234571661218247139977249341168097094789240828594739785912034863600425845608711199464790465, 7183986235513480396077900921289979092590343373592550570537835131146630929047563879365386237372213412442917331987762358152512797739510712306245575533468040, 21846881485107293512376483935823674515446894588650497912902193807698601878929506787074910991896003161952056367934612357999706688497964546244595062817840, -16605043114507170213974434789470720154122932891277715351387001491970329654716626470785927972685240509196363457139008720060635390000889027107682772513920, -29305735279217813436627712625438671366240370627019724201718561345084616044100597552878934835968712555642275480906058006912690858433418852586476896352, 32390307033586693466791623700549392491761049722829154914285758215225690293055702016778509733827050780521437749456281162415750264435810892042535197440, 29241020321159670843567571096392167187325764638326673851400989855896216873124866370432182469810741709492981816237221325785495346544902703278678016, -33284900755740236216627651167132323240897392661292269026560661186197707336147083060189571829223285596357485027357944121985023053027290109811189760, -30657106602912313893440893938202236381019314623138140784439872767028494290935183276998896239453569972949222155324607271147155750989540893913344, 95467484354788520799681532724291361181245168402248396234485563785837104145243047024407452352175431301080453730506592041616996229004043017881600]

private def qRoots_dim4_tight : List (ℤ × ℤ) :=
  [(1, 9), (2, 45), (2, 67), (1, 48), (1, 61)]

private def qSosSq_dim4_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 46428887367746368988162026457722677184315198585402634499020667673421947520968442478123281074425498107156958798357324018071626043456117461248092748, 711, 20614), (5, 21243460083010736906531972915305240141387062771236173020794450290667473482134391243927787701110329268308363852627563084384965474708723179843828418798, 550, 8667)]

private def qSosRem_dim4_tight : List ℤ :=
  [3053485416202070176569516565308206763536591409600015253480665757365640453705152273834881509575164793370496502893763350197545724543860796969163837448822692268240, 2108404362093845222776451105687559253958165259631121857549333370346867976747296328357433564220550772165352708789369230054915313907949339980562997269583061678620, 517831870177946501539347502317056161983293848642199646724567269355861603038878869231390395793418439041067749031887656153431478953280776810469887724307979940473, 88242864792738897716370150919384479044204362463302346489030527497463138706957822409711714570222829005692527825901548352582695483908992933022581049214226532462, 4292688401579091520206690304843659844086443603345080686278961851246618464363964883007638033050700137755165098355631478655629168048619233408202627665451030041, 421425549140162372291841742901917998777506512318355603344812187086961513842695868221532295017983391557875994523833437101164296841943269146906606622035421610, 0, 2306143174427277661033928876486960673867541030919517767415516429881086783765280155107325095529556941889438991121827263849982081139661266265657618070481528, 0, 18637129901518829317562572697778660111846106646013718218346865485726751538514029335321945799731880145218332627957528299129612021633236925173595545755892]

private def pShiftRoots_dim4_tight : List (ℤ × ℤ) :=
  [(1000, -13391), (1000, -24391), (1000, -38891), (1000, -51891)]

private def pShiftRem_dim4_tight : List ℤ :=
  [6902186153022102485151131687858066523335751825816631037691875949721851020604661835015781113282123928746928684423937015680092519302335216724713084066996985892781844224094139693367398400, 5090678465676505546601126568948567443385431674823397126439428346768841630081089623782484870202536131885572522046226126302190121640929759665462044610598403661714730674768939915692697600000, 2459486171124432503583128861216776948810527131053770970940287813989882368612531621601762963924327254894359423528245914193907306388804114289825210428654186617287898187555279526912000000000, 574865240339815949036611343495170002807120400040979224973773469026584876909495475183734533877547963148096030246818975981903857120268748847774284117023407787601944746103697664000000000000, 86221182017050003741508578095887103883633359532462032327586083124648367593431684150074640396549893699924973394351533932249409243952168290068131508077842717007798311324672000000000000000, 9323887886293059873878758981145523388769735397282563760034695377190947525673639756102379482924254164627980222613339823169222898536857420899867799241606860233598047539200000000000000000, 772388970829185903137984279550227308539493064194980482280122907077762669112752904794371881649293197073295054728216858105128973805204230186846113747167057436138700800000000000000000000, 50893685233540749438445811438648178135828465157068755351775327847278491085412920406503447717652139280165869311206938654726504719380677427979961939223486294528000000000000000000000000, 2781316494463294117775211270724496107310920005678547108961805367347784668212909679437579249387756761045751377420200205569814757675275782902758203060046336000000000000000000000000000, 130724544965183403248252927061962240342058628365218101826930564339925905336590374071546817755301022021874946951980555393324772419403526938802724293888000000000000000000000000000000, 4823029353728941269516654155164904276318345523247605383359380689252265285277990900855228596866308045855886918973025021168278749450763496348551782400000000000000000000000000000000, 95467484354788520799681532724291361181245168402248396234485563785837104145243047024407452352175431301080453730506592041616996229004043017881600000000000000000000000000000000000]

private theorem dual_eq_dim4_tight :
    polyTrim (polyScale 7057130751 (dualComboZ 1 coeffsZ_dim4_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim4_tight) (sosPolyZ qSosSq_dim4_tight qSosRem_dim4_tight)) := by
  decide

private theorem dual_nonneg_check_dim4_tight :
    qSosSq_dim4_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim4_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim4_tight :
    polyTrim (polyScale 1 (polyShiftRat 9109 1000 (primalComboZ 1 coeffsZ_dim4_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim4_tight) pShiftRem_dim4_tight)) := by
  decide

private theorem primal_nonneg_check_dim4_tight :
    pShiftRem_dim4_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim4_tight :
    (primalComboZ 1 coeffsZ_dim4_tight).headD 0 = 2731300491093093360499935768214471322238925312505526088470121515643712428537827480403786052761225373009979493143232208836937931786123032593976094798771502126972416000 ∧
      (dualComboZ 1 coeffsZ_dim4_tight).headD 0 = 2731300491093093360499935768214471322238925312505526088470121515643712428537827480403786052761225373009979493143232208836937931786123032593976094798771502126972416000 := by
  decide

private theorem len_coeffs_dim4_tight : coeffsZ_dim4_tight.length = 20 := by decide

noncomputable def cohnElkiesWitness_dim4_tight : CohnElkiesWitness 4 :=
  mkIntLaguerreWitness (n := 4) (α := 1) (M := 19)
    (by norm_num) coeffsZ_dim4_tight len_coeffs_dim4_tight
    9109 1000 (by norm_num) (by norm_num)
    7057130751 (by norm_num) qRoots_dim4_tight qSosSq_dim4_tight qSosRem_dim4_tight
    dual_eq_dim4_tight dual_nonneg_check_dim4_tight.1 dual_nonneg_check_dim4_tight.2
    2731300491093093360499935768214471322238925312505526088470121515643712428537827480403786052761225373009979493143232208836937931786123032593976094798771502126972416000 (by norm_num) zero_vals_dim4_tight.1 zero_vals_dim4_tight.2
    1 (by norm_num) pShiftRoots_dim4_tight pShiftRem_dim4_tight
    primal_eq_dim4_tight primal_nonneg_check_dim4_tight

theorem hermiteFactor_dim4_tight_le :
    cohnElkiesWitness_dim4_tight.hermiteFactor ≤ (1204053 : ℝ) / 1000000 :=
  hermiteFactor_mkIntLaguerreWitness_le
    (n := 4) (α := 1) (M := 19) (hα := by norm_num)
    (cs := coeffsZ_dim4_tight) (hlen := len_coeffs_dim4_tight)
    (u_num := 9109) (u_den := 1000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 7057130751) (hSQ := by norm_num)
    (qRoots := qRoots_dim4_tight) (qSq := qSosSq_dim4_tight) (qRem := qSosRem_dim4_tight)
    (hdual_eq := dual_eq_dim4_tight)
    (hsq_nn := dual_nonneg_check_dim4_tight.1) (hrem_nn := dual_nonneg_check_dim4_tight.2)
    (D0 := 2731300491093093360499935768214471322238925312505526088470121515643712428537827480403786052761225373009979493143232208836937931786123032593976094798771502126972416000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim4_tight.1) (hQ0 := zero_vals_dim4_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim4_tight) (pRem := pShiftRem_dim4_tight)
    (hprimal_eq := primal_eq_dim4_tight) (hp_nn := primal_nonneg_check_dim4_tight)
    (a := 1204053) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim4_tight {B : Basis 4} (hB : B.det ≠ 0) :
    ∃ v : Vector 4, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1204053 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 4) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim4_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim4_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim4_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim4_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim4_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim4_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (4 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 4) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

/-! ### Dimension 5 Certified Degree-19 Cohn-Elkies Witness (`1261441/1000000`) -/

private def coeffsZ_dim5_tight : List ℤ :=
  [10557293973829642237475179242379665932670880733072657706473984324262878576473506012776126688439410518275675810888751122196334508193238003419066096615302435833366215484153462678000, -242120778847099682608631073656989652669852244106657796554617378237248895054122640378119093332860161313877544115003099057248259616459052958576820632232110287672351845303853848752, -63301502307040107330299481416707744731487689739415729446790666214704326814637764215007343031354332216394236752790708917540928798717542581815828517641156489125802155342331435072, 4836076015252525291908674579129103257469403075792113522624426625856208690509452999115456161134053500410125780285333659764744242766592299011954362225039171570499938231035978960, 99917547342405635798394718832688751520580073015053207253194805521190576878873852549362406935561828612373154283453895090231223399862671383382164105959399379520212582236840768, -9449746798555863952547272760637652595389558376929805333528773731192875548981071900645779374508300214642222838889490938350362327060061888516394296230135460503781710327004632, -96515457889518830928868644767977951529470080020556508138268951841473706635715469881706325852585629115834229084974686291838711254802360781643594134503355700279310158961996, 12636860037490019117177995406058623294187091336835381867279765653341587525585043988193253227202542809175633633939700567600374441521081064019101444242438126052621446816056, 64595744404913775528070145504432805435446114436922152264291826405093418175912656845182786646024418434003330075396645246453938398921989314921505981871042903185178340393, -10586172352780220713408087390054897032283347576070250918277859912111023286884087710953885459693844833213414699153970860147621042952298263448293900649171976607647989907, -34161934719161457765604490866186281775997771252755587490240474847715187666108657606372396155531451378794449108567596409909458720227466443322641140538245378261881595, 8192700347807718877278508114566542737895151650947320377843900040336049131264967221564112846228789279587538065859853726058919901680180902364677477275187075220547217, 13870665591220239383219373928924009131979708568883856913995682099614573068278027980522343128528433528926579641279450184336643668542784584940776526959621411004842, -4521641467409783139798718256895994026071145244861190027769679926048051066838491186011679393296425028336930586195569890707328697687769800737383728444931431026102, -4469096512705701591310767827757653706282585561723968627680459972586873475646340475553658467675202554368600280440359855743380489311589807284683943767248778578, 2104909483044575294567248768447643632875435715247549468691512849416080030197906424175806675174298932199167139877837720463814951128482499934921399344953213818, 1064404607610788192369048858547169608876249191826362440792118225470008746822223897105241632361572460920488433356081027075441683255726244107694358349739181, -606916516119919046423403143216990800949673938816245434177996858415482381391642461960423431474421175656629446329370203270092884570971989665763065819249887, -225393661715076213226929326605200476221150955018914898161125729735444254459585732344182287623304778480046019560720242785484234826564059482180791069303, 280063854488378547904423191972698946657629302933861366621988427136179502281561749497150268268667541260108920479457405301905038065072844548839310662205]

private def qRoots_dim5_tight : List (ℤ × ℤ) :=
  [(1, 10), (1, 23), (2, 69), (1, 49), (2, 127)]

private def qSosSq_dim5_tight : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 200278915219446196753885716209588261614438622012609113180902935024459104040906717254359347817004954967501095275677430759239892814735959068650965228239945143308288, 859, 24932), (5, 51676501558006119642120309751522410011330430394360152821309343450047873530199256766190422431126378088872642242872633554556005015313178608819457699900644466482888704, 829, 14086)]

private def qSosRem_dim5_tight : List ℤ :=
  [27673292720277166983984843714296042989886892507957375128561367919611460540917868588549281601333704419797459266199026658774836438714720792557370176560708461047368696040098160640, 18393351125952397026706042210375001186071477876897835569457572610257635114930653048633925687922636579496751935161350086930218238931923448293564658651446739218061779527387242496, 4404114744211949408315169130215776362332824085845960742125710036448026171182357204487336140186769094070655219667557571511042973626163508635030417625983456623086019203399155712, 738433527174261926308118278965166036094089093281521119463808577305805453472475471689956905678990170529991325594632754569554434578072461919588050577174006745926649085442760704, 41615189741814758572821562265652205567277385461443178853006413960614398860635994115294955884733716820921359292842092862245871447944756742232808728696326447057240645938190336, 4221004535066189209692060145643320850132123018528755319458212022310839914285994948769428391978582626248521670749847039366143362185572227970077418152358807550954094275561472, 0, 24850057172637660874770373808570792627888173627314613064555303082337346810663082470903306998425360374922946095065337967142624879189071636755411114733322317408181034254336, 0, 139104093534345638149143204649323875575570984835640213889823577329225201936301792478199894491469020020955268868262152216539594171910043258386327636848892837588590047232]

private def pShiftRoots_dim5_tight : List (ℤ × ℤ) :=
  [(500, -6501), (500, -12251), (500, -19501), (500, -26751)]

private def pShiftRem_dim5_tight : List ℤ :=
  [6487212669700987362027444203644342040966502651211758125697954174929912941076310698625732637641105021797021577650727628332201415248790773207140914117996820559546618231081229248454754767651807407636480, 3810257675460035412172061460650864076444958963830868619187009290449327767292095666819999702875284494275081894090316397356647370187989691649889076887759760040175312781785833641707252395423491801743360000, 1770932542178294340369042346891439066031986030142314985643475166497616566341213146583709776788603612856631412775390159002222332939470052125524965737041718153944494127583154557848835587636304281600000000, 399976314850981921484211586843014360857944172422818245346820780345137976317936379394419122771605651303219299240558659226371588045399493508637967818063199516123388425582789722828903754078617600000000000, 58184672280803182425142385549215205580954394407803523185969670449087470158419788369580273928156836832384555570112752823508291574286179164340462625335226614220276309839103140133352138342400000000000000, 6112610832052312611982091566835968235680686818933452882074389284032082105155005175070344581507103362257772726429539397667963352795059941253076183745006111371436122050897630508424888320000000000000000, 492665790562566548782923513485861099501888796362579368831514347102872906299291759562545981980882302188260297149982629355579758069359921600032708574367113770321182845882978889891840000000000000000000, 31663839360430967968200193032895810128578018737430365195600782348601593399831334409594197621921195934446018759401994395147298546243121494062084441055614056372056678840087347200000000000000000000000, 1671468811004208820361586511418838433296148073177175586519352049271436324250053630268871197268434422179325021795129974430674500497426225814587856881623289081978948891443200000000000000000000000000, 72268860495957891038406852902116099323064772432969168306417459475997538878026055241263187010200866868381925236027067542352310360733600584033046187593289824681643212800000000000000000000000000000, 2288465764620465947150886182406815327884198122801302049122767766326950773627711963360788866636194384492435035887746773305674633018220701666846085897494087828766720000000000000000000000000000000, 37589534244352771103670841977083490648380198906006606894978321532511559396402034309212651481611050975278076339285443612396848280847593349842397314167330570240000000000000000000000000000000000]

private theorem dual_eq_dim5_tight :
    polyTrim (polyScale 31260974319109 (dualHalfComboZ 3 coeffsZ_dim5_tight)) =
      polyTrim (polyMul (sqRootsPoly qRoots_dim5_tight) (sosPolyZ qSosSq_dim5_tight qSosRem_dim5_tight)) := by
  decide

private theorem dual_nonneg_check_dim5_tight :
    qSosSq_dim5_tight.all (fun x => decide (0 ≤ x.2.1)) = true ∧
      qSosRem_dim5_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem primal_eq_dim5_tight :
    polyTrim (polyScale 1 (polyShiftRat 9998 1000 (primalHalfComboZ 3 coeffsZ_dim5_tight))) =
      polyTrim (polyNeg (polyMul (sqShiftPoly pShiftRoots_dim5_tight) pShiftRem_dim5_tight)) := by
  decide

private theorem primal_nonneg_check_dim5_tight :
    pShiftRem_dim5_tight.all (fun x => decide (0 ≤ x)) = true := by
  decide

private theorem zero_vals_dim5_tight :
    (primalHalfComboZ 3 coeffsZ_dim5_tight).headD 0 = 8633994800241235286852406495295441868617381194548407712002232662314652288091676337063318377723429424410704491635349838103936457193363265534945048383921313339186940455079735296000 ∧
      (dualHalfComboZ 3 coeffsZ_dim5_tight).headD 0 = 8633994800241235286852406495295441868617381194548407712002232662314652288091676337063318377723429424410704491635349838103936457193363265534945048383921313339186940455079735296000 := by
  decide

private theorem len_coeffs_dim5_tight : coeffsZ_dim5_tight.length = 20 := by decide

noncomputable def cohnElkiesWitness_dim5_tight : CohnElkiesWitness 5 :=
  mkHalfIntLaguerreWitness (n := 5) (twoAlpha := 3) (M := 19)
    (by norm_num) coeffsZ_dim5_tight len_coeffs_dim5_tight
    9998 1000 (by norm_num) (by norm_num)
    31260974319109 (by norm_num) qRoots_dim5_tight qSosSq_dim5_tight qSosRem_dim5_tight
    dual_eq_dim5_tight dual_nonneg_check_dim5_tight.1 dual_nonneg_check_dim5_tight.2
    8633994800241235286852406495295441868617381194548407712002232662314652288091676337063318377723429424410704491635349838103936457193363265534945048383921313339186940455079735296000 (by norm_num) zero_vals_dim5_tight.1 zero_vals_dim5_tight.2
    1 (by norm_num) pShiftRoots_dim5_tight pShiftRem_dim5_tight
    primal_eq_dim5_tight primal_nonneg_check_dim5_tight

theorem hermiteFactor_dim5_tight_le :
    cohnElkiesWitness_dim5_tight.hermiteFactor ≤ (1261441 : ℝ) / 1000000 :=
  hermiteFactor_mkHalfIntLaguerreWitness_le
    (n := 5) (twoAlpha := 3) (M := 19) (hα := by norm_num)
    (cs := coeffsZ_dim5_tight) (hlen := len_coeffs_dim5_tight)
    (u_num := 9998) (u_den := 1000) (hu_num := by norm_num) (hu_den := by norm_num)
    (S_Q := 31260974319109) (hSQ := by norm_num)
    (qRoots := qRoots_dim5_tight) (qSq := qSosSq_dim5_tight) (qRem := qSosRem_dim5_tight)
    (hdual_eq := dual_eq_dim5_tight)
    (hsq_nn := dual_nonneg_check_dim5_tight.1) (hrem_nn := dual_nonneg_check_dim5_tight.2)
    (D0 := 8633994800241235286852406495295441868617381194548407712002232662314652288091676337063318377723429424410704491635349838103936457193363265534945048383921313339186940455079735296000) (hD0 := by norm_num)
    (hP0 := zero_vals_dim5_tight.1) (hQ0 := zero_vals_dim5_tight.2)
    (L_P := 1) (hLP := by norm_num)
    (pRoots := pShiftRoots_dim5_tight) (pRem := pShiftRem_dim5_tight)
    (hprimal_eq := primal_eq_dim5_tight) (hp_nn := primal_nonneg_check_dim5_tight)
    (a := 1261441) (b := 1000000) (ha := by norm_num) (hb := by norm_num)
    (by
      have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

theorem exists_short_sq_dim5_tight {B : Basis 5} (hB : B.det ≠ 0) :
    ∃ v : Vector 5, v ≠ 0 ∧ InLattice B v ∧
      (squaredNorm v : ℝ) ≤ ((1261441 : ℝ) / 1000000) ^ 2 * (|B.det| : ℝ) ^ ((2 : ℝ) / 5) := by
  obtain ⟨v, hv_ne, hv_in, hv_sq⟩ :=
    exists_short_vector_sq_of_cohnElkies (by norm_num) hB cohnElkiesWitness_dim5_tight
  refine ⟨v, hv_ne, hv_in, hv_sq.trans ?_⟩
  have hle := hermiteFactor_dim5_tight_le
  have hnn : 0 ≤ cohnElkiesWitness_dim5_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg (cohnElkiesWitness_dim5_tight.radius_pos.le)
      (Real.rpow_nonneg (div_nonneg (cohnElkiesWitness_dim5_tight.fn_zero_pos).le
        (cohnElkiesWitness_dim5_tight.fourier_zero_re_pos).le) _)
  have hdet_eq : ((|B.det| : ℤ) : ℝ) ^ ((2 : ℝ) / (5 : ℕ)) = (|(B.det : ℝ)|) ^ ((2 : ℝ) / 5) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (by positivity)

end HermiteSVP.AnthropicLattice.CohnElkies
