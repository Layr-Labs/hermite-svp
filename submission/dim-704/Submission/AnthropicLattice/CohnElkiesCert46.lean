/-
SPDX-License-Identifier: Apache-2.0

Self-contained pure-integer (`List ℤ`) Sum-of-Squares Cohn-Elkies certificate verifier and
certified `dim-46` witness (`hermiteFactor ≤ 25712216 / 10000000`, i.e. `γ_46 ≤ 661118 / 100000`).

The pure-integer SOS verifier (`checkCeCertI`) and `ceCert_46` polynomial data are adapted from
accepted `dim-1024` submission `4f3a9721` (`cryptogakusei`, `CohnElkiesCert.lean` &
`CohnElkiesData4.lean`) and bridged directly to `AnthropicLattice.CohnElkies.mkLaguerreWitness`
using pure kernel reduction (`decide`; zero `sorry`, zero `native_decide`, zero custom axioms).
-/
import Submission.AnthropicLattice.CohnElkies

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.AnthropicLattice.CohnElkies

open scoped BigOperators Nat Polynomial
open Real

/-! ## Section 1: Pure-Integer Polynomial Arithmetic & Real Evaluation -/

private def polyEvalR : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * polyEvalR cs x

private def polyAddI : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddI as bs

private def polyScaleI (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

private def polyMulI : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddI (polyScaleI a q) (0 :: polyMulI as q)

private def polyPowI (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMulI (polyPowI p n) p

private def polyTrimI (p : List Int) : List Int :=
  (p.reverse.dropWhile (· == 0)).reverse

private def polyOfNat (p : List Nat) : List Int :=
  p.map Int.ofNat

private theorem polyEvalR_add (p q : List Int) (x : ℝ) :
    polyEvalR (polyAddI p q) x = polyEvalR p x + polyEvalR q x := by
  induction p generalizing q with
  | nil => simp [polyAddI, polyEvalR]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddI, polyEvalR]
    | cons b bs =>
      simp only [polyAddI, polyEvalR, Int.cast_add, ih bs]
      ring

private theorem polyEvalR_scale (c : Int) (p : List Int) (x : ℝ) :
    polyEvalR (polyScaleI c p) x = (c : ℝ) * polyEvalR p x := by
  induction p with
  | nil => simp [polyScaleI, polyEvalR]
  | cons a as ih =>
    have hcons : polyScaleI c (a :: as) = (c * a) :: polyScaleI c as := rfl
    rw [hcons, polyEvalR, polyEvalR, Int.cast_mul, ih]
    ring

private theorem polyEvalR_mul (p q : List Int) (x : ℝ) :
    polyEvalR (polyMulI p q) x = polyEvalR p x * polyEvalR q x := by
  induction p with
  | nil => simp [polyMulI, polyEvalR]
  | cons a as ih =>
    simp only [polyMulI, polyEvalR_add, polyEvalR_scale, polyEvalR, Int.cast_zero, zero_add, ih]
    ring

private theorem polyEvalR_pow (p : List Int) (n : Nat) (x : ℝ) :
    polyEvalR (polyPowI p n) x = (polyEvalR p x) ^ n := by
  induction n with
  | zero => simp [polyPowI, polyEvalR]
  | succ n ih => simp [polyPowI, polyEvalR_mul, ih, pow_succ]

private theorem polyEvalR_append_zeros (p : List Int) (k : Nat) (x : ℝ) :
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

private theorem polyEvalR_trim (p : List Int) (x : ℝ) :
    polyEvalR (polyTrimI p) x = polyEvalR p x := by
  unfold polyTrimI
  simpa using polyEvalR_dropLeading_rev p.reverse x

private theorem polyEvalR_ofNat_nonneg (p : List Nat) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ polyEvalR (polyOfNat p) x := by
  induction p with
  | nil => simp [polyOfNat, polyEvalR]
  | cons a as ih =>
    simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg hx ih)

private theorem polyEvalR_eq_sum (p : List Int) (x : ℝ) :
    polyEvalR p x = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * x ^ j := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a as ih =>
    simp only [polyEvalR, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, pow_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private theorem polyEvalR_zero (p : List Int) :
    polyEvalR p 0 = (p.headD 0 : ℝ) := by
  cases p <;> simp [polyEvalR]

/-! ## Section 2: Scaled Laguerre Polynomials in `ℤ[u]` Bridged to `genLaguerre` -/

private def fallEven (d k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => fallEven d k m * (d + 2 * k - 2 - 2 * m)

private theorem fallEven_eq_descPoch {d k m : Nat} (hd : 1 ≤ d) (hmk : m ≤ k) :
    (fallEven d k m : ℝ) = (2 : ℝ) ^ m * descPoch ((d : ℝ) / 2 - 1 + (k : ℝ)) m := by
  induction m with
  | zero => simp [fallEven, descPoch]
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hmk)
    have hsub_ge : 2 * m + 2 ≤ d + 2 * k := by omega
    have hcast_fac : ((d + 2 * k - 2 - 2 * m : Nat) : ℝ) =
        2 * (((d : ℝ) / 2 - 1 + (k : ℝ)) - (m : ℝ)) := by
      have h1 : d + 2 * k - 2 - 2 * m = d + 2 * k - (2 * m + 2) := by omega
      rw [h1, Nat.cast_sub hsub_ge]
      push_cast; ring
    have hdp : descPoch ((d : ℝ) / 2 - 1 + (k : ℝ)) (m + 1) =
        descPoch ((d : ℝ) / 2 - 1 + (k : ℝ)) m * (((d : ℝ) / 2 - 1 + (k : ℝ)) - (m : ℝ)) := by
      simp [descPoch, Finset.prod_range_succ]
    simp only [fallEven, Nat.cast_mul, ih', hcast_fac, hdp, pow_succ]
    ring

private def scaledLaguerreI (d k : Nat) : List Int :=
  (List.range (k + 1)).map fun j =>
    let coeff : Int := (2 ^ j * Nat.choose k j * fallEven d k (k - j) : Nat)
    if j % 2 == 0 then coeff else -coeff

private theorem polyEvalR_scaledLaguerreI {d : Nat} (hd : 1 ≤ d) (k : Nat) (u : ℝ) :
    polyEvalR (scaledLaguerreI d k) u =
      ((2 ^ k * k.factorial : Nat) : ℝ) * (genLaguerre ((d : ℝ) / 2 - 1) k).eval u := by
  rw [polyEvalR_eq_sum]
  unfold scaledLaguerreI genLaguerre
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  simp only [List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k + 1 := Finset.mem_range.mp hj
  have hjle : j ≤ k := Nat.le_of_lt_succ hjk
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
  rw [hcoeff_cast, fallEven_eq_descPoch hd (Nat.sub_le k j)]
  unfold genLaguerreCoeff
  rw [ite_eq_left hjle]
  have hch_fac : (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) * (j.factorial : ℝ) =
      (k.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjle
    have hcast : ((k.choose j * j.factorial * (k - j).factorial : Nat) : ℝ) = (k.factorial : ℝ) :=
      by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hpow2 : (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjle]
  have hden_ne : (((k - j).factorial * j.factorial : ℕ) : ℝ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  set α : ℝ := descPoch ((d : ℝ) / 2 - 1 + (k : ℝ)) (k - j)
  push_cast
  field_simp [hden_ne]
  have hcomb : (2 : ℝ) ^ j * (Nat.choose k j : ℝ) * (2 : ℝ) ^ (k - j) *
      ((k - j).factorial : ℝ) * (j.factorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    calc (2 : ℝ) ^ j * (Nat.choose k j : ℝ) * (2 : ℝ) ^ (k - j) *
          ((k - j).factorial : ℝ) * (j.factorial : ℝ)
        = ((2 : ℝ) ^ j * (2 : ℝ) ^ (k - j)) *
            ((Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) * (j.factorial : ℝ)) := by ring
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by rw [hpow2, hch_fac]
  linear_combination α * u ^ j * hcomb

/-! ## Section 3: Linear Combinations, Shift-Scale, and Möbius Transforms -/

private def buildLaguerreCombAux (d : Nat) (alt : Bool) : Nat → List Int → List Int
  | _, [] => []
  | k, a :: as =>
    let ak := if alt && k % 2 == 1 then -a else a
    polyAddI (polyScaleI ak (scaledLaguerreI d k)) (buildLaguerreCombAux d alt (k + 1) as)

private def buildLaguerreComb (d : Nat) (alt : Bool) (a : List Int) : List Int :=
  buildLaguerreCombAux d alt 0 a

private theorem polyEvalR_buildLaguerreCombAux {d : Nat} (hd : 1 ≤ d) (alt : Bool)
    (k0 : Nat) (a : List Int) (u : ℝ) :
    polyEvalR (buildLaguerreCombAux d alt k0 a) u =
      ∑ i : Fin a.length,
        (if alt then (-1 : ℝ) ^ (k0 + i.val) else 1) *
          ((a[i.val] : Int) : ℝ) *
          (((2 ^ (k0 + i.val) * (k0 + i.val).factorial : Nat) : ℝ) *
            (genLaguerre ((d : ℝ) / 2 - 1) (k0 + i.val)).eval u) := by
  induction a generalizing k0 with
  | nil => simp [buildLaguerreCombAux, polyEvalR]
  | cons c cs ih =>
    simp only [buildLaguerreCombAux, polyEvalR_add, polyEvalR_scale, polyEvalR_scaledLaguerreI hd,
      ih (k0 + 1), List.length_cons, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
      cases alt
      · simp
      · rcases Nat.even_or_odd' k0 with ⟨m, rfl | rfl⟩
        · simp [pow_mul]
        · have hmod : (2 * m + 1) % 2 = 1 := by omega
          simp [hmod, pow_succ, pow_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hk : k0 + 1 + i.val = k0 + (i.val + 1) := by omega
      simp [Fin.val_succ, hk]

private theorem polyEvalR_buildLaguerreComb {d : Nat} (hd : 1 ≤ d) (alt : Bool) (a : List Int) (u : ℝ) :
    polyEvalR (buildLaguerreComb d alt a) u =
      ∑ i : Fin a.length,
        (if alt then (-1 : ℝ) ^ i.val else 1) *
          (((a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)) *
          (genLaguerre ((d : ℝ) / 2 - 1) i.val).eval u := by
  unfold buildLaguerreComb
  rw [polyEvalR_buildLaguerreCombAux hd alt 0 a u]
  refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add]; ring

private def polyShiftScaleGo (N u0Num u0Den sc : Nat) : Nat → List Int → List Int → List Int → List Int
  | _, _, acc, [] => acc
  | j, cur, acc, c :: cs =>
    let lin : List Int := [(u0Num : Int), ((u0Den * sc : Nat) : Int)]
    let term := polyScaleI (c * ((u0Den ^ (N - j) : Nat) : Int)) cur
    polyShiftScaleGo N u0Num u0Den sc (j + 1) (polyMulI cur lin) (polyAddI acc term) cs

private def polyShiftScaleI (P : List Int) (u0Num u0Den sc : Nat) : List Int :=
  polyShiftScaleGo (P.length - 1) u0Num u0Den sc 0 [1] [] P

private theorem polyEvalR_shiftScaleGo (N u0Num u0Den sc : Nat) (j : Nat)
    (cur acc : List Int) (cs : List Int) (y : ℝ)
    (hcur : polyEvalR cur y = ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ j)
    (hlen : j + cs.length ≤ N + 1) :
    polyEvalR (polyShiftScaleGo N u0Num u0Den sc j cur acc cs) y =
      polyEvalR acc y +
        ∑ i ∈ Finset.range cs.length,
          ((cs.getD i 0 : Int) : ℝ) * (u0Den : ℝ) ^ (N - (j + i)) *
            ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ (j + i) := by
  induction cs generalizing j cur acc with
  | nil => simp [polyShiftScaleGo]
  | cons c rest ih =>
    simp only [polyShiftScaleGo, List.length_cons] at hlen ⊢
    have hcur' : polyEvalR (polyMulI cur [(u0Num : Int), ((u0Den * sc : Nat) : Int)]) y =
        ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ (j + 1) := by
      rw [polyEvalR_mul, hcur]
      simp only [polyEvalR, mul_zero, add_zero, pow_succ]
      push_cast; ring
    rw [ih (j + 1) _ _ hcur' (by omega), polyEvalR_add, polyEvalR_scale, hcur,
      Finset.sum_range_succ']
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, Int.cast_mul, Nat.cast_pow]
    have hsum :
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : Int) : ℝ) * (u0Den : ℝ) ^ (N - (j + 1 + k)) *
            ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ (j + 1 + k) =
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : Int) : ℝ) * (u0Den : ℝ) ^ (N - (j + (k + 1))) *
            ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ (j + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : j + 1 + k = j + (k + 1) := by omega
      rw [hk]
    rw [hsum]; push_cast; ring

private theorem polyEvalR_shiftScaleI (P : List Int) (u0Num u0Den sc : Nat) (hden : 0 < u0Den) (y : ℝ) :
    polyEvalR (polyShiftScaleI P u0Num u0Den sc) y =
      (u0Den : ℝ) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) / (u0Den : ℝ)) := by
  unfold polyShiftScaleI
  rw [polyEvalR_shiftScaleGo (P.length - 1) u0Num u0Den sc 0 [1] [] P y
    (by simp [polyEvalR]) (by omega)]
  simp only [polyEvalR, zero_add]
  rw [polyEvalR_eq_sum, Finset.mul_sum]
  have hdenR : (u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ P.length - 1 := by
    have := Finset.mem_range.mp hj; omega
  rw [div_pow]
  have hpow : (u0Den : ℝ) ^ (P.length - 1) = (u0Den : ℝ) ^ (P.length - 1 - j) * (u0Den : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [hpow]
  field_simp [pow_ne_zero j hdenR]

private def polyMobiusLeftGo (N u0Num u0Den : Nat) : Nat → List Int → List Int → List Int
  | _, acc, [] => acc
  | j, acc, c :: cs =>
    let scale : Int := c * ((u0Num ^ j * u0Den ^ (N - j) : Nat) : Int)
    let mon : List Int := List.replicate j 0 ++ polyPowI [1, 1] (N - j)
    polyMobiusLeftGo N u0Num u0Den (j + 1) (polyAddI acc (polyScaleI scale mon)) cs

private def polyMobiusLeftI (P : List Int) (u0Num u0Den : Nat) : List Int :=
  polyMobiusLeftGo (P.length - 1) u0Num u0Den 0 [] P

private theorem polyEvalR_replicate_zero_append (j : Nat) (q : List Int) (t : ℝ) :
    polyEvalR (List.replicate j 0 ++ q) t = t ^ j * polyEvalR q t := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append, polyEvalR, Int.cast_zero, zero_add, ih,
      pow_succ']
    ring

private theorem polyEvalR_mobiusLeftGo (N u0Num u0Den : Nat) (j : Nat)
    (acc : List Int) (cs : List Int) (t : ℝ) (hlen : j + cs.length ≤ N + 1) :
    polyEvalR (polyMobiusLeftGo N u0Num u0Den j acc cs) t =
      polyEvalR acc t +
        ∑ i ∈ Finset.range cs.length,
          ((cs.getD i 0 : Int) : ℝ) * ((u0Num : ℝ) * t) ^ (j + i) *
            ((u0Den : ℝ) * (1 + t)) ^ (N - (j + i)) := by
  induction cs generalizing j acc with
  | nil => simp [polyMobiusLeftGo]
  | cons c rest ih =>
    simp only [polyMobiusLeftGo, List.length_cons] at hlen ⊢
    rw [ih (j + 1) _ (by omega), polyEvalR_add, polyEvalR_scale,
      polyEvalR_replicate_zero_append, polyEvalR_pow, Finset.sum_range_succ']
    simp only [polyEvalR, Int.cast_one, mul_zero, add_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, Int.cast_mul,
      Nat.cast_mul, Nat.cast_pow, mul_pow]
    have hsum :
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : Int) : ℝ) * ((u0Num : ℝ) ^ (j + 1 + k) * t ^ (j + 1 + k)) *
            ((u0Den : ℝ) ^ (N - (j + 1 + k)) * (1 + t) ^ (N - (j + 1 + k))) =
        ∑ k ∈ Finset.range rest.length,
          ((rest.getD k 0 : Int) : ℝ) * ((u0Num : ℝ) ^ (j + (k + 1)) * t ^ (j + (k + 1))) *
            ((u0Den : ℝ) ^ (N - (j + (k + 1))) * (1 + t) ^ (N - (j + (k + 1)))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : j + 1 + k = j + (k + 1) := by omega
      rw [hk]
    rw [hsum]; push_cast; ring

private theorem polyEvalR_mobiusLeftI (P : List Int) (u0Num u0Den : Nat) (hden : 0 < u0Den)
    {t : ℝ} (ht : 0 ≤ t) :
    polyEvalR (polyMobiusLeftI P u0Num u0Den) t =
      ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) * t) / ((u0Den : ℝ) * (1 + t))) := by
  unfold polyMobiusLeftI
  rw [polyEvalR_mobiusLeftGo (P.length - 1) u0Num u0Den 0 [] P t (by omega)]
  simp only [polyEvalR, zero_add]
  rw [polyEvalR_eq_sum, Finset.mul_sum]
  have hden_pos : (0 : ℝ) < (u0Den : ℝ) * (1 + t) := mul_pos (by exact_mod_cast hden) (by linarith)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ P.length - 1 := by
    have := Finset.mem_range.mp hj; omega
  rw [div_pow]
  have hpow : ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1) =
      ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1 - j) * ((u0Den : ℝ) * (1 + t)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [hpow]
  field_simp [pow_ne_zero j hden_pos.ne']

/-! ## Section 4: Pure-Integer SOS Checker & Bridge to `CohnElkiesWitness` -/

private structure SosWitnessI where
  M : Nat
  A : List Int
  B : List Int
  N : List Nat
  R : List Nat

private def checkSosI (F : List Int) (w : SosWitnessI) : Bool :=
  0 < w.M &&
  (polyTrimI (polyScaleI (w.M : Int) F) ==
    polyTrimI (polyAddI
      (polyMulI (polyAddI (polyMulI w.A w.A) (polyMulI w.B w.B)) (polyOfNat w.N))
      (polyOfNat w.R)))

private theorem checkSosI_sound (F : List Int) (w : SosWitnessI) (hchk : checkSosI F w = true) :
    ∀ y : ℝ, 0 ≤ y → 0 ≤ polyEvalR F y := by
  simp only [checkSosI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hM, heq⟩
  intro y hy
  have hval := congrArg (fun p => polyEvalR p y) heq
  rw [polyEvalR_trim, polyEvalR_trim, polyEvalR_scale, polyEvalR_add, polyEvalR_mul,
    polyEvalR_add, polyEvalR_mul, polyEvalR_mul] at hval
  have hsq : 0 ≤ polyEvalR w.A y * polyEvalR w.A y + polyEvalR w.B y * polyEvalR w.B y :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hN : 0 ≤ polyEvalR (polyOfNat w.N) y := polyEvalR_ofNat_nonneg w.N hy
  have hR : 0 ≤ polyEvalR (polyOfNat w.R) y := polyEvalR_ofNat_nonneg w.R hy
  have hMpos : (0 : ℝ) < ((w.M : Int) : ℝ) := by exact_mod_cast hM
  have hprod_nn : 0 ≤ ((w.M : Int) : ℝ) * polyEvalR F y := by
    rw [hval]
    exact add_nonneg (mul_nonneg hsq hN) hR
  exact nonneg_of_mul_nonneg_right hprod_nn hMpos

private structure CeCertI where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int
  wP : SosWitnessI
  wQR : SosWitnessI
  wQL : SosWitnessI

private def checkCeCertI (c : CeCertI) (gNum gDen : Nat) : Bool :=
  if 0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.scP && 0 < c.scQ && 0 < gDen && 0 < c.a.length then
    let P := buildLaguerreComb c.d false c.a
    let Q := buildLaguerreComb c.d true c.a
    let P0 := P.headD 0
    let Q0 := Q.headD 0
    if 0 < P0 && 0 < Q0 then
      let FP := polyScaleI (-1) (polyShiftScaleI P c.u0Num c.u0Den c.scP)
      let FQR := polyShiftScaleI Q c.u0Num c.u0Den c.scQ
      let FQL := polyMobiusLeftI Q c.u0Num c.u0Den
      checkSosI FP c.wP &&
      checkSosI FQR c.wQR &&
      checkSosI FQL c.wQL &&
      decide (c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat ^ 2 * gDen ^ c.d ≤
              c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat ^ 2 * gNum ^ c.d)
    else false
  else false

private theorem pi_gt_ce : ((15707963 : ℝ) / 5000000) < Real.pi := by
  have h := Real.pi_gt_d20
  linarith

private noncomputable def ceWitnessOfCert (c : CeCertI) (gNum gDen : Nat)
    (hchk : checkCeCertI c gNum gDen = true) :
    { w : CohnElkiesWitness c.d // w.hermiteFactor ^ 2 ≤ (gNum : ℝ) / (gDen : ℝ) } := by
  unfold checkCeCertI at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    rcases hpos with ⟨⟨⟨⟨⟨⟨hd, hu0N⟩, hu0D⟩, hscP⟩, hscQ⟩, hgD⟩, haLen⟩
    set P := buildLaguerreComb c.d false c.a
    set Q := buildLaguerreComb c.d true c.a
    set P0 := P.headD 0
    set Q0 := Q.headD 0
    dsimp only at hchk
    split at hchk
    · rename_i hPQ0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0 hchk
      rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
      rcases hchk with ⟨⟨⟨hchkP, hchkQR⟩, hchkQL⟩, hboundNat⟩
      let M : ℕ := c.a.length - 1
      have hM1 : M + 1 = c.a.length := by omega
      let coeffs : Fin (M + 1) → ℝ := fun i =>
        ((c.a[i.val]'(by omega) : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
      let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
      have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
      have hP_eq : ∀ u : ℝ, (laguerreCombo ((c.d : ℝ) / 2 - 1) M coeffs).eval u = polyEvalR P u := fun u => by
        rw [polyEvalR_buildLaguerreComb hd false c.a u, laguerreCombo, Polynomial.eval_finsetSum]
        refine Finset.sum_equiv (finCongr hM1) (fun _ => by simp) fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, finCongr_apply, Fin.val_cast, coeffs,
          Bool.false_eq_true, ↓reduceIte, one_mul]
      have hQ_eq : ∀ u : ℝ, (laguerreDualCombo ((c.d : ℝ) / 2 - 1) M coeffs).eval u = polyEvalR Q u := fun u => by
        rw [polyEvalR_buildLaguerreComb hd true c.a u, laguerreDualCombo, Polynomial.eval_finsetSum]
        refine Finset.sum_equiv (finCongr hM1) (fun _ => by simp) fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, finCongr_apply, Fin.val_cast, coeffs,
          ↓reduceIte]
      have hP0_val : polyEvalR P 0 = (P0 : ℝ) := polyEvalR_zero P
      have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := polyEvalR_zero Q
      have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
      have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
      have hP_le : ∀ u : ℝ, u0 ≤ u → (laguerreCombo ((c.d : ℝ) / 2 - 1) M coeffs).eval u ≤ 0 := by
        intro u hu
        rw [hP_eq u]
        let y : ℝ := (u - u0) / (c.scP : ℝ)
        have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
        have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
        have hsos := checkSosI_sound _ c.wP hchkP y hy_nn
        rw [polyEvalR_scale, polyEvalR_shiftScaleI P c.u0Num c.u0Den c.scP hu0D y] at hsos
        have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y) / (c.u0Den : ℝ) = u := by
          dsimp only [y, u0]
          have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
          field_simp [hdenR, hscPR.ne']; ring
        rw [hu_eq] at hsos
        have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (P.length - 1) := pow_pos (by exact_mod_cast hu0D) _
        have hneg : 0 ≤ -(polyEvalR P u) := by
          have : 0 ≤ (c.u0Den : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
            simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
          exact nonneg_of_mul_nonneg_right this hdenPow
        linarith
      have hQ_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ (laguerreDualCombo ((c.d : ℝ) / 2 - 1) M coeffs).eval u := by
        intro u hu
        rw [hQ_eq u]
        by_cases hu_ge : u0 ≤ u
        · let y : ℝ := (u - u0) / (c.scQ : ℝ)
          have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
          have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
          rw [polyEvalR_shiftScaleI Q c.u0Num c.u0Den c.scQ hu0D y] at hsos
          have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scQ : ℝ) * y) / (c.u0Den : ℝ) = u := by
            dsimp only [y, u0]
            have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
            field_simp [hdenR, hscQR.ne']; ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (Q.length - 1) := pow_pos (by exact_mod_cast hu0D) _
          exact nonneg_of_mul_nonneg_right hsos hdenPow
        · have hu_lt : u < u0 := not_le.mp hu_ge
          let t : ℝ := u / (u0 - u)
          have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
          have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
          rw [polyEvalR_mobiusLeftI Q c.u0Num c.u0Den hu0D ht_nn] at hsos
          have hu_eq : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u := by
            have h1t : 1 + t ≠ 0 := by linarith
            have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
            have h1 : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u0 * t / (1 + t) := by
              dsimp only [u0]; field_simp [hdenR, h1t]
            rw [h1]
            have hsub : u0 - u ≠ 0 := by linarith
            rw [div_eq_iff h1t]
            dsimp only [t]; field_simp [hsub]; ring
          rw [hu_eq] at hsos
          have hfac_pos : (0 : ℝ) < ((c.u0Den : ℝ) * (1 + t)) ^ (Q.length - 1) :=
            pow_pos (mul_pos (by exact_mod_cast hu0D) (by linarith)) _
          exact nonneg_of_mul_nonneg_right hsos hfac_pos
      let w : CohnElkiesWitness c.d :=
        mkLaguerreWitness coeffs u0 hu0_pos hQ_ge (by rw [hQ_eq, hQ0_val]; exact hQ0R) hP_le
      refine ⟨w, ?_⟩
      have hw_sq : w.hermiteFactor ^ 2 =
          (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) := by
        unfold CohnElkiesWitness.hermiteFactor w mkLaguerreWitness
        dsimp only
        rw [fourier_radialLaguerreCombo, Complex.ofReal_re, radialPolyGaussian_apply,
          radialPolyGaussian_apply]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.exp_zero, mul_one, hP_eq, hQ_eq, hP0_val, hQ0_val]
        rw [mul_pow, Real.sq_sqrt (div_pos hu0_pos (by positivity)).le,
          ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      rw [hw_sq]
      have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
        have := pi_gt_ce; linarith
      have hu0_pi_le : u0 / (2 * Real.pi) ≤
          ((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) := by
        dsimp only [u0]
        have h1 : (c.u0Num : ℝ) / (c.u0Den : ℝ) / (2 * Real.pi) ≤
            (c.u0Num : ℝ) / (c.u0Den : ℝ) / ((31415926 : ℝ) / 5000000) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
        refine h1.trans_eq ?_
        have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
        field_simp [hdenR]
      have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
        have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
        exact_mod_cast this
      have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
        have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
        exact_mod_cast this
      have hnatR :
          (c.u0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (P0 : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
          (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (Q0 : ℝ) ^ 2 * (gNum : ℝ) ^ c.d := by
        have hcast :
            ((c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
            ((c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
          exact_mod_cast hboundNat
        push_cast at hcast
        rw [hP0_toNat, hQ0_toNat] at hcast
        exact hcast
      have hpow_le :
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
          ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
        have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
        have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
        rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
        rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
        have hden1 : (0 : ℝ) < (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
        have hden2 : (0 : ℝ) < (Q0 : ℝ) ^ 2 := by positivity
        have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
        linarith
      have hstep1 :
          (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
        mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
      have hstep2 :
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
          (gNum : ℝ) / (gDen : ℝ) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd)
        linarith
      exact hstep1.trans hstep2
    · simp at hchk
  · simp at hchk

/-! ## Section 5: Dimension 46 Certified Witness (`γ_46 ≤ 661118/100000`, `h_46 ≤ 25712216/10000000`) -/

private def ceCert_46 : CeCertI :=
  ⟨46, 653, 16, 33, 40,
   [72175968088081991397915425986313690625944519197843842750787608379392000000000, -583986226665398273717284405849962786009108072646034937258606329856000000000, -82256145425822399443565768352124561562087960282839970196442054656000000000, 842609918693379374647012220154358201100316524361668903290452049920000000, 45442608945818155319002225930537918950656104007538533266127585280000000, -511459771718553746729359100060337021493773579626399603443630080000000, -16578556648898772300202692666600014780661337545086134690775040000000, 197265087184239353228370919916569145152449236783404091965440000000, 4529962008773705531707475213945146409323741266222249934848000000, -55122844265368042291888704246509422287208896602019201024000000, -989693265887558286169122518870410954455248050304581632000000, 12035805776595183892934438677505001536465857828356096000000, 179926894718139710343187673427351957572809956261888000000, -2132892508773615977494226514295985617894825053388800000, -27864109250406823378302214538962375368890331955200000, 315023682549670717070990106519762920231927808000000, 3730966344757965745948376135912289704135884800000, -39229564137800545046150421225932238461337600000, -434674023239908907294585223371201068400640000, 4148027867544896423312646214115005562880000, 44130761383900263681710817476503142400000, -370352938391355925168722706421514240000, -3879221566022296005461574559334400000, 27605513965797189778426536001536000, 291729100059340215279031664640000, -1659151041483098738190680064000, -18283814640179576688904704000, 75745182395677530662784000, 917709316191579645676800, -2155591730504268650880, -33339493037347445520, 12540501353837160, 701738893120210, 1538644934227],
   ⟨18446744073709551616, [49944728896, -5392419795516, 9792673358183, 28579737659324, -45444395725884, -46208248559735, 73131955561825, 27258375155226, -54136120374307, -2031016045660, 19042483599318, -3245182320879, -2697013927588, 893004854087, 46381604550, -45307068168, 4294967296], [1487223966122, -2004449701791, -15754344222574, 23526673397603, 40409718110586, -63456340785128, -39263440889051, 69759020755447, 12489374411838, -35887830862617, 2431077318294, 8243517270071, -1959655438917, -560808109871, 244809436230, -22843333861, 0], [60016773840775584580656866877058091565389009466177774832373279662070088887778301833398831543922154637623296, 9290684465024364807934627455772654034927233195019405864187581819453657653385750770919345052023617927009804484608], [383411879843045407421589828255017485349248452930007546346041469106150414650990041556581500057566332585720506048824362401792, 59351657394824984520648015400558993002934035500914647037923454502340889053653632988395979527938847864606754923554021136937254912, 174240531317201069392303259496051041961871972523433580753987011065227881429623275605174874760155320726661424578435648491557486592, 342697104264956203884654693841886944012940122305186866405947235532860653220431740794474537023659732524596406963348961898983849984, 814338386209967503225090649125644207674878728073602981106077944338813664255614959219090646207400279241069553422256994546217910272, 1533696277124056663327494241003622354164004352574125599764768949254324324695515528444057426338351696148728209894604699950615887872, 1254395680076014262308331478830301404062208309169739884327140439529252940403920915191002064352446027126239425738779456594534989824, 4012868284933496594333645667747815406994085005005154085005757786540412704280151380302705352625698238422867509348458910944608649216, 612303179187270848773328440887078408554560671247266088052522975476506344434334877384565194283527823332718579671462509315220307968, 5324990504040411414712356348850215342000565028144304395222211451753030048112513594577821792059311210980428596005926469816213831680, 4467974460859564338450827437336716455854205863082115810518380349972338156837263584598088891692505538984215825992162485529649086464, 2589262436725257100818335608712795103817470238854662866169065207488918281470534841643432142735767970763654708956720820899243098112, 5945407822818702927573492523785916970099931508979809265288750020876647709659123707332435212037350177991161621949406273793500905472, 1751437126069266295187402418708811923005228701011849467500020992896026508598049843448325557655807128059188296023473731666574311424, 3378802982453770494178967800161697742934464896432999087171150036813522832007840963621735968940038352378039618552129890245840732160, 3299919668715130087871651892257247180183282261703512914776824618491967429808489567576155227567321090747669981770041655930916962304, 205948982761962355455310219077332329063437262716759519027236737133816229883113878551623387463281474505473760599036279338718724096, 2086240825254929470910427465034677033075038480450611048929389893396919313963388531582522044198840805965740244635244606704416980992, 958481255219640411362546598555381326703713918256240301425254079739868613739817956003898700496216000083917488291099149798570196992, 650131831533459763064340472022871186769816245941671087533669659849717308110206702954558837022894196931503781833933529593342328832, 719533903565846146383940504274875668803542318269570310974454248697761628525969642700861289953336980857112499175906085230979579904, 59540146458403233581680675818341842475114281805242886640905167055878741205141129519865110247832730052655422318892137552289988608, 298152092468205712805187742798801257189825257213699724965732444235385773682403675176806747052733861469646123290924385770194075648, 28411054120759079905149027978827348754302575921718346040418014827712025226145074681489095076327668511756682101000355573149990912, 88278366917870230769782444677287724769855040647056940091484330581704218797715360288991484231660742943136104723593968783556870144, 10542234225795800558820442626902990107856426830476297491892067065439064961515628125713602226626507948755116818932367634911461376, 19728894321605938358804449266699023428447126942774293712761819083507691537998337418498028590541754784588661593084364061042278400, 403499426073709043938658898682632190613173463691599944625700029796557484541524073410490780144771641696434146156000538292912128, 3079661887535601311333816175367081272471291867905039009222957302439693662191312433444480909867128355161437327028134347272093696, 442022681373319954326819838451497926633967391474895488173544556123916946909561922755203675297087998936211901799786349449969664, 204940875665511225287380534042224430281077088397847303748114005059663144076345469400937650028120385875440608794543831121920000, 79927334180927134848779895227666911001779806866836749027797564953235514831469715952188360536059091917289955572300377711706112, 10425294159941310713032025524479948887021504086776424003920489591336955656723966417287118787815335157962160970689932257394688, 494447235601636856803190778404099754588480837068030746734689820389516614658755342706295198967240371368636150498671443574784]⟩,
   ⟨75557863725914323419136, [29576511602, -1994032296405, 27830995858517, -36532890784196, -169071256986985, 240003603930601, 312802419183959, -463481481434630, -216828835530788, 388266731790236, 34855244692194, -149261060107414, 17091795281944, 23481546431701, -5322530437870, -976195958658, 274877906944], [237955435827, -6721794728191, 4072381899482, 87350088569187, -108168465870675, -258242023351163, 367894936621537, 285871301616866, -471919338850500, -113056307779348, 271286275748920, -4883535903353, -68034909954890, 10788235572192, 5720585982304, -1327488881663, 0], [5835441595817337041226745796993434015821897038011508156360753610055894920358823399077018577855843456322828243042304, 5309668524767071040768523537609978768160791780582629817600731619641060209790154658051625220614704187445258592714752], [134209425494102099609529860317448011188731261444323664832126797785162261764220331355991302173861471136929460400307526393627934720, 7693886169308417590666696238222470419912068197159114335066277551903327903383468692391113832231671219333324192398387487991608115200, 116780910084758562175731618548311543127634763777450046774298056982599275828901092500758448688669894554874558964364129107834369474560, 183598962763963416947273127697240315829306075233265664773173975277344446334456894781224381786604373166704797389159547384425051324416, 972780536142098046812199273724536496555517329863336959114625748065648545129047920974932087743220482342142366549479536319751744651264, 1001823195707170079043088467971644343999173344324617604621160161484645887147899629844957311820442282262145655976875199979940508336128, 4733734010557455887980016708219223990705696388729685440401446732422981507913950158098928792630605496895366907833108033712371372392448, 269799367252058905850623400228188626667602148666948289524810971168836276217187461639991452340316788338444752691145953513708414042112, 12777731406104821705613370459860887865633417133496758271396361636304692921793871420726350574751304551128066943512310337703486729224192, 9340356085740397598251735936029490969032658799151355868333537635768256732307821609672423032573044587030942784464331882954664322269184, 15920257436803474603919295787109574862851404442284897477986097374292003211151655086898658923579995635829182066948881908691800688689152, 27273614110438823666107544530308099566094467059244079181694865903737799551022474236721506148149432182211572157812006076189193984278528, 71481384329236875318805106195137148452292116627630865658997483137100399095281855727142954203073228669497590253383542258943494455296, 32540393416200092924456910359088109214723202564071043986584590162624897497034718943094716746741771878975026372221206726054784698155008, 24495583376283061770569480906684888329629994678103717751266693517794288182579258067777519691733022807943578119084343945441582847623168, 13065984897597147727212030319308412081829807748057345894578421613402603328987702460125876366011431558462067495033616907301382996885504, 30384651006989279765658544023969790886234416959487787313329629410468781996250124071948636055102984954520343369770058651573264456876032, 10156734039508200624953249331785785840051602728482853689278757140216908426250149281735550241219827282308361052572795274474149466079232, 15591320078148439677800045065755069239281505825133806509439920552434653181290941770992815236335190957959363142492495426394884692508672, 15972494943649861291054413953247450554025856292039619501385862321184364123864826432180925555174359315300942492878352619519037231071232, 1005055049401841330281672842817901446780894720243814038048089187912836798901806936693979435197665083583956968718347101843109804244992, 9398955687718662367397465211750370465327110870073605325049795435402976681020517910962993435372336023879525149527368917265358595817472, 3312124589091064760282181038285137740124420474893973486562525267895978083158717851706835342282869909320913206887673983472527629877248, 3090262410772796782749076531589545760075570207118295591290961274627844247574343738672479454992511745505421412203150383588930102493184, 2123208251672306008543183772686407691288245516193125059567432880689264512723739280990741111534482397760578841716592132104022260711424, 604825557135664542331328423423064151327275918206683762322371790399132612401851065240997315790594223936316295686090806935198629888000, 700283294342069325434097839900988976249964265371341140112922199578994835538467353208730911462549635963637381136903253476650304667648, 78020668528390650679135090886554910021306234681790178638735425413765780850131241581700987361939659841504368737966872390415713042432, 140220780527044792165527660450268533707938470662593759522928629255129885238751704498027585449008590475913607813844740195588170055680, 10431433291357596527357908335376192246016447530758984996887885715528701728050408498866607545583454643282202325096851922269056794624, 16880512842882654128918557247328209611206013724443975468666607333351364996734366919898579820421005933246967375258569864476465561600, 1709109844629944033514940696487721278638815942988304797249519123233088009420069088651427170101768825926987509323691812943791390720, 968718907765868564912513032907780449072568887655774464174553411300978296314817390303791359793159567324887517958920603016064139264, 161499737967244135589676308343338346043638824243176709735431752954935923325995811711751443099166208709931325105506164291013705728]⟩,
   ⟨1, [], [], [], [35201316698929480763062722765730305887717531760709067174612429071878965932393107620112259510856609087619072000000000, 1605123636936007211975680200681549998412673928760661046845007029564523108430809051631437284138483227373338624000000000, 33383254868024966170001671179572323144519226406178696265667357378044894317669029528207520190742219271106985984000000000, 435973743157164987446938568513933028555385810513685948610667666393074534277650482204321748185950804890901272330240000000, 4042900413459168779632493099863166261494459081625634222692286275189340970656751360190008453523534380261433734594560000000, 28509483968231046151849395447380811093996907243550124436259115231424403528377826450662290551764014964350581546680320000000, 159461846792706539255975018029038911145249142996973699530892912781541890350226177312840747027626437182807886685798400000000, 727787905706026997341509145003553747125808803038616815600642902579990158368531420873876510488354583205492683870044160000000, 2765467471450326950035698198369483017352626825888836626475959106534798350648796238263062442372029204597758380046548992000000, 8878248300324205453755628928614116587756479099251654532147749232466443799288126041963456187697297960604458528226148352000000, 24345799120113942004050491135786813920756923576180276460187655089488492159335051669194347962950562933105036071717044224000000, 57492195169898776373758870104355925605923237716907902465765138921163878405999038470279148201840175789801505272440553472000000, 117629542074079849427147902603640945286037905031786075237258749068543842727111869834323580390416166306865426759694680064000000, 209434205979714754950427063110331453573879706245674579837667785023411727347798112048155656948031909031876206109362277580800000, 325456008285860096633897090589898008717867949814162205016561723958301806657758140177010633364875081417685616167070203904000000, 442190345042163312496291492115029818198583876074658575912492293241675519918007690199363068785525135523496621364050971852800000, 525625207426209106763758569276691810312367684531822611166659982361273452169589701411898615861124725800888849650372365516800000, 546407100813581460548196937335872351602548638793257147429351410938665318549054326173367362738793868304177655012679850393600000, 496027542015342653494410112143657507218578993610131451105999450320366071648350228286342103555417019978403683999772919726080000, 392249550902228431045464718874021767426216719725734845856906118744917141691746484656256752637509651445703888520914382356480000, 269225355040378039076921715254187919781521498238689882649687046739930711753089964401539851824145918936708563754402279587840000, 159608306388088688426442073418861595287205718089974653954641905734587802268101192383398568643532024951542200844274116853760000, 81217454469644036625728740194949850578247861922386940829711942725204519876592428188689120028619185900229134818041082675200000, 35190514153809607386395224025808897278709424506987191994938571023783125583489845237244924810992099525192056624342626205696000, 12852719080816820425088108870565550016292320813189813231783745546254482923649548317523356126933069905458511372606368645120000, 3906480325920447476840822369541703685196226189445952516199520507927606218003576626915698727867651000976501654189944864768000, 971927706115684404556053888050774857036661146511524759961499701324426751655762459196942625793470579662920225829249089536000, 193701881983379202678109837726485516428082907659728728114210960553214597190722311845612864991275542901235033720745885696000, 30029916344628983117129155215920534549125258617928646279521851535292106015968349678866905590458766784418545143734505308160, 3474868037758839660388818465045660083656445734060126461886311493703717607470236373736769685372732420753251873506585477120, 282187252719973796426388066862289791609520999548464913651611259164359331331060650390903233552242622773108634995623198720, 14574640264667728371912029302820307834194029269891109091601209378921010677602463504304738201836033808558574402032107520, 403792393508411904466595314632462920311824970466670638184257405595863782614135343680192915130544941910377054873845760, 4440618538239249530714165251095729786126002188643547294825492414025767697584615571325900965647002968587762906693632]⟩⟩


private theorem ceCert_46_ok : checkCeCertI ceCert_46 661118 100000 = true := by decide

noncomputable def cohnElkiesWitness_dim46_tight : CohnElkiesWitness 46 :=
  (ceWitnessOfCert ceCert_46 661118 100000 ceCert_46_ok).1

theorem hermiteFactor_dim46_tight_le :
    cohnElkiesWitness_dim46_tight.hermiteFactor ≤ (25712216 : ℝ) / 10000000 := by
  have hsq : cohnElkiesWitness_dim46_tight.hermiteFactor ^ 2 ≤ (661118 : ℝ) / 100000 :=
    (ceWitnessOfCert ceCert_46 661118 100000 ceCert_46_ok).2
  have hnn : 0 ≤ cohnElkiesWitness_dim46_tight.hermiteFactor := by
    unfold CohnElkiesWitness.hermiteFactor
    exact mul_nonneg cohnElkiesWitness_dim46_tight.radius_pos.le
      (Real.rpow_nonneg (div_nonneg cohnElkiesWitness_dim46_tight.fn_zero_pos.le
        cohnElkiesWitness_dim46_tight.fourier_zero_re_pos.le) _)
  have hrat : (661118 : ℝ) / 100000 ≤ ((25712216 : ℝ) / 10000000) ^ 2 := by norm_num
  nlinarith only [hsq, hnn, hrat, sq_nonneg ((25712216 : ℝ) / 10000000 - cohnElkiesWitness_dim46_tight.hermiteFactor)]

end HermiteSVP.AnthropicLattice.CohnElkies
