import Submission.Math.CohnElkies65.CohnElkies

/-!
# Pure-Integer Sum-of-Squares Certificate Verifier for Cohn–Elkies (2003)

This module defines a pure-`Int`/`Nat` executable certificate checker `checkCeCertI` (with zero
`Rat` or `Nat.gcd` reduction inside `decide`) and proves its soundness theorem
`checkCeCertI_sound` against `CohnElkies.cohn_elkies_upperTriangular`.

For a dimension `d ≥ 1` and Laguerre-combination coefficients `a : List Int`, define:
- `S_k(u) = (2^k * k!) * L_k^{(d/2 - 1)}(u) ∈ ℤ[u]`,
- `P(u) = ∑_k a_k S_k(u) ∈ ℤ[u]`,
- `Q(u) = ∑_k (-1)^k a_k S_k(u) ∈ ℤ[u]`.

Positivity is certified on three intervals via pure-integer identities
`M * F(y) = (A(y)^2 + B(y)^2) * N(y) + R(y)` (`N, R : List Nat`, `M > 0`):
1. `-P(u₀ + scP * y) ≥ 0` on `y ∈ [0, ∞)` (certifying `P(u) ≤ 0` for `u ≥ u₀`),
2. `Q(u₀ + scQ * y) ≥ 0` on `y ∈ [0, ∞)` (certifying `Q(u) ≥ 0` for `u ≥ u₀`),
3. `(1 + t)^N * u0Den^N * Q(u₀ * t / (1 + t)) ≥ 0` on `t ∈ [0, ∞)` (certifying `Q(u) ≥ 0` for `u ∈ [0, u₀)`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.CohnElkiesCertFast

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies

/-! ## Section 1: Pure-Integer Polynomial Arithmetic & Real Evaluation -/

/-- Horner evaluation of a low-to-high `List Int` polynomial on `ℝ`. -/
def polyEvalR : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * polyEvalR cs x

def polyAddI : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddI as bs

def polyScaleI (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

def polyMulI : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddI (polyScaleI a q) (0 :: polyMulI as q)

def polyPowI (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMulI (polyPowI p n) p

/-- Drop trailing zeros so polynomial equality `polyEqI` is canonical. -/
def polyTrimI (p : List Int) : List Int :=
  (p.reverse.dropWhile (· == 0)).reverse

def polyOfNat (p : List Nat) : List Int :=
  p.map Int.ofNat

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
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    exact add_nonneg ha (mul_nonneg hx ih)

theorem polyEvalR_eq_sum (p : List Int) (x : ℝ) :
    polyEvalR p x = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * x ^ j := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a as ih =>
    simp only [polyEvalR, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, pow_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

theorem polyEvalR_zero (p : List Int) :
    polyEvalR p 0 = (p.headD 0 : ℝ) := by
  cases p <;> simp [polyEvalR]

/-! ## Section 2: Scaled Laguerre Polynomials in `ℤ[u]` -/

/-- Falling even product `∏_{i=0}^{m-1} (d + 2*k - 2 - 2*i)`. -/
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
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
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

/-- Exact integer polynomial `S_k(u) = (2^k * k!) * L_k^{(d/2 - 1)}(u) ∈ ℤ[u]`. -/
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

/-! ## Section 3: Linear Combinations, Shift-Scale, and Möbius Transforms -/

def buildLaguerreCombAux (d : Nat) (alt : Bool) : Nat → List Int → List Int
  | _, [] => []
  | k, a :: as =>
    let ak := if alt && k % 2 == 1 then -a else a
    polyAddI (polyScaleI ak (scaledLaguerreI d k)) (buildLaguerreCombAux d alt (k + 1) as)

def buildLaguerreComb (d : Nat) (alt : Bool) (a : List Int) : List Int :=
  buildLaguerreCombAux d alt 0 a

private theorem polyEvalR_buildLaguerreCombAux {d : Nat} (hd : 1 ≤ d) (alt : Bool)
    (k0 : Nat) (a : List Int) (u : ℝ) :
    polyEvalR (buildLaguerreCombAux d alt k0 a) u =
      ∑ i : Fin a.length,
        (if alt then (-1 : ℝ) ^ (k0 + i.val) else 1) *
          ((a[i.val] : Int) : ℝ) *
          (((2 ^ (k0 + i.val) * (k0 + i.val).factorial : Nat) : ℝ) *
            laguerrePoly ((d : ℝ) / 2 - 1) (k0 + i.val) u) := by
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

theorem polyEvalR_buildLaguerreComb {d : Nat} (hd : 1 ≤ d) (alt : Bool) (a : List Int) (u : ℝ) :
    polyEvalR (buildLaguerreComb d alt a) u =
      ∑ i : Fin a.length,
        (if alt then (-1 : ℝ) ^ i.val else 1) *
          (((a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)) *
          laguerrePoly ((d : ℝ) / 2 - 1) i.val u := by
  unfold buildLaguerreComb
  rw [polyEvalR_buildLaguerreCombAux hd alt 0 a u]
  refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add]; ring

def polyShiftScaleGo (N u0Num u0Den sc : Nat) : Nat → List Int → List Int → List Int → List Int
  | _, _, acc, [] => acc
  | j, cur, acc, c :: cs =>
    let lin : List Int := [(u0Num : Int), ((u0Den * sc : Nat) : Int)]
    let term := polyScaleI (c * ((u0Den ^ (N - j) : Nat) : Int)) cur
    polyShiftScaleGo N u0Num u0Den sc (j + 1) (polyMulI cur lin) (polyAddI acc term) cs

/-- Exact integer shift-scale: `F(y) = u0Den^N * P((u0Num + u0Den * sc * y) / u0Den)` where `N = P.length - 1`. -/
def polyShiftScaleI (P : List Int) (u0Num u0Den sc : Nat) : List Int :=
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

theorem polyEvalR_shiftScaleI (P : List Int) (u0Num u0Den sc : Nat) (hden : 0 < u0Den) (y : ℝ) :
    polyEvalR (polyShiftScaleI P u0Num u0Den sc) y =
      (u0Den : ℝ) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) / (u0Den : ℝ)) := by
  unfold polyShiftScaleI
  rw [polyEvalR_shiftScaleGo (P.length - 1) u0Num u0Den sc 0 [1] [] P y
    (by simp [polyEvalR]) (by omega)]
  simp only [polyEvalR, zero_add, Nat.zero_add]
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

def polyMobiusLeftGo (N u0Num u0Den : Nat) : Nat → List Int → List Int → List Int
  | _, acc, [] => acc
  | j, acc, c :: cs =>
    let scale : Int := c * ((u0Num ^ j * u0Den ^ (N - j) : Nat) : Int)
    let mon : List Int := List.replicate j 0 ++ polyPowI [1, 1] (N - j)
    polyMobiusLeftGo N u0Num u0Den (j + 1) (polyAddI acc (polyScaleI scale mon)) cs

/-- Exact integer left-half Möbius transform:
`F(t) = (1 + t)^N * u0Den^N * P((u0Num * t) / (u0Den * (1 + t)))`. -/
def polyMobiusLeftI (P : List Int) (u0Num u0Den : Nat) : List Int :=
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

theorem polyEvalR_mobiusLeftI (P : List Int) (u0Num u0Den : Nat) (hden : 0 < u0Den)
    {t : ℝ} (ht : 0 ≤ t) :
    polyEvalR (polyMobiusLeftI P u0Num u0Den) t =
      ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) * t) / ((u0Den : ℝ) * (1 + t))) := by
  unfold polyMobiusLeftI
  rw [polyEvalR_mobiusLeftGo (P.length - 1) u0Num u0Den 0 [] P t (by omega)]
  simp only [polyEvalR, zero_add, Nat.zero_add]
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

/-! ## Section 4: Pure-Integer SOS Witness Checker & Master Soundness Theorem -/

structure SosWitnessI where
  M : Nat
  A : List Int
  B : List Int
  N : List Nat
  R : List Nat

def checkSosI (F : List Int) (w : SosWitnessI) : Bool :=
  0 < w.M &&
  (polyTrimI (polyScaleI (w.M : Int) F) ==
    polyTrimI (polyAddI
      (polyMulI (polyAddI (polyMulI w.A w.A) (polyMulI w.B w.B)) (polyOfNat w.N))
      (polyOfNat w.R)))

theorem checkSosI_sound (F : List Int) (w : SosWitnessI) (hchk : checkSosI F w = true) :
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

structure CeCertI where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int
  wP : SosWitnessI
  wQR : SosWitnessI
  wQL : SosWitnessI

def checkCeCertI (c : CeCertI) (gNum gDen : Nat) : Bool :=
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

/-- **Master Soundness Theorem**: any pure-integer Cohn–Elkies certificate passing `checkCeCertI`
yields a formal upper-triangular Hermite constant bound `γ_d ≤ gNum / gDen`. -/
theorem checkCeCertI_sound (c : CeCertI) (gNum gDen : Nat)
    (hchk : checkCeCertI c gNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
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
      let coeffs : Fin c.a.length → ℝ := fun i =>
        ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
      let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
      have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
      have hP_eq : ∀ u : ℝ,
          ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
            polyEvalR P u := fun u => by
        rw [polyEvalR_buildLaguerreComb hd false c.a u]
        refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
      have hQ_eq : ∀ u : ℝ,
          ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
            polyEvalR Q u := fun u => by
        rw [polyEvalR_buildLaguerreComb hd true c.a u]
        refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
      have hP0_val : polyEvalR P 0 = (P0 : ℝ) := polyEvalR_zero P
      have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := polyEvalR_zero Q
      have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
      have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
      have hP_le : ∀ u : ℝ, u0 ≤ u →
          ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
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
          field_simp [hdenR, hscPR.ne']
          ring
        rw [hu_eq] at hsos
        have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (P.length - 1) :=
          pow_pos (by exact_mod_cast hu0D) _
        have hneg : 0 ≤ -(polyEvalR P u) := by
          have : 0 ≤ (c.u0Den : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
            simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
          exact nonneg_of_mul_nonneg_right this hdenPow
        linarith
      have hQ_ge : ∀ u : ℝ, 0 ≤ u →
          0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
            laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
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
            field_simp [hdenR, hscQR.ne']
            ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (Q.length - 1) :=
            pow_pos (by exact_mod_cast hu0D) _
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
            dsimp only [t]
            field_simp [hsub]
            ring
          rw [hu_eq] at hsos
          have hfac_pos : (0 : ℝ) < ((c.u0Den : ℝ) * (1 + t)) ^ (Q.length - 1) :=
            pow_pos (mul_pos (by exact_mod_cast hu0D) (by linarith)) _
          exact nonneg_of_mul_nonneg_right hsos hfac_pos
      have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
      obtain ⟨v, hv_ne, hv_le⟩ := cohn_elkies_upperTriangular hd R hR_upper' hdiag coeffs hu0_pos
        (by rw [hP_eq, hP0_val]; exact hP0R)
        (by rw [hQ_eq, hQ0_val]; exact hQ0R)
        hP_le hQ_ge
      rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
      -- Convert `primalSq R v 0` to `∑ i, (∑ j ∈ Ici i, R i j * v j)^2`
      have hprimal_eq : primalSq R v 0 =
          ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
        unfold primalSq
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Pi.zero_apply, add_zero]
        exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
          have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
          rw [hR_upper' i j hij, zero_mul]).symm
      -- Certify `(u0 / (2π)) * (P0 / Q0)^(2/d) ≤ gNum / gDen` from `hboundNat`
      have hconst_le : (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
          (gNum : ℝ) / (gDen : ℝ) := by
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
      have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
        apply Real.rpow_nonneg
        exact Finset.prod_nonneg fun _ _ => sq_nonneg _
      refine ⟨v, hv_ne, ?_⟩
      rw [← hprimal_eq]
      exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
    · simp at hchk
  · simp at hchk

#print axioms checkCeCertI_sound

end HermiteSVP.Bkz.CohnElkiesCertFast
