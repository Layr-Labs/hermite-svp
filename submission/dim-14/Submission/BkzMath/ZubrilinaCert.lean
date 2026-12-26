import Submission.BkzMath.Zubrilina
import Submission.BkzMath.CohnElkiesCert
import Submission.BkzMath.CohnElkiesFast

/-!
# Pure-Integer Sum-of-Squares Certificate Verifier for Zubrilina (2026)

This module extends `CohnElkiesCert` with a pure-`Int`/`Nat` executable certificate checker
`checkZubCertI` (zero `Rat`, zero `Nat.gcd` reduction inside `decide`) and proves its master
soundness theorem `checkZubCertI_sound` against `Zubrilina.zubrilina_upperTriangular`.

The verifier certifies:
1. Partition points `1 = E_0 < ⋯ < E_J = 2 < ⋯ < E_M < 4` with `d * (1 - 2 / E_M)² < 1`,
   where `E_k = eNums[k] / eDen` and `τ_k = τ_0 * E_k = (tau0Num * eNums[k]) / (tau0Den * eDen)`.
2. Tail nonpositivity `-P(τ_M + scP * y) ≥ 0` on `y ≥ 0`.
3. Dual nonnegativity `Q(τ_M + scQ * y) ≥ 0` on `y ≥ 0` and `Q(τ_M * t / (1 + t)) ≥ 0` on `t ≥ 0`.
4. Per-bin Taylor polynomial upper bounds `H_b(t) ≥ 0` on `t ∈ [τ_b, τ_{b+1}]` via the exact
   integer interval Möbius transform `polyMobiusIntervalI`, together with split truncated
   exponential lower bounds `exp(τ_b / (2m))^m` proving `P(t) e^{-t/2} ≤ g_b = rNums[b] / rDen`.
5. Pure-`Nat` class-counting caps `bCaps`, `aCaps`, and coset budget `kappaNum / rDen`.
6. Final cross-multiplied Hermite bound `γ_d ≤ gNum / gDen`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ZubrilinaCert

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.Zubrilina

/-! ## Section 1: Pure-Integer Interval Möbius Transform -/

/-- Computes `(F, (den * (1 + y))^N)` where `N = P.length - 1` and
`F(y) = (den * (1 + y))^N * P((loNum + hiNum * y) / (den * (1 + y)))` in `O(N²)` integer ops. -/
def polyMobiusIntervalPair (loNum hiNum den : Nat) : List Int → List Int × List Int
  | [] => ([], [1])
  | [c] => ([c], [1])
  | c :: c' :: rest =>
    let (q, denPow) := polyMobiusIntervalPair loNum hiNum den (c' :: rest)
    let denPow' := polyMulI [(den : Int), (den : Int)] denPow
    (polyAddI (polyScaleI c denPow') (polyMulI [(loNum : Int), (hiNum : Int)] q), denPow')

/-- Exact integer interval Möbius transform:
`F(y) = (den * (1 + y))^N * P((loNum + hiNum * y) / (den * (1 + y)))` where `N = P.length - 1`. -/
def polyMobiusIntervalI (P : List Int) (loNum hiNum den : Nat) : List Int :=
  (polyMobiusIntervalPair loNum hiNum den P).1

private theorem polyEvalR_mobiusIntervalPair (loNum hiNum den : Nat) (hden : 0 < den)
    {y : ℝ} (hy : 0 ≤ y) :
    ∀ P : List Int,
      let res := polyMobiusIntervalPair loNum hiNum den P
      polyEvalR res.2 y = ((den : ℝ) * (1 + y)) ^ (P.length - 1) ∧
      polyEvalR res.1 y =
        ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
          polyEvalR P (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))
  | [] => by
      simp [polyMobiusIntervalPair, polyEvalR]
  | [c] => by
      simp [polyMobiusIntervalPair, polyEvalR]
  | c :: c' :: rest => by
      have ih := polyEvalR_mobiusIntervalPair loNum hiNum den hden hy (c' :: rest)
      rcases ih with ⟨hdp, hq⟩
      have hden_pos : (0 : ℝ) < (den : ℝ) * (1 + y) :=
        mul_pos (by exact_mod_cast hden) (by linarith)
      simp only [polyMobiusIntervalPair, polyEvalR_mul, polyEvalR_add, polyEvalR_scale,
        List.length_cons, Nat.add_sub_cancel] at hdp hq ⊢
      have hlin_den : polyEvalR [(den : Int), (den : Int)] y = (den : ℝ) * (1 + y) := by
        simp only [polyEvalR, Int.cast_natCast, mul_zero, add_zero]; ring
      have hlin_num : polyEvalR [(loNum : Int), (hiNum : Int)] y = (loNum : ℝ) + (hiNum : ℝ) * y := by
        simp only [polyEvalR, Int.cast_natCast, mul_zero, add_zero]; ring
      constructor
      · rw [hdp, hlin_den, mul_comm, pow_succ]
      · rw [hdp, hq, hlin_den, hlin_num]
        have hmul_div :
            ((loNum : ℝ) + (hiNum : ℝ) * y) * (((den : ℝ) * (1 + y)) ^ rest.length *
              polyEvalR (c' :: rest) (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))) =
            ((den : ℝ) * (1 + y)) ^ (rest.length + 1) *
              (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)) *
                polyEvalR (c' :: rest) (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))) := by
          rw [pow_succ]
          field_simp [hden_pos.ne']
        rw [hmul_div, pow_succ]
        conv_rhs => rw [polyEvalR]
        ring

theorem polyEvalR_mobiusIntervalI (P : List Int) (loNum hiNum den : Nat) (hden : 0 < den)
    {y : ℝ} (hy : 0 ≤ y) :
    polyEvalR (polyMobiusIntervalI P loNum hiNum den) y =
      ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
        polyEvalR P (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y))) :=
  (polyEvalR_mobiusIntervalPair loNum hiNum den hden hy P).2

/-- Homogenizes `P` by denominator `den`: `polyEvalR (polyHomogDen P den) w = den^(P.length - 1) * polyEvalR P (w / den)`. -/
def polyHomogDenGo (den : Nat) : List Int → List Int × Nat
  | [] => ([], 1)
  | [c] => ([c], 1)
  | c :: c' :: rest =>
    let (qs, pow) := polyHomogDenGo den (c' :: rest)
    let pow' := pow * den
    (c * (pow' : Int) :: qs, pow')

def polyHomogDen (P : List Int) (den : Nat) : List Int :=
  (polyHomogDenGo den P).1

private theorem polyHomogDenGo_spec (den : Nat) (hden : 0 < den) (w : ℝ) :
    ∀ P : List Int,
      let res := polyHomogDenGo den P
      res.1.length = P.length ∧
      res.2 = den ^ (P.length - 1) ∧
      polyEvalR res.1 w = (den : ℝ) ^ (P.length - 1) * polyEvalR P (w / (den : ℝ))
  | [] => by simp [polyHomogDenGo, polyEvalR]
  | [c] => by simp [polyHomogDenGo, polyEvalR]
  | c :: c' :: rest => by
      have ih := polyHomogDenGo_spec den hden w (c' :: rest)
      rcases ih with ⟨hlen, hpow, hev⟩
      have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      simp only [polyHomogDenGo, List.length_cons, Nat.add_sub_cancel] at hlen hpow hev ⊢
      refine ⟨by omega, by rw [hpow, pow_succ], ?_⟩
      simp only [polyEvalR, Int.cast_mul, Int.cast_natCast, hpow, hev]
      push_cast
      rw [pow_succ]
      field_simp [hdenR]

private theorem polyShiftScaleNatGo_length (u0Num u0Den sc : Nat) :
    ∀ (P : List Int) (r scPow : Nat), (polyShiftScaleNatGo u0Num u0Den sc r scPow P).length = P.length
  | [], _, _ => rfl
  | _ :: cs, r, scPow => by simp [polyShiftScaleNatGo, polyShiftScaleNatGo_length u0Num u0Den sc cs]

/-- Pure-`Nat` `O(N²)` exact integer interval Möbius transform:
`F(y) = (den * (1 + y))^N * P((lo + hi * y) / (den * (1 + y)))` for `lo ≤ hi`, `N = P.length - 1`. -/
def polyMobiusIntervalNat (P : List Int) (lo hi den : Nat) : List Int :=
  polyMobiusNat (polyShiftScaleNat (polyHomogDen P den) lo 1 1) (hi - lo) 1

theorem polyEvalR_mobiusIntervalNat (P : List Int) (lo hi den : Nat)
    (hden : 0 < den) (hlo : lo ≤ hi) {y : ℝ} (hy : 0 ≤ y) :
    polyEvalR (polyMobiusIntervalNat P lo hi den) y =
      ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
        polyEvalR P (((lo : ℝ) + (hi : ℝ) * y) / ((den : ℝ) * (1 + y))) := by
  unfold polyMobiusIntervalNat
  set H := polyHomogDen P den
  set S := polyShiftScaleNat H lo 1 1
  have hH := polyHomogDenGo_spec den hden ((lo : ℝ) + (((hi - lo : Nat) : ℝ) * y) / (1 + y)) P
  have hH_len : H.length = P.length := hH.1
  have hS_len : S.length = P.length := by
    dsimp only [S, polyShiftScaleNat]
    rw [polyShiftScaleNatGo_length, hH_len]
  rw [polyEvalR_mobiusNat S (hi - lo) 1 Nat.one_pos hy, hS_len,
      polyEvalR_shiftScaleNat H lo 1 1 Nat.one_pos, hH_len]
  simp only [Nat.cast_one, one_mul, one_pow, div_one]
  dsimp only [H, polyHomogDen]
  rw [hH.2.2]
  have h1y : (1 : ℝ) + y ≠ 0 := by linarith
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hsub : ((hi - lo : Nat) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo
  have harg2 :
      ((lo : ℝ) + (((hi - lo : Nat) : ℝ) * y) / (1 + y)) / (den : ℝ) =
        ((lo : ℝ) + (hi : ℝ) * y) / ((den : ℝ) * (1 + y)) := by
    rw [hsub]
    field_simp [h1y, hdenR]
    ring
  rw [harg2, mul_pow]
  ring

private theorem continuous_polyEvalR (p : List Int) : Continuous (polyEvalR p) := by
  induction p with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons a as ih =>
    change Continuous (fun x : ℝ => (a : ℝ) + x * polyEvalR as x)
    exact continuous_const.add (continuous_id.mul ih)

/-! ## Section 2: Pure-`Nat` Truncated Exponential Series (Zero `Rat`, Zero `gcd`) -/

def expSeriesGo (xNum xDen : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, num, den => (num, den)
  | rem + 1, t, xPow, num, den =>
    let xPow' := xPow * xNum
    let fac := t * xDen
    expSeriesGo xNum xDen rem (t + 1) xPow' (num * fac + xPow') (den * fac)

/-- Pure-`Nat` partial sum `(N, D)` with `N / D = ∑_{t=0}^{K-1} (xNum / xDen)^t / t!`
and `D = (K - 1)! * xDen^(K - 1)` for `K ≥ 1` (zero `Nat.gcd`). -/
def expSeriesNumDen (xNum xDen K : Nat) : Nat × Nat :=
  match K with
  | 0 => (0, 1)
  | K' + 1 => expSeriesGo xNum xDen K' 1 1 1 1

private theorem expSeriesGo_spec (xNum xDen : Nat) (hxDen : 0 < xDen) :
    ∀ (rem t xPow num den : Nat),
      1 ≤ t →
      xPow = xNum ^ (t - 1) →
      den = (t - 1).factorial * xDen ^ (t - 1) →
      let res := expSeriesGo xNum xDen rem t xPow num den
      0 < res.2 ∧
      (res.1 : ℝ) / (res.2 : ℝ) =
        (num : ℝ) / (den : ℝ) +
          ∑ j ∈ Finset.range rem,
            ((xNum : ℝ) / (xDen : ℝ)) ^ (t + j) / ((t + j).factorial : ℝ)
  | 0, t, xPow, num, den, _, _, hden => by
      refine ⟨?_, ?_⟩
      · simp only [expSeriesGo]; rw [hden]
        exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hxDen)
      · simp [expSeriesGo]
  | rem + 1, t, xPow, num, den, ht, hxPow, hden => by
      simp only [expSeriesGo]
      have hxPow' : xPow * xNum = xNum ^ (t + 1 - 1) := by
        rw [hxPow, Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel ht]
      have hden' : den * (t * xDen) = (t + 1 - 1).factorial * xDen ^ (t + 1 - 1) := by
        rw [hden, Nat.add_sub_cancel]
        have hfac : t * (t - 1).factorial = t.factorial := by
          cases t with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        have hpow : xDen ^ (t - 1) * xDen = xDen ^ t := by
          rw [← pow_succ, Nat.sub_add_cancel ht]
        calc
          (t - 1).factorial * xDen ^ (t - 1) * (t * xDen)
              = (t * (t - 1).factorial) * (xDen ^ (t - 1) * xDen) := by ring
          _ = t.factorial * xDen ^ t := by rw [hfac, hpow]
      have ih := expSeriesGo_spec xNum xDen hxDen rem (t + 1) (xPow * xNum)
        (num * (t * xDen) + xPow * xNum) (den * (t * xDen)) (by omega) hxPow' hden'
      refine ⟨ih.1, ?_⟩
      rw [ih.2, Finset.sum_range_succ']
      have hden_pos : 0 < den := by
        rw [hden]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hxDen)
      have hfac_pos : 0 < t * xDen := Nat.mul_pos (by omega) hxDen
      have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hfacR : ((t * xDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      have hstep :
          ((num * (t * xDen) + xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) =
            (num : ℝ) / (den : ℝ) + ((xNum : ℝ) / (xDen : ℝ)) ^ t / (t.factorial : ℝ) := by
        have h1 :
            ((num * (t * xDen) + xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) =
              (num : ℝ) / (den : ℝ) + ((xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) := by
          push_cast
          field_simp [hdenR, hfacR]
        rw [h1]
        congr 1
        rw [hxPow', hden', Nat.add_sub_cancel]
        have hxDenR : (xDen : ℝ) ≠ 0 := by exact_mod_cast hxDen.ne'
        have htfacR : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero t)
        push_cast
        rw [div_pow]
        field_simp [pow_ne_zero t hxDenR, htfacR]
      rw [hstep]
      have hsum :
          ∑ j ∈ Finset.range rem, ((xNum : ℝ) / (xDen : ℝ)) ^ (t + 1 + j) / ((t + 1 + j).factorial : ℝ) =
            ∑ j ∈ Finset.range rem, ((xNum : ℝ) / (xDen : ℝ)) ^ (t + (j + 1)) / ((t + (j + 1)).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => by
          have : t + 1 + j = t + (j + 1) := by omega
          rw [this]
      rw [hsum, Nat.add_zero]
      ring

private theorem expSeriesNumDen_le_exp (xNum xDen K : Nat) (hxDen : 0 < xDen) (hK : 0 < K) :
    let res := expSeriesNumDen xNum xDen K
    0 < res.2 ∧ (res.1 : ℝ) / (res.2 : ℝ) ≤ Real.exp ((xNum : ℝ) / (xDen : ℝ)) := by
  cases K with
  | zero => omega
  | succ K' =>
    have h := expSeriesGo_spec xNum xDen hxDen K' 1 1 1 1 le_rfl (by simp) (by simp)
    refine ⟨h.1, ?_⟩
    dsimp only [expSeriesNumDen]
    rw [h.2]
    have hsum :
        (1 : ℝ) / (1 : ℝ) +
          ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (1 + j) / ((1 + j).factorial : ℝ) =
        ∑ t ∈ Finset.range (K' + 1), ((xNum : ℝ) / (xDen : ℝ)) ^ t / (t.factorial : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hsh :
          ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (1 + j) / ((1 + j).factorial : ℝ) =
            ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
      rw [hsh]; ring
    simp only [Nat.cast_one]
    rw [hsum]
    exact Real.sum_le_exp_of_nonneg (by positivity) (K' + 1)

/-! ## Section 3: Pure-`Nat` List, Range, and Class-Counting Checkers -/

def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => f i && allRangeAux f rem (i + 1)

def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

private theorem allRangeAux_true (f : Nat → Bool) :
    ∀ (rem start : Nat), allRangeAux f rem start = true →
      ∀ i : Nat, start ≤ i → i < start + rem → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, start, h, i, h1, h2 => by
      simp only [allRangeAux, Bool.and_eq_true] at h
      by_cases hi : i = start
      · subst hi; exact h.1
      · exact allRangeAux_true f rem (start + 1) h.2 i (by omega) (by omega)

private theorem allRange_true {n : Nat} {f : Nat → Bool} (h : allRange n f = true) :
    ∀ i : Nat, i < n → f i = true :=
  fun i hi => allRangeAux_true f n 0 h i (Nat.zero_le i) (by omega)

def sumRangeAux (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => sumRangeAux f rem (i + 1) (acc + f i)

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  sumRangeAux f n 0 0

private theorem sumRangeAux_eq (f : Nat → Nat) :
    ∀ (rem start acc : Nat),
      sumRangeAux f rem start acc = acc + ∑ j ∈ Finset.range rem, f (start + j)
  | 0, _, acc => by simp [sumRangeAux]
  | rem + 1, start, acc => by
      simp only [sumRangeAux]
      rw [sumRangeAux_eq f rem (start + 1) (acc + f start), Finset.sum_range_succ']
      have hsh : ∑ j ∈ Finset.range rem, f (start + 1 + j) =
          ∑ j ∈ Finset.range rem, f (start + (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hsh, Nat.add_zero]
      omega

private theorem sumRange_eq (n : Nat) (f : Nat → Nat) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumRange
  rw [sumRangeAux_eq]
  simp

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyInc (y :: rest)

private theorem isStrictlyInc_step :
    ∀ (l : List Nat), isStrictlyInc l = true →
      ∀ i : Nat, i + 1 < l.length → l.getD i 0 < l.getD (i + 1) 0
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | x :: y :: rest, h, 0, _ => by
      simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | x :: y :: rest, h, i + 1, hi => by
      simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact isStrictlyInc_step (y :: rest) h.2 i (by simp only [List.length_cons] at hi ⊢; omega)

def isAntitoneList : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (y ≤ x) && isAntitoneList (y :: rest)

private theorem isAntitoneList_step :
    ∀ (l : List Nat), isAntitoneList l = true →
      ∀ i : Nat, i + 1 < l.length → l.getD (i + 1) 0 ≤ l.getD i 0
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | x :: y :: rest, h, 0, _ => by
      simp only [isAntitoneList, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | x :: y :: rest, h, i + 1, hi => by
      simp only [isAntitoneList, Bool.and_eq_true, decide_eq_true_eq] at h
      exact isAntitoneList_step (y :: rest) h.2 i (by simp only [List.length_cons] at hi ⊢; omega)

private theorem isAntitoneList_le {l : List Nat} (h : isAntitoneList l = true) :
    ∀ {i j : Nat}, i ≤ j → j < l.length → l.getD j 0 ≤ l.getD i 0 := by
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (isAntitoneList_step l h m hj).trans (ih (by omega))

/-- Pure-`Nat` check certifying `zubB d (sNum / eDen) ≤ bCap`. -/
def checkBCap (d eDen sNum bCap : Nat) : Bool :=
  decide (2 * eDen ≤ sNum) &&
  let cN := sNum - 2 * eDen
  let cN2 := cN * cN
  let cD2 := sNum * sNum
  decide (d * cN2 < cD2) &&
  decide (d * (cD2 - cN2) < (bCap + 1) * (cD2 - d * cN2))

private theorem checkBCap_sound {d eDen sNum bCap : Nat}
    (hd : 1 ≤ d) (heDen : 0 < eDen) (hs : 2 * eDen < sNum)
    (hchk : checkBCap d eDen sNum bCap = true) :
    zubB d ((sNum : ℝ) / (eDen : ℝ)) ≤ bCap := by
  simp only [checkBCap, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, hwelchN, hcapN⟩
  set cN : Nat := sNum - 2 * eDen
  have hcN_le : cN ≤ sNum := Nat.sub_le sNum (2 * eDen)
  have hcN2_le : cN * cN ≤ sNum * sNum := Nat.mul_le_mul hcN_le hcN_le
  have hsPos : (0 : ℝ) < (sNum : ℝ) := by exact_mod_cast (by omega : 0 < sNum)
  have hePos : (0 : ℝ) < (eDen : ℝ) := by exact_mod_cast heDen
  have hc_eq : zubC ((sNum : ℝ) / (eDen : ℝ)) = (cN : ℝ) / (sNum : ℝ) := by
    dsimp only [zubC]
    have hcNR : (cN : ℝ) = (sNum : ℝ) - 2 * (eDen : ℝ) := by
      dsimp only [cN]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcNR]
    field_simp [hsPos.ne', hePos.ne']
  have hdenN_pos : 0 < sNum * sNum - d * (cN * cN) := by omega
  have hdenR : ((sNum * sNum - d * (cN * cN) : Nat) : ℝ) =
      (sNum : ℝ) ^ 2 - (d : ℝ) * (cN : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.le_of_lt hwelchN)]; push_cast; ring
  have hnumR : ((sNum * sNum - cN * cN : Nat) : ℝ) = (sNum : ℝ) ^ 2 - (cN : ℝ) ^ 2 := by
    rw [Nat.cast_sub hcN2_le]; push_cast; ring
  have hdenR_pos : 0 < (sNum : ℝ) ^ 2 - (d : ℝ) * (cN : ℝ) ^ 2 := by
    rw [← hdenR]; exact_mod_cast hdenN_pos
  have hnumR_nn : 0 ≤ (sNum : ℝ) ^ 2 - (cN : ℝ) ^ 2 := by
    rw [← hnumR]; exact Nat.cast_nonneg _
  have hval_eq :
      (d : ℝ) * (1 - (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
          (1 - (d : ℝ) * (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) =
        (d : ℝ) * ((sNum : ℝ) ^ 2 - (cN : ℝ) ^ 2) /
          ((sNum : ℝ) ^ 2 - (d : ℝ) * (cN : ℝ) ^ 2) := by
    rw [hc_eq, div_pow]
    have hs2 : (sNum : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hsPos.ne'
    have h1 : 1 - (cN : ℝ) ^ 2 / (sNum : ℝ) ^ 2 = ((sNum : ℝ) ^ 2 - (cN : ℝ) ^ 2) / (sNum : ℝ) ^ 2 := by
      field_simp [hs2]
    have h2 : 1 - (d : ℝ) * ((cN : ℝ) ^ 2 / (sNum : ℝ) ^ 2) =
        ((sNum : ℝ) ^ 2 - (d : ℝ) * (cN : ℝ) ^ 2) / (sNum : ℝ) ^ 2 := by
      field_simp [hs2]
    rw [h1, h2]
    field_simp [hs2, hdenR_pos.ne']
  have hcapR : (d : ℝ) * ((sNum : ℝ) ^ 2 - (cN : ℝ) ^ 2) <
      ((bCap + 1 : Nat) : ℝ) * ((sNum : ℝ) ^ 2 - (d : ℝ) * (cN : ℝ) ^ 2) := by
    have hcast : ((d * (sNum * sNum - cN * cN) : Nat) : ℝ) <
        (((bCap + 1) * (sNum * sNum - d * (cN * cN)) : Nat) : ℝ) := by
      exact_mod_cast hcapN
    simp only [Nat.cast_mul, hnumR, hdenR] at hcast
    exact hcast
  have hlt :
      (d : ℝ) * (1 - (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
          (1 - (d : ℝ) * (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) < ((bCap + 1 : Nat) : ℝ) := by
    rw [hval_eq, div_lt_iff₀ hdenR_pos]
    exact hcapR
  have hnn : 0 ≤ (d : ℝ) * (1 - (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
      (1 - (d : ℝ) * (zubC ((sNum : ℝ) / (eDen : ℝ))) ^ 2) := by
    rw [hval_eq]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) hnumR_nn) hdenR_pos.le
  have hfl : zubB d ((sNum : ℝ) / (eDen : ℝ)) < bCap + 1 := (Nat.floor_lt hnn).mpr hlt
  omega

/-- Pure-`Nat` check certifying `zubA d (aNum / eDen) (sNum / eDen) ≤ aCap` given `zubB ≤ bCap`. -/
def checkACap (d eDen aNum sNum bCap aCap : Nat) : Bool :=
  if aNum + sNum ≤ 4 * eDen then true
  else if bCap - 1 ≤ aCap then true
  else
    let diff := aNum + sNum - 4 * eDen
    let pNum := 4 * aNum * (sNum - 2 * eDen) + diff * diff
    let lhs4 := 4 * aNum * sNum
    if diff * diff < lhs4 then
      let pDen := lhs4 - diff * diff
      let pNum2 := pNum * pNum
      let pDen2 := pDen * pDen
      decide ((d - 1) * pNum2 < pDen2) &&
      decide ((d - 1) * (pDen2 - pNum2) < (aCap + 1) * (pDen2 - (d - 1) * pNum2))
    else false

private theorem checkACap_sound {d eDen aNum sNum bCap aCap : Nat}
    (hd : 2 ≤ d) (heDen : 0 < eDen) (ha : 0 < aNum) (hs : 2 * eDen < sNum)
    (hb : zubB d ((sNum : ℝ) / (eDen : ℝ)) ≤ bCap)
    (hchk : checkACap d eDen aNum sNum bCap aCap = true) :
    zubA d ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ)) ≤ aCap := by
  have hePos : (0 : ℝ) < (eDen : ℝ) := by exact_mod_cast heDen
  have haPos : (0 : ℝ) < (aNum : ℝ) := by exact_mod_cast ha
  have hsPos : (0 : ℝ) < (sNum : ℝ) := by exact_mod_cast (by omega : 0 < sNum)
  unfold checkACap at hchk
  split at hchk
  · rename_i hAS4
    have hAS4R : (aNum : ℝ) / (eDen : ℝ) + (sNum : ℝ) / (eDen : ℝ) ≤ 4 := by
      rw [← add_div, div_le_iff₀ hePos]
      have : ((aNum + sNum : Nat) : ℝ) ≤ ((4 * eDen : Nat) : ℝ) := by exact_mod_cast hAS4
      push_cast at this; linarith
    unfold zubA
    simp only [hAS4R, ↓reduceIte]
    exact Nat.zero_le aCap
  · rename_i hAS4_not
    have hAS4_gt : 4 * eDen < aNum + sNum := Nat.lt_of_not_ge hAS4_not
    have hAS4R_not : ¬ ((aNum : ℝ) / (eDen : ℝ) + (sNum : ℝ) / (eDen : ℝ) ≤ 4) := by
      push Not
      rw [← add_div, lt_div_iff₀ hePos]
      have : ((4 * eDen : Nat) : ℝ) < ((aNum + sNum : Nat) : ℝ) := by exact_mod_cast hAS4_gt
      push_cast at this; linarith
    split at hchk
    · rename_i hbm1
      have hleB : zubA d ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ)) ≤
          zubB d ((sNum : ℝ) / (eDen : ℝ)) - 1 := by
        unfold zubA
        simp only [hAS4R_not, ↓reduceIte]
        split_ifs
        · exact Nat.min_le_left _ _
        · exact le_rfl
      exact hleB.trans ((Nat.sub_le_sub_right hb 1).trans hbm1)
    · dsimp only at hchk
      split at hchk
      · rename_i hdiff_lt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hwelchN, hcapN⟩
        set diff : Nat := aNum + sNum - 4 * eDen
        set pNum : Nat := 4 * aNum * (sNum - 2 * eDen) + diff * diff
        set pDen : Nat := 4 * aNum * sNum - diff * diff
        have hpDen_pos : 0 < pDen := by dsimp [pDen]; omega
        have hpDenR : (pDen : ℝ) = 4 * (aNum : ℝ) * (sNum : ℝ) - (diff : ℝ) ^ 2 := by
          dsimp only [pDen]; rw [Nat.cast_sub (Nat.le_of_lt hdiff_lt)]; push_cast; ring
        have hdiffR : (diff : ℝ) = (aNum : ℝ) + (sNum : ℝ) - 4 * (eDen : ℝ) := by
          dsimp only [diff]; rw [Nat.cast_sub (Nat.le_of_lt hAS4_gt)]; push_cast; ring
        have hpNumR : (pNum : ℝ) = 4 * (aNum : ℝ) * ((sNum : ℝ) - 2 * (eDen : ℝ)) + (diff : ℝ) ^ 2 := by
          dsimp only [pNum]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 * eDen ≤ sNum)]
          push_cast; ring
        have hcp_eq : zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ)) =
            (pNum : ℝ) / (pDen : ℝ) := by
          have hC : zubC ((sNum : ℝ) / (eDen : ℝ)) = ((sNum : ℝ) - 2 * (eDen : ℝ)) / (sNum : ℝ) := by
            dsimp only [zubC]; field_simp [hsPos.ne', hePos.ne']
          have hCa : zubCaSq ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ)) =
              (diff : ℝ) ^ 2 / (4 * (aNum : ℝ) * (sNum : ℝ)) := by
            dsimp only [zubCaSq]
            have h1 : (aNum : ℝ) / (eDen : ℝ) + (sNum : ℝ) / (eDen : ℝ) - 4 =
                (diff : ℝ) / (eDen : ℝ) := by
              rw [hdiffR]; field_simp [hePos.ne']
            rw [h1, div_pow]
            field_simp [hePos.ne', haPos.ne', hsPos.ne']
          dsimp only [zubCp]
          rw [hC, hCa, hpNumR, hpDenR]
          have h4as : (4 : ℝ) * (aNum : ℝ) * (sNum : ℝ) ≠ 0 := by positivity
          have hpDen_ne : (4 : ℝ) * (aNum : ℝ) * (sNum : ℝ) - (diff : ℝ) ^ 2 ≠ 0 := by
            rw [← hpDenR]; exact_mod_cast hpDen_pos.ne'
          field_simp [hsPos.ne', h4as, hpDen_ne]
        have hd1R : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hpNum2_le : pNum * pNum ≤ pDen * pDen := by
          have : 1 * (pNum * pNum) ≤ (d - 1) * (pNum * pNum) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hdenN_pos : 0 < pDen * pDen - (d - 1) * (pNum * pNum) := by omega
        have hdenR : ((pDen * pDen - (d - 1) * (pNum * pNum) : Nat) : ℝ) =
            (pDen : ℝ) ^ 2 - ((d : ℝ) - 1) * (pNum : ℝ) ^ 2 := by
          rw [Nat.cast_sub (Nat.le_of_lt hwelchN)]; push_cast; rw [hd1R]; ring
        have hnumR : ((pDen * pDen - pNum * pNum : Nat) : ℝ) = (pDen : ℝ) ^ 2 - (pNum : ℝ) ^ 2 := by
          rw [Nat.cast_sub hpNum2_le]; push_cast; ring
        have hdenR_pos : 0 < (pDen : ℝ) ^ 2 - ((d : ℝ) - 1) * (pNum : ℝ) ^ 2 := by
          rw [← hdenR]; exact_mod_cast hdenN_pos
        have hnumR_nn : 0 ≤ (pDen : ℝ) ^ 2 - (pNum : ℝ) ^ 2 := by
          rw [← hnumR]; exact Nat.cast_nonneg _
        have hcp_lt1 : ((d : ℝ) - 1) *
            (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2 < 1 := by
          rw [hcp_eq, div_pow]
          have hpDen2 : (0 : ℝ) < (pDen : ℝ) ^ 2 := pow_pos (by exact_mod_cast hpDen_pos) 2
          rw [mul_div_assoc', div_lt_one hpDen2]
          linarith
        have hval_eq :
            ((d : ℝ) - 1) * (1 - (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
                (1 - ((d : ℝ) - 1) * (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) =
              ((d : ℝ) - 1) * ((pDen : ℝ) ^ 2 - (pNum : ℝ) ^ 2) /
                ((pDen : ℝ) ^ 2 - ((d : ℝ) - 1) * (pNum : ℝ) ^ 2) := by
          rw [hcp_eq, div_pow]
          have hpDen2 : (pDen : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hpDen_pos.ne')
          have h1 : 1 - (pNum : ℝ) ^ 2 / (pDen : ℝ) ^ 2 =
              ((pDen : ℝ) ^ 2 - (pNum : ℝ) ^ 2) / (pDen : ℝ) ^ 2 := by field_simp [hpDen2]
          have h2 : 1 - ((d : ℝ) - 1) * ((pNum : ℝ) ^ 2 / (pDen : ℝ) ^ 2) =
              ((pDen : ℝ) ^ 2 - ((d : ℝ) - 1) * (pNum : ℝ) ^ 2) / (pDen : ℝ) ^ 2 := by
            field_simp [hpDen2]
          rw [h1, h2]
          field_simp [hpDen2, hdenR_pos.ne']
        have hcapR : ((d : ℝ) - 1) * ((pDen : ℝ) ^ 2 - (pNum : ℝ) ^ 2) <
            ((aCap + 1 : Nat) : ℝ) * ((pDen : ℝ) ^ 2 - ((d : ℝ) - 1) * (pNum : ℝ) ^ 2) := by
          have hcast : (((d - 1) * (pDen * pDen - pNum * pNum) : Nat) : ℝ) <
              (((aCap + 1) * (pDen * pDen - (d - 1) * (pNum * pNum)) : Nat) : ℝ) := by
            exact_mod_cast hcapN
          simp only [Nat.cast_mul, hd1R, hnumR, hdenR] at hcast
          exact hcast
        have hlt :
            ((d : ℝ) - 1) * (1 - (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
                (1 - ((d : ℝ) - 1) * (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) <
              ((aCap + 1 : Nat) : ℝ) := by
          rw [hval_eq, div_lt_iff₀ hdenR_pos]
          exact hcapR
        have hnn : 0 ≤ ((d : ℝ) - 1) *
            (1 - (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
            (1 - ((d : ℝ) - 1) * (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) := by
          rw [hval_eq]
          have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by rw [← hd1R]; exact Nat.cast_nonneg _
          exact div_nonneg (mul_nonneg hd1_nn hnumR_nn) hdenR_pos.le
        have hfl :
            Nat.floor (((d : ℝ) - 1) *
              (1 - (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2) /
              (1 - ((d : ℝ) - 1) * (zubCp ((aNum : ℝ) / (eDen : ℝ)) ((sNum : ℝ) / (eDen : ℝ))) ^ 2)) <
            aCap + 1 := (Nat.floor_lt hnn).mpr hlt
        unfold zubA
        simp only [hAS4R_not, hcp_lt1, ↓reduceIte]
        exact (Nat.min_le_right _ _).trans (by omega)
      · simp at hchk

/-! ## Section 4: `ZubCertI` Structure, Executable Checker, and Master Soundness Theorem -/

structure ZubCertI where
  d : Nat
  tau0Num : Nat
  tau0Den : Nat
  eDen : Nat
  eNums : List Nat         -- length M + 1, eNums[0] = eDen, strictly increasing, eNums[J] = 2 * eDen
  J : Nat                  -- 0 < J < M
  scP : Nat
  scQ : Nat
  a : List Int             -- Laguerre coefficients (same convention as CeCertI)
  gamDen : Nat             -- > 0
  gamNums : List Nat       -- length M (bin heights Γ_b = gamNums[b] / gamDen)
  rDen : Nat               -- > 0
  rNums : List Nat         -- length M (post-exp upper bounds g_b = rNums[b] / rDen, antitone for b ≥ J)
  expSplit : Nat           -- m ≥ 1 (checks exp(τ_b/(2m))^m via truncated Taylor series)
  expTerms : Nat           -- K ≥ 1 (number of Taylor terms ∑_{t=0}^{K-1} x^t / t!)
  bCaps : List Nat         -- length M - J (integer upper bounds on B(e_{b+1}))
  aCaps : List (List Nat)  -- J lists each of length M - J (integer upper bounds on A(e_{j+1}, e_{b+1}))
  kappaNum : Nat           -- numerator of κ = kappaNum / rDen
  wP : SosWitnessI         -- certifies -P(τ_M + scP * y) ≥ 0 on y ≥ 0
  wQR : SosWitnessI        -- certifies Q(τ_M + scQ * y) ≥ 0 on y ≥ 0
  wQL : SosWitnessI        -- certifies Q(τ_M * t / (1 + t)) ≥ 0 on t ≥ 0
  wBins : List SosWitnessI -- length M: certifies polyMobiusIntervalI H_b lo_b hi_b tDen ≥ 0 on y ≥ 0

/-- Exact integer bin upper-bound polynomial
`H_b(t) = 8 * tDen² * gamDen * (Γ_b * (1 + (t - τ_b)/2 + (t - τ_b)²/8) - P(t))`. -/
def binPolyI (P : List Int) (lo tDen gamNum gamDen : Nat) : List Int :=
  let tDen2 : Nat := tDen * tDen
  let q0 : Int :=
    ((8 * tDen2 : Nat) : Int) - ((4 * tDen * lo : Nat) : Int) + ((lo * lo : Nat) : Int)
  let q1 : Int := ((4 * tDen2 : Nat) : Int) - ((2 * tDen * lo : Nat) : Int)
  let q2 : Int := (tDen2 : Int)
  polyAddI
    (polyScaleI (gamNum : Int) [q0, q1, q2])
    (polyScaleI (-((8 * tDen2 * gamDen : Nat) : Int)) P)

/-- Pure-`Int`/`Nat` Zubrilina certificate verifier (`decide`-friendly, zero `Rat`/`gcd`). -/
def checkZubCertI (c : ZubCertI) (gNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (2 ≤ c.d) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.J) && decide (c.J < M) &&
     (c.eNums.length == M + 1) &&
     (c.rNums.length == M) &&
     (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) &&
     (c.aCaps.length == c.J) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.gamDen) && decide (0 < c.rDen) && decide (0 < gDen) &&
     decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) then
    let eM := c.eNums.getD M 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      let P := buildLaguerreComb c.d false c.a
      let Q := buildLaguerreComb c.d true c.a
      let P0 := P.headD 0
      let Q0 := Q.headD 0
      if decide (0 < P0) && decide (0 < Q0) then
        let tDen := c.tau0Den * c.eDen
        let tauMNum := c.tau0Num * eM
        let FP := polyScaleI (-1) (polyShiftScaleI P tauMNum tDen c.scP)
        let FQR := polyShiftScaleI Q tauMNum tDen c.scQ
        let FQL := polyMobiusLeftI Q tauMNum tDen
        let okBins := allRange M fun b =>
          let lo := c.tau0Num * c.eNums.getD b 0
          let hi := c.tau0Num * c.eNums.getD (b + 1) 0
          let gamNum := c.gamNums.getD b 0
          let rNum := c.rNums.getD b 0
          let Hb := binPolyI P lo tDen gamNum c.gamDen
          let Fb := polyMobiusIntervalI Hb lo hi tDen
          let w := c.wBins.getD b ⟨0, [], [], [], []⟩
          let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
          checkSosI Fb w &&
          decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)
        let tailLen := M - c.J
        let okBCaps := allRange tailLen fun idx =>
          checkBCap c.d c.eDen (c.eNums.getD (c.J + idx + 1) 0) (c.bCaps.getD idx 0)
        let okACaps := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          (row.length == tailLen) &&
          allRange tailLen fun idx =>
            checkACap c.d c.eDen (c.eNums.getD (j + 1) 0) (c.eNums.getD (c.J + idx + 1) 0)
              (c.bCaps.getD idx 0) (row.getD idx 0)
        let rDiff : Nat → Nat := fun b => c.rNums.getD b 0 - c.rNums.getD (b + 1) 0
        let kappaEmptyNum := sumRange tailLen fun idx =>
          rDiff (c.J + idx) * c.bCaps.getD idx 0
        let okKappaShort := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          let kj := c.rNums.getD j 0 + sumRange tailLen fun idx =>
            rDiff (c.J + idx) * row.getD idx 0
          decide (kj ≤ c.kappaNum)
        let pEff := P0.toNat * c.rDen + 2 * (2 ^ c.d - 1) * c.kappaNum
        let qEff := Q0.toNat * c.rDen
        checkSosI FP c.wP &&
        checkSosI FQR c.wQR &&
        checkSosI FQL c.wQL &&
        okBins &&
        okBCaps &&
        okACaps &&
        decide (kappaEmptyNum ≤ c.kappaNum) &&
        okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d)
      else false
    else false
  else false

private theorem pi_gt_zub : ((15707963 : ℝ) / 5000000) < Real.pi := by
  have h := Real.pi_gt_d20
  linarith

private theorem getD_drop (l : List Nat) (J k : Nat) :
    (l.drop J).getD k 0 = l.getD (J + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- All non-SOS shape, partition, counting-cap, coset-budget, and final density checks. -/
def checkZubMetaI (c : ZubCertI) (P0 Q0 : Int) (gNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (2 ≤ c.d) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.J) && decide (c.J < M) &&
     (c.eNums.length == M + 1) &&
     (c.rNums.length == M) &&
     (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) &&
     (c.aCaps.length == c.J) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.gamDen) && decide (0 < c.rDen) && decide (0 < gDen) &&
     decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) then
    let eM := c.eNums.getD M 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      if decide (0 < P0) && decide (0 < Q0) then
        let tailLen := M - c.J
        let okBCaps := allRange tailLen fun idx =>
          checkBCap c.d c.eDen (c.eNums.getD (c.J + idx + 1) 0) (c.bCaps.getD idx 0)
        let okACaps := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          (row.length == tailLen) &&
          allRange tailLen fun idx =>
            checkACap c.d c.eDen (c.eNums.getD (j + 1) 0) (c.eNums.getD (c.J + idx + 1) 0)
              (c.bCaps.getD idx 0) (row.getD idx 0)
        let rDiff : Nat → Nat := fun b => c.rNums.getD b 0 - c.rNums.getD (b + 1) 0
        let kappaEmptyNum := sumRange tailLen fun idx =>
          rDiff (c.J + idx) * c.bCaps.getD idx 0
        let okKappaShort := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          let kj := c.rNums.getD j 0 + sumRange tailLen fun idx =>
            rDiff (c.J + idx) * row.getD idx 0
          decide (kj ≤ c.kappaNum)
        let pEff := P0.toNat * c.rDen + 2 * (2 ^ c.d - 1) * c.kappaNum
        let qEff := Q0.toNat * c.rDen
        okBCaps &&
        okACaps &&
        decide (kappaEmptyNum ≤ c.kappaNum) &&
        okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d)
      else false
    else false
  else false

/-- Shared soundness core taking pre-verified metadata + polynomial inequalities. -/
private theorem checkZubCertCore_sound (c : ZubCertI) (P Q : List Int) (gNum gDen : Nat)
    (hMeta : checkZubMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP_eval : ∀ u : ℝ, polyEvalR P u = polyEvalR (buildLaguerreComb c.d false c.a) u)
    (hQ_eval : ∀ u : ℝ, polyEvalR Q u = polyEvalR (buildLaguerreComb c.d true c.a) u)
    (hP_tail_poly : 0 < c.tau0Den * c.eDen → 0 < c.scP →
      ∀ u : ℝ, ((c.tau0Num * c.eNums.getD c.gamNums.length 0 : Nat) : ℝ) / ((c.tau0Den * c.eDen : Nat) : ℝ) ≤ u →
        polyEvalR P u ≤ 0)
    (hQ_ge_poly : 0 < c.tau0Den * c.eDen → 0 < c.scQ → ∀ u : ℝ, 0 ≤ u → 0 ≤ polyEvalR Q u)
    (hBins_poly : 0 < c.tau0Den * c.eDen → ∀ b : Nat, b < c.gamNums.length →
      let tDen := c.tau0Den * c.eDen
      let lo := c.tau0Num * c.eNums.getD b 0
      let hi := c.tau0Num * c.eNums.getD (b + 1) 0
      lo ≤ hi →
      (∀ t : ℝ, (lo : ℝ) / (tDen : ℝ) ≤ t → t < (hi : ℝ) / (tDen : ℝ) →
        0 ≤ polyEvalR (binPolyI P lo tDen (c.gamNums.getD b 0) c.gamDen) t) ∧
      (∃ lo' tDen' : Nat, 0 < tDen' ∧ lo' * tDen = lo * tDen' ∧
        let (eN, eD) := expSeriesNumDen lo' (2 * tDen' * c.expSplit) c.expTerms
        c.gamNums.getD b 0 * c.rDen * eD ^ c.expSplit ≤ c.rNums.getD b 0 * c.gamDen * eN ^ c.expSplit))
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkZubMetaI at hMeta
  simp only [] at hMeta
  set M := c.gamNums.length
  split at hMeta
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd2, htau0N⟩, htau0D⟩, heDen⟩, hJpos⟩, hJM⟩,
        heNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hbCapsLen⟩, haCapsLen⟩,
        hscP⟩, hscQ⟩, hgamDen⟩, hrDen⟩, hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    set eM := c.eNums.getD M 0
    split at hMeta
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨⟨⟨he0, heJ⟩, heM_lt4⟩, heInc⟩, hrAnti⟩, heM_welchN⟩
      set P0 := P.headD 0
      set Q0 := Q.headD 0
      split at hMeta
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0 hMeta
        rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
        rcases hMeta with ⟨⟨⟨⟨hokBCaps, hokACaps⟩, hkapEmptyN⟩, hokKapShort⟩, hboundNat⟩
        -- Basic positivity in ℝ
        have htau0DR : (0 : ℝ) < (c.tau0Den : ℝ) := by exact_mod_cast htau0D
        have heDenR : (0 : ℝ) < (c.eDen : ℝ) := by exact_mod_cast heDen
        have hrDenR : (0 : ℝ) < (c.rDen : ℝ) := by exact_mod_cast hrDen
        have hgamDenR : (0 : ℝ) < (c.gamDen : ℝ) := by exact_mod_cast hgamDen
        set tDen : Nat := c.tau0Den * c.eDen
        have htDen : 0 < tDen := Nat.mul_pos htau0D heDen
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        let τ0 : ℝ := (c.tau0Num : ℝ) / (c.tau0Den : ℝ)
        have hτ0_pos : 0 < τ0 := div_pos (by exact_mod_cast htau0N) htau0DR
        let E : Fin (M + 1) → ℝ := fun k => (c.eNums.getD k.val 0 : ℝ) / (c.eDen : ℝ)
        have heNums_lt : ∀ i j : Nat, i < j → j < M + 1 →
            c.eNums.getD i 0 < c.eNums.getD j 0 := by
          intro i j hij hj
          induction j with
          | zero => omega
          | succ j ih =>
            have hstep := isStrictlyInc_step c.eNums heInc j (by omega)
            by_cases h : i = j
            · subst h; exact hstep
            · exact (ih (by omega) (by omega)).trans hstep
        have hE_mono : StrictMono E := by
          intro i j hij
          dsimp only [E]
          exact div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by
          dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEJ : E ⟨c.J, by omega⟩ = 2 := by
          dsimp only [E]; rw [heJ]; push_cast; field_simp [heDenR.ne']
        have hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4 := by
          dsimp only [E]
          rw [div_lt_iff₀ heDenR]
          have : (eM : ℝ) < ((4 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_lt4
          push_cast at this; linarith
        have heM_gt2 : 2 * c.eDen < eM := by
          have := heNums_lt c.J M hJM (Nat.lt_succ_self M)
          rw [heJ] at this; exact this
        have hEM_welch : (c.d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1 := by
          dsimp only [E, zubC]
          have heMR : (0 : ℝ) < (eM : ℝ) := by exact_mod_cast (by omega : 0 < eM)
          have hsub : ((eM - 2 * c.eDen : Nat) : ℝ) = (eM : ℝ) - 2 * (c.eDen : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hc_eq : 1 - 2 / ((eM : ℝ) / (c.eDen : ℝ)) =
              ((eM - 2 * c.eDen : Nat) : ℝ) / (eM : ℝ) := by
            rw [hsub]; field_simp [heMR.ne', heDenR.ne']
          rw [hc_eq, div_pow, mul_div_assoc', div_lt_one (pow_pos heMR 2)]
          have hcast : ((c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) : Nat) : ℝ) <
              ((eM * eM : Nat) : ℝ) := by exact_mod_cast heM_welchN
          push_cast at hcast; linarith
        -- Step heights `g` and budget `κ`
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, c.J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hb₁ hle
          dsimp only [g]
          refine div_le_div_of_nonneg_right ?_ hrDenR.le
          have hdrop := isAntitoneList_le hrAnti (i := b₁.val - c.J) (j := b₂.val - c.J)
            (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
          rw [getD_drop, getD_drop, Nat.add_sub_cancel' hb₁, Nat.add_sub_cancel' (hb₁.trans hle)] at hdrop
          exact_mod_cast hdrop
        let κ : ℝ := (c.kappaNum : ℝ) / (c.rDen : ℝ)
        have hκ_nn : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) hrDenR.le
        -- Helper: `g b - gExt g (b.val + 1) = (rDiff b) / rDen` for `c.J ≤ b.val`
        have hg_diff_eq : ∀ b : Fin M, c.J ≤ b.val →
            g b - gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b hbJ
          dsimp only [g, gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 := by
              have hdrop := isAntitoneList_le hrAnti (i := b.val - c.J) (j := b.val + 1 - c.J)
                (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
              rw [getD_drop, getD_drop, Nat.add_sub_cancel' hbJ,
                Nat.add_sub_cancel' (by omega)] at hdrop
              exact hdrop
            rw [Nat.cast_sub hstep, sub_div]
          · have hge : M ≤ b.val + 1 := by omega
            have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rfl
            rw [h0, Nat.sub_zero, sub_zero]
        -- Helper: `zubB` bound from `hokBCaps`
        have hBCap_le : ∀ (idx : Nat) (_hidx : idx < M - c.J),
            zubB c.d (E ⟨c.J + idx + 1, by omega⟩) ≤ c.bCaps.getD idx 0 := by
          intro idx hidx
          have hchkB := allRange_true hokBCaps idx hidx
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega)
            rw [heJ] at this; exact this
          exact checkBCap_sound hd1 heDen hs_gt2 hchkB
        -- Helper: `zubA` bound from `hokACaps`
        have hACap_le : ∀ (j : Nat) (_hj : j < c.J) (idx : Nat) (_hidx : idx < M - c.J),
            zubA c.d (E ⟨j + 1, by omega⟩) (E ⟨c.J + idx + 1, by omega⟩) ≤
              (c.aCaps.getD j []).getD idx 0 := by
          intro j hj idx hidx
          have hrow := allRange_true hokACaps j hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hrow
          have hchkA := allRange_true hrow.2 idx hidx
          have ha_pos : 0 < c.eNums.getD (j + 1) 0 := by
            have := heNums_lt 0 (j + 1) (by omega) (by omega)
            rw [he0] at this; omega
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega)
            rw [heJ] at this; exact this
          exact checkACap_sound hd2 heDen ha_pos hs_gt2 (hBCap_le idx hidx) hchkA
        -- Helper: reindex tail `∑ b : Fin M, if J ≤ b.val then F b else 0` to `∑ idx : Fin (M - J), F (J + idx)`
        have hreindex_tail : ∀ (F : Fin M → ℝ),
            (∑ b : Fin M, if c.J ≤ b.val then F b else 0) =
              ∑ idx : Fin (M - c.J), F ⟨c.J + idx.val, by omega⟩ := by
          intro F
          rw [← Finset.sum_filter]
          refine Finset.sum_bij'
            (fun (b : Fin M) hb =>
              ⟨b.val - c.J, by have := (Finset.mem_filter.mp hb).2; omega⟩)
            (fun idx _ => ⟨c.J + idx.val, by omega⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro idx _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          · intro b hb
            have hJle := (Finset.mem_filter.mp hb).2
            ext; dsimp; omega
          · intro idx _; ext; dsimp; omega
          · intro b hb
            have hJle := (Finset.mem_filter.mp hb).2
            congr 1; ext; dsimp; omega
        -- Verify `zubKappaEmpty ≤ κ`
        have hκ_empty : zubKappaEmpty c.d c.J E g ≤ κ := by
          unfold zubKappaEmpty
          rw [hreindex_tail]
          have hstep :
              (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - gExt g (c.J + idx.val + 1)) *
                    (zubB c.d (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            exact_mod_cast hBCap_le idx.val idx.isLt
          refine hstep.trans ?_
          have hsum_eq :
              (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) =
                ((sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) * c.bCaps.getD idx 0 : Nat) : ℝ) /
                  (c.rDen : ℝ) := by
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapEmptyN) hrDenR.le
        -- Verify `zubKappaShort j ≤ κ` for `j < J`
        have hκ_short : ∀ j : Fin M, j.val < c.J → zubKappaShort c.d c.J E g j ≤ κ := by
          intro j hj
          have hkapJ := allRange_true hokKapShort j.val hj
          simp only [decide_eq_true_eq] at hkapJ
          unfold zubKappaShort
          rw [hreindex_tail]
          have hstep :
              g j + (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - gExt g (c.J + idx.val + 1)) *
                    (zubA c.d (E j.succ) (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                g j + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) := by
            refine add_le_add (le_refl (g j)) (Finset.sum_le_sum fun idx _ => ?_)
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            have hA := hACap_le j.val hj idx.val idx.isLt
            exact_mod_cast hA
          refine hstep.trans ?_
          have hsum_eq :
              g j + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) =
                ((c.rNums.getD j.val 0 + sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) *
                      (c.aCaps.getD j.val []).getD idx 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [g]
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_sum, add_div,
              Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapJ) hrDenR.le
        -- Laguerre polynomial setup
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P u := fun u => by
          rw [hP_eval u, polyEvalR_buildLaguerreComb hd1 false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [hQ_eval u, polyEvalR_buildLaguerreComb hd1 true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P 0 = (P0 : ℝ) := polyEvalR_zero P
        have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := polyEvalR_zero Q
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        let tauM : ℝ := τ0 * E ⟨M, Nat.lt_succ_self M⟩
        have htauM_eq : tauM = ((c.tau0Num * eM : Nat) : ℝ) / (tDen : ℝ) := by
          dsimp only [tauM, τ0, E, tDen]
          push_cast; field_simp [htau0DR.ne', heDenR.ne']; ring
        -- Tail nonpositivity `P(u) ≤ 0` for `u ≥ tauM`
        have hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu
          rw [hP_eq u]
          exact hP_tail_poly htDen hscP u (by rwa [← htauM_eq])
        -- Dual nonnegativity `Q(u) ≥ 0` for `u ≥ 0`
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu
          rw [hQ_eq u]
          exact hQ_ge_poly htDen hscQ u hu
        -- Per-bin upper bounds `P(u) * exp(-u / 2) ≤ g b` on `τ0 * E b ≤ u ≤ τ0 * E (b+1)`
        have hP_bin : ∀ (b : Fin M) (u : ℝ), τ0 * E b.castSucc ≤ u → u ≤ τ0 * E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u) *
              Real.exp (-u / 2) ≤ g b := by
          intro b u hlo hhi
          rw [hP_eq u]
          set lo : Nat := c.tau0Num * c.eNums.getD b.val 0
          set hi : Nat := c.tau0Num * c.eNums.getD (b.val + 1) 0
          set gamNum : Nat := c.gamNums.getD b.val 0
          set rNum : Nat := c.rNums.getD b.val 0
          set Hb : List Int := binPolyI P lo tDen gamNum c.gamDen
          have hlo_le_hi : lo ≤ hi :=
            Nat.mul_le_mul_left c.tau0Num (heNums_lt b.val (b.val + 1) (by omega) (by omega)).le
          have hbinPair := hBins_poly htDen b.val b.isLt hlo_le_hi
          have hHb_halfOpen : ∀ t : ℝ, (lo : ℝ) / (tDen : ℝ) ≤ t → t < (hi : ℝ) / (tDen : ℝ) →
              0 ≤ polyEvalR Hb t := hbinPair.1
          have hbinExp := hbinPair.2
          have htauLo_eq : τ0 * E b.castSucc = (lo : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, lo, tDen]
            rw [Fin.val_castSucc]
            push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have htauHi_eq : τ0 * E b.succ = (hi : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, hi, tDen, Fin.succ]
            push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have hlo_lt_hi : (lo : ℝ) / (tDen : ℝ) < (hi : ℝ) / (tDen : ℝ) := by
            rw [← htauLo_eq, ← htauHi_eq]
            exact mul_lt_mul_of_pos_left
              (hE_mono (show b.castSucc < b.succ by change b.val < b.val + 1; omega)) hτ0_pos
          -- Extend to the closed interval `[lo/tDen, hi/tDen]` by continuity of `polyEvalR Hb`
          have hHb_nonneg : 0 ≤ polyEvalR Hb u := by
            rw [htauLo_eq] at hlo
            rw [htauHi_eq] at hhi
            by_cases hlt : u < (hi : ℝ) / (tDen : ℝ)
            · exact hHb_halfOpen u hlo hlt
            · have hueq : u = (hi : ℝ) / (tDen : ℝ) := le_antisymm hhi (not_lt.mp hlt)
              by_contra hneg
              push Not at hneg
              have hcont := (continuous_polyEvalR Hb).continuousAt (x := u)
              rw [Metric.continuousAt_iff] at hcont
              obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-polyEvalR Hb u) (by linarith)
              let step : ℝ := min (δ / 2) (((hi : ℝ) / (tDen : ℝ) - (lo : ℝ) / (tDen : ℝ)) / 2)
              have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
              have hstep_ltδ : step < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hstep_le : step ≤ (hi : ℝ) / (tDen : ℝ) - (lo : ℝ) / (tDen : ℝ) :=
                (min_le_right _ _).trans (by linarith)
              let u' : ℝ := u - step
              have hdist : dist u' u < δ := by
                rw [Real.dist_eq]
                have : u' - u = -step := by dsimp only [u']; ring
                rw [this, abs_neg, abs_of_pos hstep_pos]
                exact hstep_ltδ
              have hclose := hδ hdist
              rw [Real.dist_eq] at hclose
              have hu'_neg : polyEvalR Hb u' < 0 := by
                have := (abs_lt.mp hclose).2; linarith
              have hu'_nn : 0 ≤ polyEvalR Hb u' :=
                hHb_halfOpen u' (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
              linarith
          -- Unpack `polyEvalR Hb u ≥ 0` into `polyEvalR P u * exp(-u/2) ≤ (gamNum/gamDen) * exp(-τ_b/2)`
          have hHb_eval :
              polyEvalR Hb u =
                8 * (tDen : ℝ) ^ 2 *
                  ((gamNum : ℝ) * (1 + (u - (lo : ℝ) / (tDen : ℝ)) / 2 +
                      ((u - (lo : ℝ) / (tDen : ℝ)) / 2) ^ 2 / 2) -
                    (c.gamDen : ℝ) * polyEvalR P u) := by
            dsimp only [Hb, binPolyI]
            rw [polyEvalR_add, polyEvalR_scale, polyEvalR_scale]
            simp only [polyEvalR, mul_zero, add_zero]
            push_cast
            field_simp [htDenR.ne']
            ring
          rw [hHb_eval] at hHb_nonneg
          have h8t2 : (0 : ℝ) < 8 * (tDen : ℝ) ^ 2 := by positivity
          have hinner :
              (c.gamDen : ℝ) * polyEvalR P u ≤
                (gamNum : ℝ) * (1 + (u - (lo : ℝ) / (tDen : ℝ)) / 2 +
                  ((u - (lo : ℝ) / (tDen : ℝ)) / 2) ^ 2 / 2) := by
            have := nonneg_of_mul_nonneg_right hHb_nonneg h8t2
            linarith
          let w : ℝ := (u - (lo : ℝ) / (tDen : ℝ)) / 2
          have hw_nn : 0 ≤ w := by
            rw [htauLo_eq] at hlo; dsimp only [w]; linarith
          have hquad_le_exp : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by
            have h := Real.sum_le_exp_of_nonneg hw_nn 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at h
            linarith
          have hP_le_gam : polyEvalR P u ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w := by
            rw [← mul_div_right_comm, le_div_iff₀ hgamDenR]
            have h1 := mul_le_mul_of_nonneg_left hquad_le_exp (Nat.cast_nonneg gamNum)
            change (c.gamDen : ℝ) * polyEvalR P u ≤ (gamNum : ℝ) * (1 + w + w ^ 2 / 2) at hinner
            linarith
          have hPexp_le : polyEvalR P u * Real.exp (-u / 2) ≤
              ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
            calc
              polyEvalR P u * Real.exp (-u / 2)
                  ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w * Real.exp (-u / 2) :=
                    mul_le_mul_of_nonneg_right hP_le_gam (Real.exp_pos _).le
              _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * (Real.exp w * Real.exp (-u / 2)) := by ring
              _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
                    rw [← Real.exp_add]
                    congr 2; dsimp only [w]; ring
          -- Apply split truncated exponential lower bound
          rcases hbinExp with ⟨lo', tDen', htDen', hlo'_eq, hbinExp'⟩
          set xDen : Nat := 2 * tDen' * c.expSplit
          have hxDen : 0 < xDen := Nat.mul_pos (Nat.mul_pos (by norm_num) htDen') hexpSplit
          have hexpSpec := expSeriesNumDen_le_exp lo' xDen c.expTerms hxDen hexpTerms
          set eN : Nat := (expSeriesNumDen lo' xDen c.expTerms).1
          set eD : Nat := (expSeriesNumDen lo' xDen c.expTerms).2
          have heD_pos : (0 : ℝ) < (eD : ℝ) := by exact_mod_cast hexpSpec.1
          have htDen'R : (0 : ℝ) < (tDen' : ℝ) := by exact_mod_cast htDen'
          have hpow_exp : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤
              Real.exp (((lo : ℝ) / (tDen : ℝ)) / 2) := by
            have h1 : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤
                (Real.exp ((lo' : ℝ) / (xDen : ℝ))) ^ c.expSplit :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) heD_pos.le) hexpSpec.2 c.expSplit
            refine h1.trans_eq ?_
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp only [xDen]
            have hexpSplitR : (c.expSplit : ℝ) ≠ 0 := by exact_mod_cast hexpSplit.ne'
            have hlo'R : (lo' : ℝ) * (tDen : ℝ) = (lo : ℝ) * (tDen' : ℝ) := by exact_mod_cast hlo'_eq
            push_cast
            field_simp [htDenR.ne', htDen'R.ne', hexpSplitR]
            linarith
          have hgam_le_g :
              ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) ≤ g b := by
            dsimp only [g]
            have hcast :
                (gamNum : ℝ) * (c.rDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤
                  (rNum : ℝ) * (c.gamDen : ℝ) * (eN : ℝ) ^ c.expSplit := by
              have h' : ((gamNum * c.rDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                  ((rNum * c.gamDen * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinExp'
              push_cast at h'; exact h'
            have hdiv : (gamNum : ℝ) / (c.gamDen : ℝ) ≤
                ((rNum : ℝ) / (c.rDen : ℝ)) * ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
              rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hgamDenR (mul_pos hrDenR (pow_pos heD_pos _))]
              linarith
            have hmul := mul_le_mul_of_nonneg_right
              (hdiv.trans (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)))
              (Real.exp_pos (-((lo : ℝ) / (tDen : ℝ)) / 2)).le
            refine hmul.trans_eq ?_
            rw [mul_assoc, ← Real.exp_add]
            have : ((lo : ℝ) / (tDen : ℝ)) / 2 + -((lo : ℝ) / (tDen : ℝ)) / 2 = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
          exact hPexp_le.trans hgam_le_g
        -- Invoke `zubrilina_upperTriangular`
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := zubrilina_upperTriangular hd2 R hR_upper' hdiag coeffs hτ0_pos
          hJpos hJM E hE0 hE_mono hEJ hEM_lt hEM_welch g hg_nn hg_anti hκ_nn hκ_empty hκ_short
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hQ_ge hP_bin hP_tail
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
        -- Convert `primalSq R v 0` to upper-triangular matrix form
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        -- Certify `(τ0 / (2π)) * ((P0 + 2*(2^d - 1)*κ) / Q0)^(2/d) ≤ gNum / gDen`
        set pEff : Nat := P0.toNat * c.rDen + 2 * (2 ^ c.d - 1) * c.kappaNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
          exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
          exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + 2 * ((2 ^ c.d - 1 : Nat) : ℝ) * κ) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          dsimp only [pEff, qEff, κ]
          push_cast
          rw [hP0_toNat, hQ0_toNat]
          field_simp [hrDenR.ne', hQ0R.ne']
        have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
          dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + 2 * ((2 ^ c.d - 1 : Nat) : ℝ) * κ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
            have := pi_gt_zub; linarith
          have htau0_pi_le : τ0 / (2 * Real.pi) ≤
              ((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) := by
            dsimp only [τ0]
            have h1 : (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / (2 * Real.pi) ≤
                (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / ((31415926 : ℝ) / 5000000) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
            refine h1.trans_eq ?_
            field_simp [htau0DR.ne']
          have hnatR :
              (c.tau0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (pEff : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
              (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (qEff : ℝ) ^ 2 * (gNum : ℝ) ^ c.d := by
            have hcast :
                ((c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hboundNat
            push_cast at hcast; exact hcast
          have hpow_le :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
            have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
            rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden2 : (0 : ℝ) < (qEff : ℝ) ^ 2 := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
            linarith
          have hstep1 :
              (τ0 / (2 * Real.pi)) * ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right htau0_pi_le (by positivity)
          have hstep2 :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (gNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd0)
            linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
          apply Real.rpow_nonneg
          exact Finset.prod_nonneg fun _ _ => sq_nonneg _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

/-- **Master Soundness Theorem**: any pure-integer Zubrilina certificate passing `checkZubCertI`
yields a formal upper-triangular Hermite constant bound `γ_d ≤ gNum / gDen` with the exact same
matrix signature as `CohnElkiesCert.checkCeCertI_sound`. -/
theorem checkZubCertI_sound (c : ZubCertI) (gNum gDen : Nat)
    (hchk : checkZubCertI c gNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  set P := buildLaguerreComb c.d false c.a
  set Q := buildLaguerreComb c.d true c.a
  unfold checkZubCertI at hchk
  simp only [] at hchk
  set M := c.gamNums.length
  split at hchk
  · rename_i h1
    split at hchk
    · rename_i h2
      split at hchk
      · rename_i h3
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hchkP, hchkQR⟩, hchkQL⟩, hokBins⟩, hB⟩, hA⟩, hKE⟩, hKS⟩, hFin⟩
        have hMeta : checkZubMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true := by
          unfold checkZubMetaI
          simp only []
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨⟨hB, hA⟩, hKE⟩, hKS⟩, hFin⟩
        refine checkZubCertCore_sound c P Q gNum gDen hMeta (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ R hupper hdiag
        · intro htDen hscP u hu
          have htDenR : (0 : ℝ) < ((c.tau0Den * c.eDen : Nat) : ℝ) := by exact_mod_cast htDen
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          let tM : ℝ := ((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) / ((c.tau0Den * c.eDen : Nat) : ℝ)
          let y : ℝ := (u - tM) / (c.scP : ℝ)
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleI P (c.tau0Num * c.eNums.getD M 0) (c.tau0Den * c.eDen) c.scP htDen y] at hsos
          have hu_eq : (((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) + ((c.tau0Den * c.eDen : Nat) : ℝ) * (c.scP : ℝ) * y) / ((c.tau0Den * c.eDen : Nat) : ℝ) = u := by
            dsimp only [y, tM]; field_simp [htDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hneg : 0 ≤ -(polyEvalR P u) := by
            have : 0 ≤ ((c.tau0Den * c.eDen : Nat) : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this (pow_pos htDenR _)
          linarith
        · intro htDen hscQ u hu
          have htDenR : (0 : ℝ) < ((c.tau0Den * c.eDen : Nat) : ℝ) := by exact_mod_cast htDen
          have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
          let tM : ℝ := ((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) / ((c.tau0Den * c.eDen : Nat) : ℝ)
          by_cases hu_ge : tM ≤ u
          · let y : ℝ := (u - tM) / (c.scQ : ℝ)
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleI Q (c.tau0Num * c.eNums.getD M 0) (c.tau0Den * c.eDen) c.scQ htDen y] at hsos
            have hu_eq : (((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) + ((c.tau0Den * c.eDen : Nat) : ℝ) * (c.scQ : ℝ) * y) / ((c.tau0Den * c.eDen : Nat) : ℝ) = u := by
              dsimp only [y, tM]; field_simp [htDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htDenR _)
          · have hu_lt : u < tM := not_le.mp hu_ge
            let t : ℝ := u / (tM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusLeftI Q (c.tau0Num * c.eNums.getD M 0) (c.tau0Den * c.eDen) htDen ht_nn] at hsos
            have hu_eq : (((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) * t) / (((c.tau0Den * c.eDen : Nat) : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have h1 : (((c.tau0Num * c.eNums.getD M 0 : Nat) : ℝ) * t) / (((c.tau0Den * c.eDen : Nat) : ℝ) * (1 + t)) =
                  tM * t / (1 + t) := by
                dsimp only [tM]; field_simp [htDenR.ne', h1t]
              rw [h1, div_eq_iff h1t]
              dsimp only [t]
              have hsub : tM - u ≠ 0 := by linarith
              field_simp [hsub]
              ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDenR (by linarith)) _)
        · intro htDen b hb tDen lo hi _
          have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
          have hbin := allRange_true hokBins b hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbin
          refine ⟨fun t htlo hthi => ?_, ⟨lo, tDen, htDen, rfl, hbin.2⟩⟩
          let y : ℝ := (t - (lo : ℝ) / (tDen : ℝ)) / ((hi : ℝ) / (tDen : ℝ) - t)
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
          have hsos := checkSosI_sound _ (c.wBins.getD b ⟨0, [], [], [], []⟩) hbin.1 y hy_nn
          rw [polyEvalR_mobiusIntervalI _ lo hi tDen htDen hy_nn] at hsos
          have ht_eq : ((lo : ℝ) + (hi : ℝ) * y) / ((tDen : ℝ) * (1 + y)) = t := by
            have h1y : 1 + y ≠ 0 := by linarith
            have hsub : (hi : ℝ) / (tDen : ℝ) - t ≠ 0 := by linarith
            have hsub2 : (hi : ℝ) - t * (tDen : ℝ) ≠ 0 := by
              have := (lt_div_iff₀ htDenR).mp hthi; linarith
            rw [div_eq_iff (mul_ne_zero htDenR.ne' h1y)]
            dsimp only [y]; field_simp [htDenR.ne', hsub, hsub2, h1y]; ring
          rw [ht_eq] at hsos
          exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDenR (by linarith)) _)
      · simp at hchk
    · simp at hchk
  · simp at hchk

/-! ## Section 4b: Split-Proof & Fast Pure-`Nat` Kernel Wrappers -/

private theorem allRangeAux_of_forall (f : Nat → Bool) :
    ∀ (rem start : Nat), (∀ i, start ≤ i → i < start + rem → f i = true) →
      allRangeAux f rem start = true
  | 0, _, _ => rfl
  | rem + 1, start, h => by
      simp only [allRangeAux, Bool.and_eq_true]
      exact ⟨h start le_rfl (by omega),
        allRangeAux_of_forall f rem (start + 1) (fun i h1 h2 => h i (by omega) (by omega))⟩

private theorem allRange_of_forall {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = true) :
    allRange n f = true :=
  allRangeAux_of_forall f n 0 (fun i _ hi => h i (by omega))

/-- Single-bin checker taking pre-evaluated `P` so Lean's kernel never recomputes
`buildLaguerreComb` inside the bin loop. -/
def checkZubBinI (c : ZubCertI) (P : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let Hb := binPolyI P lo tDen gamNum c.gamDen
  let Fb := polyMobiusIntervalI Hb lo hi tDen
  let w := c.wBins.getD b ⟨0, [], [], [], []⟩
  let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
  checkSosI Fb w &&
  decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

/-- Fast SOS / direct nonnegativity checker: `w.M = 0` checks `F.all (0 ≤ ·)` directly
with zero witness list allocation; otherwise delegates to `checkSosI F w`. -/
def checkSosOrNonnegI (F : List Int) (w : SosWitnessI) : Bool :=
  if w.M == 0 then F.all (fun c => decide (0 ≤ c)) else checkSosI F w

private theorem polyEvalR_nonneg_of_all_nonneg (F : List Int)
    (hall : F.all (fun c => decide (0 ≤ c)) = true) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ polyEvalR F y := by
  induction F with
  | nil => simp [polyEvalR]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [polyEvalR]
    exact add_nonneg (by exact_mod_cast hall.1) (mul_nonneg hy (ih hall.2))

theorem checkSosOrNonnegI_sound (F : List Int) (w : SosWitnessI)
    (hchk : checkSosOrNonnegI F w = true) (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ polyEvalR F y := by
  unfold checkSosOrNonnegI at hchk
  split at hchk
  · exact polyEvalR_nonneg_of_all_nonneg F hchk hy
  · exact checkSosI_sound F w hchk y hy

private theorem polyEvalR_binPolyI_ratio (P : List Int) {lo tDen lo' tDen' gamNum gamDen : Nat}
    (htDen : 0 < tDen) (htDen' : 0 < tDen') (heq : lo' * tDen = lo * tDen') (t : ℝ) :
    polyEvalR (binPolyI P lo tDen gamNum gamDen) t =
      ((tDen : ℝ) / (tDen' : ℝ)) ^ 2 * polyEvalR (binPolyI P lo' tDen' gamNum gamDen) t := by
  have hD : (tDen : ℝ) ≠ 0 := by exact_mod_cast htDen.ne'
  have hD' : (tDen' : ℝ) ≠ 0 := by exact_mod_cast htDen'.ne'
  have hlo' : (lo' : ℝ) = (lo : ℝ) * (tDen' : ℝ) / (tDen : ℝ) := by
    rw [eq_div_iff hD]; exact_mod_cast heq
  dsimp only [binPolyI]
  rw [polyEvalR_add, polyEvalR_scale, polyEvalR_scale, polyEvalR_add, polyEvalR_scale, polyEvalR_scale]
  simp only [polyEvalR, mul_zero, add_zero]
  push_cast
  rw [hlo']
  field_simp [hD, hD']

/-- GCD-reduced `(τ_M_num, τ_M_den)` for compact tail/dual SOS checking. -/
def zubTauMReduced (c : ZubCertI) : Nat × Nat :=
  let num := c.tau0Num * c.eNums.getD c.gamNums.length 0
  let den := c.tau0Den * c.eDen
  let g := Nat.gcd num den
  (num / g, den / g)

/-- Pure-`Nat` `O(N²)` GCD-reduced single-bin checker using `polyMobiusIntervalNat`
and `checkSosOrNonnegI`. -/
def checkZubBinFast (c : ZubCertI) (P : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let g := Nat.gcd (Nat.gcd lo hi) tDen
  let lo' := lo / g
  let hi' := hi / g
  let tDen' := tDen / g
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let Hb := binPolyI P lo' tDen' gamNum c.gamDen
  let Fb := polyMobiusIntervalNat Hb lo' hi' tDen'
  let w := c.wBins.getD b ⟨0, [], [], [], []⟩
  let (eN, eD) := expSeriesNumDen lo' (2 * tDen' * c.expSplit) c.expTerms
  checkSosOrNonnegI Fb w &&
  decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

/-- **Fast Pure-`Nat` Master Soundness Theorem**: verifies `P, Q` once via `checkLagPairFast`,
then uses GCD-reduced `O(N²)` pure-`Nat` `polyShiftScaleNat`, `polyMobiusNat`, and
`polyMobiusIntervalNat` with trivial-nonnegative short-circuiting `checkSosOrNonnegI`. -/
theorem checkZubCertFast_sound (c : ZubCertI) (P Q : List Int) (gNum gDen : Nat)
    (hlag : checkLagPairFast c.d c.a P Q = true)
    (hMeta : checkZubMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP : checkSosOrNonnegI (polyScaleI (-1) (polyShiftScaleNat P
        (zubTauMReduced c).1 (zubTauMReduced c).2 c.scP)) c.wP = true)
    (hQR : checkSosOrNonnegI (polyShiftScaleNat Q
        (zubTauMReduced c).1 (zubTauMReduced c).2 c.scQ) c.wQR = true)
    (hQL : checkSosOrNonnegI (polyMobiusNat Q
        (zubTauMReduced c).1 (zubTauMReduced c).2) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkZubBinFast c P b = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  simp only [checkLagPairFast, Bool.and_eq_true, beq_iff_eq] at hlag
  rcases hlag with ⟨hP_eq_list, hQ_eq_list⟩
  refine checkZubCertCore_sound c P Q gNum gDen hMeta
    (fun u => by rw [← hP_eq_list]; exact (polyEvalR_buildLagNat c.d c.a u).1)
    (fun u => by rw [← hQ_eq_list]; exact (polyEvalR_buildLagNat c.d c.a u).2)
    ?_ ?_ ?_ R hupper hdiag
  · intro htDen hscP u hu
    set numM := c.tau0Num * c.eNums.getD c.gamNums.length 0
    set denM := c.tau0Den * c.eDen
    set gM := Nat.gcd numM denM
    have hgM_pos : 0 < gM := Nat.gcd_pos_of_pos_right numM htDen
    have hdenM'_pos : 0 < denM / gM := Nat.div_pos (Nat.le_of_dvd htDen (Nat.gcd_dvd_right _ _)) hgM_pos
    have hdenM'R : (0 : ℝ) < ((denM / gM : Nat) : ℝ) := by exact_mod_cast hdenM'_pos
    have hdenMR : (0 : ℝ) < (denM : ℝ) := by exact_mod_cast htDen
    have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
    have htM_ratio : ((numM / gM : Nat) : ℝ) / ((denM / gM : Nat) : ℝ) = (numM : ℝ) / (denM : ℝ) := by
      rw [div_eq_div_iff hdenM'R.ne' hdenMR.ne']
      have h1 : (numM / gM) * gM = numM := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have h2 : (denM / gM) * gM = denM := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hnat : (numM / gM) * denM = numM * (denM / gM) := by
        apply Nat.eq_of_mul_eq_mul_right hgM_pos
        calc (numM / gM) * denM * gM = ((numM / gM) * gM) * denM := by ring
          _ = numM * denM := by rw [h1]
          _ = numM * ((denM / gM) * gM) := by rw [h2]
          _ = numM * (denM / gM) * gM := by ring
      exact_mod_cast hnat
    let tM : ℝ := ((numM / gM : Nat) : ℝ) / ((denM / gM : Nat) : ℝ)
    have hu' : tM ≤ u := by dsimp only [tM]; rwa [htM_ratio]
    let y : ℝ := (u - tM) / (c.scP : ℝ)
    have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
    have hsos := checkSosOrNonnegI_sound _ c.wP hP y hy_nn
    change 0 ≤ polyEvalR (polyScaleI (-1) (polyShiftScaleNat P (numM / gM) (denM / gM) c.scP)) y at hsos
    rw [polyEvalR_scale, polyEvalR_shiftScaleNat P (numM / gM) (denM / gM) c.scP hdenM'_pos y] at hsos
    have hu_eq : (((numM / gM : Nat) : ℝ) + ((denM / gM : Nat) : ℝ) * (c.scP : ℝ) * y) /
        ((denM / gM : Nat) : ℝ) = u := by
      dsimp only [y, tM]; field_simp [hdenM'R.ne', hscPR.ne']; ring
    rw [hu_eq] at hsos
    have hneg : 0 ≤ -(polyEvalR P u) := by
      have : 0 ≤ ((denM / gM : Nat) : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
        simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
      exact nonneg_of_mul_nonneg_right this (pow_pos hdenM'R _)
    linarith
  · intro htDen hscQ u hu
    set numM := c.tau0Num * c.eNums.getD c.gamNums.length 0
    set denM := c.tau0Den * c.eDen
    set gM := Nat.gcd numM denM
    have hgM_pos : 0 < gM := Nat.gcd_pos_of_pos_right numM htDen
    have hdenM'_pos : 0 < denM / gM := Nat.div_pos (Nat.le_of_dvd htDen (Nat.gcd_dvd_right _ _)) hgM_pos
    have hdenM'R : (0 : ℝ) < ((denM / gM : Nat) : ℝ) := by exact_mod_cast hdenM'_pos
    have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
    let tM : ℝ := ((numM / gM : Nat) : ℝ) / ((denM / gM : Nat) : ℝ)
    by_cases hu_ge : tM ≤ u
    · let y : ℝ := (u - tM) / (c.scQ : ℝ)
      have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
      have hsos := checkSosOrNonnegI_sound _ c.wQR hQR y hy_nn
      change 0 ≤ polyEvalR (polyShiftScaleNat Q (numM / gM) (denM / gM) c.scQ) y at hsos
      rw [polyEvalR_shiftScaleNat Q (numM / gM) (denM / gM) c.scQ hdenM'_pos y] at hsos
      have hu_eq : (((numM / gM : Nat) : ℝ) + ((denM / gM : Nat) : ℝ) * (c.scQ : ℝ) * y) /
          ((denM / gM : Nat) : ℝ) = u := by
        dsimp only [y, tM]; field_simp [hdenM'R.ne', hscQR.ne']; ring
      rw [hu_eq] at hsos
      exact nonneg_of_mul_nonneg_right hsos (pow_pos hdenM'R _)
    · have hu_lt : u < tM := not_le.mp hu_ge
      let t : ℝ := u / (tM - u)
      have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
      have hsos := checkSosOrNonnegI_sound _ c.wQL hQL t ht_nn
      change 0 ≤ polyEvalR (polyMobiusNat Q (numM / gM) (denM / gM)) t at hsos
      rw [polyEvalR_mobiusNat Q (numM / gM) (denM / gM) hdenM'_pos ht_nn] at hsos
      have hu_eq : (((numM / gM : Nat) : ℝ) * t) / (((denM / gM : Nat) : ℝ) * (1 + t)) = u := by
        have h1t : 1 + t ≠ 0 := by linarith
        have h1 : (((numM / gM : Nat) : ℝ) * t) / (((denM / gM : Nat) : ℝ) * (1 + t)) =
            tM * t / (1 + t) := by
          dsimp only [tM]; field_simp [hdenM'R.ne', h1t]
        rw [h1, div_eq_iff h1t]
        dsimp only [t]
        have hsub : tM - u ≠ 0 := by linarith
        field_simp [hsub]
        ring
      rw [hu_eq] at hsos
      exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos hdenM'R (by linarith)) _)
  · intro htDen b hb tDen lo hi hlo_le_hi
    set g := Nat.gcd (Nat.gcd lo hi) tDen
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ htDen
    have hg_dvd_tDen : g ∣ tDen := Nat.gcd_dvd_right _ _
    have hg_dvd_lo : g ∣ lo := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_hi : g ∣ hi := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    set lo' := lo / g
    set hi' := hi / g
    set tDen' := tDen / g
    have htDen' : 0 < tDen' := Nat.div_pos (Nat.le_of_dvd htDen hg_dvd_tDen) hg_pos
    have hlo'_le_hi' : lo' ≤ hi' := Nat.div_le_div_right hlo_le_hi
    have hlo'_mul : lo' * tDen = lo * tDen' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos
      calc lo' * tDen * g = (lo' * g) * tDen := by ring
        _ = lo * tDen := by rw [Nat.div_mul_cancel hg_dvd_lo]
        _ = lo * (tDen' * g) := by rw [Nat.div_mul_cancel hg_dvd_tDen]
        _ = lo * tDen' * g := by ring
    have hhi'_mul : hi' * tDen = hi * tDen' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos
      calc hi' * tDen * g = (hi' * g) * tDen := by ring
        _ = hi * tDen := by rw [Nat.div_mul_cancel hg_dvd_hi]
        _ = hi * (tDen' * g) := by rw [Nat.div_mul_cancel hg_dvd_tDen]
        _ = hi * tDen' * g := by ring
    have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
    have htDen'R : (0 : ℝ) < (tDen' : ℝ) := by exact_mod_cast htDen'
    have hlo_ratio : (lo' : ℝ) / (tDen' : ℝ) = (lo : ℝ) / (tDen : ℝ) := by
      rw [div_eq_div_iff htDen'R.ne' htDenR.ne']; exact_mod_cast hlo'_mul
    have hhi_ratio : (hi' : ℝ) / (tDen' : ℝ) = (hi : ℝ) / (tDen : ℝ) := by
      rw [div_eq_div_iff htDen'R.ne' htDenR.ne']; exact_mod_cast hhi'_mul
    have hbin := hBins b hb
    unfold checkZubBinFast at hbin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbin
    refine ⟨fun t htlo hthi => ?_, ⟨lo', tDen', htDen', hlo'_mul, hbin.2⟩⟩
    rw [← hlo_ratio] at htlo
    rw [← hhi_ratio] at hthi
    let y : ℝ := (t - (lo' : ℝ) / (tDen' : ℝ)) / ((hi' : ℝ) / (tDen' : ℝ) - t)
    have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have hsos := checkSosOrNonnegI_sound _ (c.wBins.getD b ⟨0, [], [], [], []⟩) hbin.1 y hy_nn
    rw [polyEvalR_mobiusIntervalNat _ lo' hi' tDen' htDen' hlo'_le_hi' hy_nn] at hsos
    have ht_eq : ((lo' : ℝ) + (hi' : ℝ) * y) / ((tDen' : ℝ) * (1 + y)) = t := by
      have h1y : 1 + y ≠ 0 := by linarith
      have hsub : (hi' : ℝ) / (tDen' : ℝ) - t ≠ 0 := by linarith
      have hsub2 : (hi' : ℝ) - t * (tDen' : ℝ) ≠ 0 := by
        have := (lt_div_iff₀ htDen'R).mp hthi; linarith
      rw [div_eq_iff (mul_ne_zero htDen'R.ne' h1y)]
      dsimp only [y]; field_simp [htDen'R.ne', hsub, hsub2, h1y]; ring
    rw [ht_eq] at hsos
    have hHb'_nn : 0 ≤ polyEvalR (binPolyI P lo' tDen' (c.gamNums.getD b 0) c.gamDen) t :=
      nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDen'R (by linarith)) _)
    rw [polyEvalR_binPolyI_ratio P htDen htDen' hlo'_mul t]
    exact mul_nonneg (sq_nonneg _) hHb'_nn

theorem checkZubCertI_of_split (c : ZubCertI) (P Q : List Int) (gNum gDen : Nat)
    (hP_eq : buildLaguerreComb c.d false c.a = P)
    (hQ_eq : buildLaguerreComb c.d true c.a = Q)
    (hMeta : checkZubMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP : checkSosI (polyScaleI (-1) (polyShiftScaleI P
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scP)) c.wP = true)
    (hQR : checkSosI (polyShiftScaleI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scQ) c.wQR = true)
    (hQL : checkSosI (polyMobiusLeftI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen)) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkZubBinI c P b = true) :
    checkZubCertI c gNum gDen = true := by
  unfold checkZubCertI
  unfold checkZubMetaI at hMeta
  simp only [] at hMeta ⊢
  split at hMeta
  · rename_i h1
    rw [ite_eq_left h1]
    split at hMeta
    · rename_i h2
      rw [ite_eq_left h2, hP_eq, hQ_eq]
      split at hMeta
      · rename_i h3
        rw [ite_eq_left h3]
        have hokBins : allRange c.gamNums.length (fun b => checkZubBinI c P b) = true :=
          allRange_of_forall hBins
        simp only [Bool.and_eq_true] at hMeta ⊢
        rcases hMeta with ⟨⟨⟨⟨hB, hA⟩, hKE⟩, hKS⟩, hFin⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨hP, hQR⟩, hQL⟩, hokBins⟩, hB⟩, hA⟩, hKE⟩, hKS⟩, hFin⟩
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

/-- Split-proof wrapper for `checkZubCertI_sound` avoiding redundant kernel recomputation of
`buildLaguerreComb` across bins. -/
theorem checkZubCertI_sound_split (c : ZubCertI) (P Q : List Int) (gNum gDen : Nat)
    (hP_eq : buildLaguerreComb c.d false c.a = P)
    (hQ_eq : buildLaguerreComb c.d true c.a = Q)
    (hMeta : checkZubMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP : checkSosI (polyScaleI (-1) (polyShiftScaleI P
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scP)) c.wP = true)
    (hQR : checkSosI (polyShiftScaleI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scQ) c.wQR = true)
    (hQL : checkSosI (polyMobiusLeftI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen)) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkZubBinI c P b = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
  checkZubCertI_sound c gNum gDen
    (checkZubCertI_of_split c P Q gNum gDen hP_eq hQ_eq hMeta hP hQR hQL hBins) R hupper hdiag

/-! ## Section 5: Kernel `decide` Sanity Test (`d = 2`, degree 1) -/

private def toyZubCertD2 : ZubCertI where
  d := 2
  tau0Num := 1
  tau0Den := 1
  eDen := 2
  eNums := [2, 4, 5]
  J := 1
  scP := 1
  scQ := 1
  a := [3, 1]
  gamDen := 1
  gamNums := [3, 1]
  rDen := 1
  rNums := [3, 1]
  expSplit := 1
  expTerms := 3
  bCaps := [2]
  aCaps := [[1]]
  kappaNum := 4
  wP := ⟨1, [], [], [], [0, 4]⟩
  wQR := ⟨1, [], [], [], [12, 4]⟩
  wQL := ⟨1, [], [], [], [2, 12]⟩
  wBins := [⟨1, [], [], [], [0, 448, 496]⟩, ⟨1, [], [], [], [0, 160, 164]⟩]

private theorem toyZubCertD2_ok : checkZubCertI toyZubCertD2 5 1 = true := by decide

private theorem toyZubCertD2_sound
    (R : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 2, 0 < R i i) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 2, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((5 : ℝ) / (1 : ℝ)) * (∏ i : Fin 2, R i i ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) :=
  checkZubCertI_sound toyZubCertD2 5 1 toyZubCertD2_ok R hupper hdiag

end HermiteSVP.Bkz.ZubrilinaCert
