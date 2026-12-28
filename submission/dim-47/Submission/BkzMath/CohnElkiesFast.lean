import Submission.BkzMath.CohnElkiesCertFast

/-!
# Fast Pure-`Nat` `O(N²)` Cohn–Elkies SOS Verifier (`CohnElkiesFast`)

Drop-in kernel-fast verifier equivalent to `CohnElkiesCert.checkCeCertI`:
1. Uses pure-`Nat` GMP inner loops (`(pos, neg : Nat)` accumulators) so the Lean 4 kernel reduces
   Laguerre combinations, shift-scale transforms, and left-half Möbius transforms directly via
   C++ GMP `Nat` primitives with zero call-by-name `List` duplication.
2. Stores explicit `P` and `Q` polynomial lists in `CeCertFastI` so `P` and `Q` are checked once
   against `a` and then reused as literal lists in the three SOS interval checks.
3. Proves full equivalence to `CohnElkies.cohn_elkies_upperTriangular` using strictly standard
   Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace HermiteSVP.Bkz.CohnElkiesFast

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCertFast

/-! ## Section 1: Exact Binomial & Falling-Even Helper Lemmas -/

private theorem choose_mul_step (k r : Nat) (hr : r ≤ k) :
    k.choose r * (k + 1) / (k + 1 - r) = (k + 1).choose r := by
  have hpos : 0 < k + 1 - r := by omega
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  have hfac_pos : 0 < r.factorial * (k - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - r))
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial hr
  have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ k + 1 by omega)
  have hsub : k + 1 - r = (k - r) + 1 := by omega
  have hfac_sub : (k + 1 - r) * (k - r).factorial = (k + 1 - r).factorial := by
    rw [hsub, Nat.factorial_succ]
  calc
    k.choose r * (k + 1) * (r.factorial * (k - r).factorial)
        = (k.choose r * r.factorial * (k - r).factorial) * (k + 1) := by ring
    _ = k.factorial * (k + 1) := by rw [h1]
    _ = (k + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]
    _ = (k + 1).choose r * r.factorial * (k + 1 - r).factorial := h2.symm
    _ = (k + 1).choose r * r.factorial * ((k + 1 - r) * (k - r).factorial) := by rw [← hfac_sub]
    _ = (k + 1).choose r * (k + 1 - r) * (r.factorial * (k - r).factorial) := by ring

private theorem choose_mobius_step (N j rem : Nat) (h : rem + 1 ≤ N - j) :
    (N - j).choose (rem + 1) * (rem + 1) / (N - j) = (N - (j + 1)).choose rem := by
  have hpos : 0 < N - j := by omega
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  have hsub : N - j = (N - (j + 1)) + 1 := by omega
  have hfac_pos : 0 < rem.factorial * (N - j - (rem + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos rem) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have h2 := Nat.choose_mul_factorial_mul_factorial (show rem ≤ N - (j + 1) by omega)
  have hsub2 : N - (j + 1) - rem = N - j - (rem + 1) := by omega
  rw [hsub2] at h2
  calc
    (N - j).choose (rem + 1) * (rem + 1) * (rem.factorial * (N - j - (rem + 1)).factorial)
        = (N - j).choose (rem + 1) * ((rem + 1) * rem.factorial) * (N - j - (rem + 1)).factorial := by ring
    _ = (N - j).choose (rem + 1) * (rem + 1).factorial * (N - j - (rem + 1)).factorial := by
          rw [Nat.factorial_succ]
    _ = (N - j).factorial := h1
    _ = (N - j) * (N - (j + 1)).factorial := by rw [hsub, Nat.factorial_succ]
    _ = (N - j) * ((N - (j + 1)).choose rem * rem.factorial * (N - j - (rem + 1)).factorial) := by rw [← h2]
    _ = (N - (j + 1)).choose rem * (N - j) * (rem.factorial * (N - j - (rem + 1)).factorial) := by ring

private theorem fallEven_succ (d k m : Nat) :
    fallEven d (k + 1) (m + 1) = (d + 2 * k) * fallEven d k m := by
  induction m with
  | zero =>
    simp only [fallEven, Nat.one_mul, Nat.mul_one]
    omega
  | succ m ih =>
    conv_lhs => rw [fallEven]
    rw [ih]
    conv_rhs => rw [fallEven]
    rw [Nat.mul_assoc]
    congr 1; congr 1; omega

private theorem fallEven_step (d k r : Nat) (hr : r ≤ k) :
    fallEven d k (k - r) * (d + 2 * k) = fallEven d (k + 1) (k + 1 - r) := by
  have hsub : k + 1 - r = (k - r) + 1 := by omega
  rw [hsub, fallEven_succ, Nat.mul_comm]

/-! ## Section 2: Pure-`Nat` Laguerre Pair Evaluator (`buildLagNat`) -/

def lagCoeffNatGo (d r : Nat) :
    Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → List Int → Int × Int
  | _, _, _, _, ep, en, op, on_, [] =>
    (((ep + op : Nat) : Int) - ((en + on_ : Nat) : Int),
     ((ep + on_ : Nat) : Int) - ((en + op : Nat) : Int))
  | k, binom, fall, isOdd, ep, en, op, on_, a :: as =>
    let w := binom * fall
    let binom' := binom * (k + 1) / (k + 1 - r)
    let fall' := fall * (d + 2 * k)
    match a with
    | Int.ofNat n =>
      if isOdd then lagCoeffNatGo d r (k + 1) binom' fall' false ep en (op + n * w) on_ as
      else lagCoeffNatGo d r (k + 1) binom' fall' true (ep + n * w) en op on_ as
    | Int.negSucc n =>
      if isOdd then lagCoeffNatGo d r (k + 1) binom' fall' false ep en op (on_ + (n + 1) * w) as
      else lagCoeffNatGo d r (k + 1) binom' fall' true ep (en + (n + 1) * w) op on_ as

def buildLagNatGo (d : Nat) : Nat → Nat → Bool → List Int → List Int × List Int
  | _, _, _, [] => ([], [])
  | r, p2, rOdd, a :: as =>
    let (pRaw, qRaw) := lagCoeffNatGo d r r 1 1 rOdd 0 0 0 0 (a :: as)
    let (ps, qs) := buildLagNatGo d (r + 1) (2 * p2) (!rOdd) as
    let s2 : Int := if rOdd then -(p2 : Int) else (p2 : Int)
    (s2 * pRaw :: ps, s2 * qRaw :: qs)

def buildLagNat (d : Nat) (a : List Int) : List Int × List Int :=
  buildLagNatGo d 0 1 false a

def checkLagPairFast (d : Nat) (a P Q : List Int) : Bool :=
  let pq := buildLagNat d a
  (pq.1 == P) && (pq.2 == Q)

private theorem negOne_pow_of_mod (k : Nat) :
    (if (k % 2 == 1) = true then (-1 : ℝ) else 1) = (-1 : ℝ) ^ k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp [hm, pow_mul]
  · have hm : (2 * m + 1) % 2 = 1 := by omega
    simp [hm, pow_succ, pow_mul]

private theorem lagCoeffNatGo_spec (d r : Nat) :
    ∀ (as : List Int) (k ep en op on_ : Nat),
      r ≤ k →
      let res := lagCoeffNatGo d r k (k.choose r) (fallEven d k (k - r)) (k % 2 == 1) ep en op on_ as
      ((res.1 : Int) : ℝ) =
        (((ep : ℝ) + (op : ℝ)) - ((en : ℝ) + (on_ : ℝ))) +
          ∑ t ∈ Finset.range as.length,
            ((as.getD t 0 : Int) : ℝ) * (((k + t).choose r * fallEven d (k + t) (k + t - r) : Nat) : ℝ) ∧
      ((res.2 : Int) : ℝ) =
        (((ep : ℝ) + (on_ : ℝ)) - ((en : ℝ) + (op : ℝ))) +
          ∑ t ∈ Finset.range as.length,
            (-1 : ℝ) ^ (k + t) * ((as.getD t 0 : Int) : ℝ) *
              (((k + t).choose r * fallEven d (k + t) (k + t - r) : Nat) : ℝ) := by
  intro as
  induction as with
  | nil =>
    intro k ep en op on_ _
    simp only [lagCoeffNatGo, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
    push_cast
    exact ⟨by ring, by ring⟩
  | cons a rest ih =>
    intro k ep en op on_ hr
    have hch : k.choose r * (k + 1) / (k + 1 - r) = (k + 1).choose r := choose_mul_step k r hr
    have hfa : fallEven d k (k - r) * (d + 2 * k) = fallEven d (k + 1) (k + 1 - r) :=
      fallEven_step d k r hr
    have hsum1 :
        ∑ t ∈ Finset.range rest.length,
          ((rest.getD t 0 : Int) : ℝ) *
            (((k + 1 + t).choose r * fallEven d (k + 1 + t) (k + 1 + t - r) : Nat) : ℝ) =
        ∑ t ∈ Finset.range rest.length,
          (((a :: rest).getD (t + 1) 0 : Int) : ℝ) *
            (((k + (t + 1)).choose r * fallEven d (k + (t + 1)) (k + (t + 1) - r) : Nat) : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => by
        rw [List.getD_cons_succ, show k + 1 + t = k + (t + 1) by omega]
    have hsum2 :
        ∑ t ∈ Finset.range rest.length,
          (-1 : ℝ) ^ (k + 1 + t) * ((rest.getD t 0 : Int) : ℝ) *
            (((k + 1 + t).choose r * fallEven d (k + 1 + t) (k + 1 + t - r) : Nat) : ℝ) =
        ∑ t ∈ Finset.range rest.length,
          (-1 : ℝ) ^ (k + (t + 1)) * (((a :: rest).getD (t + 1) 0 : Int) : ℝ) *
            (((k + (t + 1)).choose r * fallEven d (k + (t + 1)) (k + (t + 1) - r) : Nat) : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => by
        rw [List.getD_cons_succ, show k + 1 + t = k + (t + 1) by omega]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hmod0 : (k % 2 == 1) = false := by simp [hk0]
      have hmod1 : ((k + 1) % 2 == 1) = true := by
        have : (k + 1) % 2 = 1 := by omega
        simp [this]
      have hpowk : (-1 : ℝ) ^ k = 1 := by
        have := negOne_pow_of_mod k; simp [hk0] at this; exact this.symm
      cases a with
      | ofNat n =>
        dsimp only [lagCoeffNatGo]
        rw [hmod0, hch, hfa]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Finset.sum_range_succ',
          Nat.add_zero, List.getD_cons_zero]
        have hrec := ih (k + 1) (ep + n * (k.choose r * fallEven d k (k - r))) en op on_ (by omega)
        rw [hmod1] at hrec
        rw [hrec.1, hrec.2, hsum1, hsum2, hpowk]
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        push_cast
        exact ⟨by ring, by ring⟩
      | negSucc n =>
        dsimp only [lagCoeffNatGo]
        rw [hmod0, hch, hfa]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Finset.sum_range_succ',
          Nat.add_zero, List.getD_cons_zero]
        have hrec := ih (k + 1) ep (en + (n + 1) * (k.choose r * fallEven d k (k - r))) op on_ (by omega)
        rw [hmod1] at hrec
        rw [hrec.1, hrec.2, hsum1, hsum2, hpowk]
        simp only [Int.cast_negSucc]
        push_cast
        exact ⟨by ring, by ring⟩
    · have hmod1 : (k % 2 == 1) = true := by simp [hk1]
      have hmod0 : ((k + 1) % 2 == 1) = false := by
        have : (k + 1) % 2 = 0 := by omega
        simp [this]
      have hpowk : (-1 : ℝ) ^ k = -1 := by
        have := negOne_pow_of_mod k; simp [hk1] at this; exact this.symm
      cases a with
      | ofNat n =>
        dsimp only [lagCoeffNatGo]
        rw [hmod1, hch, hfa]
        simp only [↓reduceIte, List.length_cons, Finset.sum_range_succ',
          Nat.add_zero, List.getD_cons_zero]
        have hrec := ih (k + 1) ep en (op + n * (k.choose r * fallEven d k (k - r))) on_ (by omega)
        rw [hmod0] at hrec
        rw [hrec.1, hrec.2, hsum1, hsum2, hpowk]
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        push_cast
        exact ⟨by ring, by ring⟩
      | negSucc n =>
        dsimp only [lagCoeffNatGo]
        rw [hmod1, hch, hfa]
        simp only [↓reduceIte, List.length_cons, Finset.sum_range_succ',
          Nat.add_zero, List.getD_cons_zero]
        have hrec := ih (k + 1) ep en op (on_ + (n + 1) * (k.choose r * fallEven d k (k - r))) (by omega)
        rw [hmod0] at hrec
        rw [hrec.1, hrec.2, hsum1, hsum2, hpowk]
        simp only [Int.cast_negSucc]
        push_cast
        exact ⟨by ring, by ring⟩

private theorem buildLagNatGo_eval (d : Nat) :
    ∀ (as : List Int) (r : Nat) (u : ℝ),
      let pq := buildLagNatGo d r (2 ^ r) (r % 2 == 1) as
      polyEvalR pq.1 u =
        ∑ i ∈ Finset.range as.length,
          (-1 : ℝ) ^ (r + i) * (2 : ℝ) ^ (r + i) *
            (∑ t ∈ Finset.range (as.length - i),
              ((as.getD (i + t) 0 : Int) : ℝ) *
                (((r + i + t).choose (r + i) * fallEven d (r + i + t) t : Nat) : ℝ)) * u ^ i ∧
      polyEvalR pq.2 u =
        ∑ i ∈ Finset.range as.length,
          (-1 : ℝ) ^ (r + i) * (2 : ℝ) ^ (r + i) *
            (∑ t ∈ Finset.range (as.length - i),
              (-1 : ℝ) ^ (r + i + t) * ((as.getD (i + t) 0 : Int) : ℝ) *
                (((r + i + t).choose (r + i) * fallEven d (r + i + t) t : Nat) : ℝ)) * u ^ i := by
  intro as
  induction as with
  | nil =>
    intro r u
    simp [buildLagNatGo, polyEvalR]
  | cons a rest ih =>
    intro r u
    have hcoeff := lagCoeffNatGo_spec d r (a :: rest) r 0 0 0 0 le_rfl
    rw [Nat.choose_self, Nat.sub_self, show fallEven d r 0 = 1 by rfl] at hcoeff
    have hrec := ih (r + 1) u
    have hpow2 : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
    have hodd : (!(r % 2 == 1)) = ((r + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h, Nat.add_mod]
    have hs2 : ((if (r % 2 == 1) = true then -((2 ^ r : Nat) : Int) else ((2 ^ r : Nat) : Int) : Int) : ℝ) =
        (-1 : ℝ) ^ r * (2 : ℝ) ^ r := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · have hp : (-1 : ℝ) ^ r = 1 := by have := negOne_pow_of_mod r; simp [h] at this; exact this.symm
        simp [h, hp]
      · have hp : (-1 : ℝ) ^ r = -1 := by have := negOne_pow_of_mod r; simp [h] at this; exact this.symm
        simp [h, hp]
    dsimp only [buildLagNatGo]
    rw [hpow2, hodd]
    simp only [polyEvalR, Int.cast_mul, hs2, hrec.1, hrec.2, hcoeff.1, hcoeff.2]
    simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero, pow_zero, mul_one]
    constructor
    · rw [add_comm, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : rest.length + 1 - (i + 1) = rest.length - i := by omega
        have hidx : r + 1 + i = r + (i + 1) := by omega
        rw [hsub, hidx, pow_succ']
        have hinner :
            ∑ t ∈ Finset.range (rest.length - i),
              ((rest.getD (i + t) 0 : Int) : ℝ) *
                (((r + (i + 1) + t).choose (r + (i + 1)) * fallEven d (r + (i + 1) + t) t : Nat) : ℝ) =
            ∑ t ∈ Finset.range (rest.length - i),
              (((a :: rest).getD (i + 1 + t) 0 : Int) : ℝ) *
                (((r + (i + 1) + t).choose (r + (i + 1)) * fallEven d (r + (i + 1) + t) t : Nat) : ℝ) := by
          refine Finset.sum_congr rfl fun t _ => by
            rw [show i + 1 + t = (i + t) + 1 by omega, List.getD_cons_succ]
        rw [hinner]; ring
      · simp only [Nat.cast_zero, add_zero, sub_zero, zero_add, Nat.add_sub_cancel_left, Nat.sub_self]
    · rw [add_comm, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : rest.length + 1 - (i + 1) = rest.length - i := by omega
        have hidx : r + 1 + i = r + (i + 1) := by omega
        rw [hsub, hidx, pow_succ']
        have hinner :
            ∑ t ∈ Finset.range (rest.length - i),
              (-1 : ℝ) ^ (r + (i + 1) + t) * ((rest.getD (i + t) 0 : Int) : ℝ) *
                (((r + (i + 1) + t).choose (r + (i + 1)) * fallEven d (r + (i + 1) + t) t : Nat) : ℝ) =
            ∑ t ∈ Finset.range (rest.length - i),
              (-1 : ℝ) ^ (r + (i + 1) + t) * (((a :: rest).getD (i + 1 + t) 0 : Int) : ℝ) *
                (((r + (i + 1) + t).choose (r + (i + 1)) * fallEven d (r + (i + 1) + t) t : Nat) : ℝ) := by
          refine Finset.sum_congr rfl fun t _ => by
            rw [show i + 1 + t = (i + t) + 1 by omega, List.getD_cons_succ]
        rw [hinner]; ring
      · simp only [Nat.cast_zero, add_zero, sub_zero, zero_add, Nat.add_sub_cancel_left, Nat.sub_self]

private theorem polyEvalR_scaledLaguerreI_sum (d k : Nat) (u : ℝ) :
    polyEvalR (scaledLaguerreI d k) u =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((k.choose r * fallEven d k (k - r) : Nat) : ℝ) * u ^ r := by
  rw [polyEvalR_eq_sum]
  have hlen : (scaledLaguerreI d k).length = k + 1 := by simp [scaledLaguerreI]
  rw [hlen]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt : r < k + 1 := Finset.mem_range.mp hr
  have hget : (scaledLaguerreI d k).getD r 0 =
      let coeff : Int := (2 ^ r * Nat.choose k r * fallEven d k (k - r) : Nat)
      if r % 2 == 0 then coeff else -coeff := by
    simp only [scaledLaguerreI, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr_lt, Option.map_some, Option.getD_some]
  rw [hget]
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have hp : (-1 : ℝ) ^ r = 1 := by have := negOne_pow_of_mod r; simp [h] at this; exact this.symm
    simp only [h, beq_self_eq_true, ↓reduceIte, hp]
    push_cast; ring
  · have hp : (-1 : ℝ) ^ r = -1 := by have := negOne_pow_of_mod r; simp [h] at this; exact this.symm
    simp only [h, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hp]
    push_cast; ring

private theorem sum_upper_tri {N : Nat} (f : Nat → Nat → ℝ) :
    ∑ r ∈ Finset.range N, ∑ t ∈ Finset.range (N - r), f r (r + t) =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (k + 1), f r k := by
  calc
    ∑ r ∈ Finset.range N, ∑ t ∈ Finset.range (N - r), f r (r + t)
        = ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range N, if r ≤ k then f r k else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrN : r < N := Finset.mem_range.mp hr
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun t _ => r + t)
            (fun t ht => by
              have := Finset.mem_range.mp ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun k hk => by
              rcases Finset.mem_filter.mp hk with ⟨hkN, hrk⟩
              have := Finset.mem_range.mp hkN
              exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun _ _ => rfl)
    _ = ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, if r ≤ k then f r k else 0 :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (k + 1), f r k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          rw [← Finset.sum_filter]
          have hflt : (Finset.range N).filter (fun r => r ≤ k) = Finset.range (k + 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hflt]

private theorem polyEvalR_buildLaguerreComb_sum (d : Nat) (alt : Bool) (a : List Int) (u : ℝ) :
    polyEvalR (buildLaguerreComb d alt a) u =
      ∑ k ∈ Finset.range a.length,
        (if alt then (-1 : ℝ) ^ k else 1) * ((a.getD k 0 : Int) : ℝ) *
          polyEvalR (scaledLaguerreI d k) u := by
  unfold buildLaguerreComb
  have haux : ∀ (k0 : Nat) (xs : List Int),
      polyEvalR (buildLaguerreCombAux d alt k0 xs) u =
        ∑ i ∈ Finset.range xs.length,
          (if alt then (-1 : ℝ) ^ (k0 + i) else 1) * ((xs.getD i 0 : Int) : ℝ) *
            polyEvalR (scaledLaguerreI d (k0 + i)) u := by
    intro k0 xs
    induction xs generalizing k0 with
    | nil => simp [buildLaguerreCombAux, polyEvalR]
    | cons c cs ih =>
      simp only [buildLaguerreCombAux, polyEvalR_add, polyEvalR_scale, ih (k0 + 1),
        List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [show k0 + 1 + i = k0 + (i + 1) by omega]
      · cases alt
        · simp
        · rcases Nat.mod_two_eq_zero_or_one k0 with h | h
          · have hp : (-1 : ℝ) ^ k0 = 1 := by have := negOne_pow_of_mod k0; simp [h] at this; exact this.symm
            simp [h, hp]
          · have hp : (-1 : ℝ) ^ k0 = -1 := by have := negOne_pow_of_mod k0; simp [h] at this; exact this.symm
            simp [h, hp]
  simpa using haux 0 a

theorem polyEvalR_buildLagNat (d : Nat) (a : List Int) (u : ℝ) :
    polyEvalR (buildLagNat d a).1 u = polyEvalR (buildLaguerreComb d false a) u ∧
    polyEvalR (buildLagNat d a).2 u = polyEvalR (buildLaguerreComb d true a) u := by
  unfold buildLagNat
  have h := buildLagNatGo_eval d a 0 u
  simp only [pow_zero, Nat.zero_mod, show (0 == 1) = false by decide, Nat.zero_add] at h
  rw [polyEvalR_buildLaguerreComb_sum d false a u, polyEvalR_buildLaguerreComb_sum d true a u]
  constructor
  · rw [h.1]
    have hmul :
        ∑ i ∈ Finset.range a.length,
          (-1 : ℝ) ^ i * (2 : ℝ) ^ i *
            (∑ t ∈ Finset.range (a.length - i),
              ((a.getD (i + t) 0 : Int) : ℝ) *
                (((i + t).choose i * fallEven d (i + t) t : Nat) : ℝ)) * u ^ i =
        ∑ i ∈ Finset.range a.length,
          ∑ t ∈ Finset.range (a.length - i),
            ((a.getD (i + t) 0 : Int) : ℝ) *
              ((-1 : ℝ) ^ i * (2 : ℝ) ^ i *
                (((i + t).choose i * fallEven d (i + t) ((i + t) - i) : Nat) : ℝ) * u ^ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by rw [Nat.add_sub_cancel_left]; ring
    rw [hmul, sum_upper_tri (N := a.length) (fun r k =>
      ((a.getD k 0 : Int) : ℝ) *
        ((-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((k.choose r * fallEven d k (k - r) : Nat) : ℝ) * u ^ r))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [polyEvalR_scaledLaguerreI_sum, ← Finset.mul_sum]
    simp
  · rw [h.2]
    have hmul :
        ∑ i ∈ Finset.range a.length,
          (-1 : ℝ) ^ i * (2 : ℝ) ^ i *
            (∑ t ∈ Finset.range (a.length - i),
              (-1 : ℝ) ^ (i + t) * ((a.getD (i + t) 0 : Int) : ℝ) *
                (((i + t).choose i * fallEven d (i + t) t : Nat) : ℝ)) * u ^ i =
        ∑ i ∈ Finset.range a.length,
          ∑ t ∈ Finset.range (a.length - i),
            ((-1 : ℝ) ^ (i + t) * ((a.getD (i + t) 0 : Int) : ℝ)) *
              ((-1 : ℝ) ^ i * (2 : ℝ) ^ i *
                (((i + t).choose i * fallEven d (i + t) ((i + t) - i) : Nat) : ℝ) * u ^ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by rw [Nat.add_sub_cancel_left]; ring
    rw [hmul, sum_upper_tri (N := a.length) (fun r k =>
      ((-1 : ℝ) ^ k * ((a.getD k 0 : Int) : ℝ)) *
        ((-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((k.choose r * fallEven d k (k - r) : Nat) : ℝ) * u ^ r))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [polyEvalR_scaledLaguerreI_sum, ← Finset.mul_sum]
    simp

/-! ## Section 3: Pure-`Nat` Direct Shift-Scale Transform (`polyShiftScaleNat`) -/

def shiftCoeffNatGo (r u0Num u0Den : Nat) :
    Nat → Nat → Nat → Nat → Nat → List Int → Int
  | _, _, _, pos, neg, [] => (pos : Int) - (neg : Int)
  | k, binom, uNumPow, pos, neg, c :: cs =>
    let w := binom * uNumPow
    let binom' := binom * (r + k + 1) / (k + 1)
    let uNumPow' := uNumPow * u0Num
    match c with
    | Int.ofNat n =>
      shiftCoeffNatGo r u0Num u0Den (k + 1) binom' uNumPow' (pos * u0Den + n * w) (neg * u0Den) cs
    | Int.negSucc n =>
      shiftCoeffNatGo r u0Num u0Den (k + 1) binom' uNumPow' (pos * u0Den) (neg * u0Den + (n + 1) * w) cs

def polyShiftScaleNatGo (u0Num u0Den sc : Nat) : Nat → Nat → List Int → List Int
  | _, _, [] => []
  | r, scPow, c :: cs =>
    let coeff := (scPow : Int) * shiftCoeffNatGo r u0Num u0Den 0 1 1 0 0 (c :: cs)
    coeff :: polyShiftScaleNatGo u0Num u0Den sc (r + 1) (scPow * (u0Den * sc)) cs

def polyShiftScaleNat (P : List Int) (u0Num u0Den sc : Nat) : List Int :=
  polyShiftScaleNatGo u0Num u0Den sc 0 1 P

private theorem shiftCoeffNatGo_spec (r u0Num u0Den : Nat) :
    ∀ (cs : List Int) (k pos neg : Nat),
      ((shiftCoeffNatGo r u0Num u0Den k ((r + k).choose r) (u0Num ^ k) pos neg cs : Int) : ℝ) =
        ((pos : ℝ) - (neg : ℝ)) * (u0Den : ℝ) ^ cs.length +
          ∑ t ∈ Finset.range cs.length,
            ((cs.getD t 0 : Int) : ℝ) * (((r + k + t).choose r : Nat) : ℝ) *
              (u0Num : ℝ) ^ (k + t) * (u0Den : ℝ) ^ (cs.length - 1 - t) := by
  intro cs
  induction cs with
  | nil =>
    intro k pos neg
    simp [shiftCoeffNatGo]
  | cons c rest ih =>
    intro k pos neg
    have hch : (r + k).choose r * (r + k + 1) / (k + 1) = (r + (k + 1)).choose r := by
      have := choose_mul_step (r + k) r (by omega)
      simpa [show r + k + 1 - r = k + 1 by omega, show r + k + 1 = r + (k + 1) by omega] using this
    have hpow : u0Num ^ k * u0Num = u0Num ^ (k + 1) := (pow_succ u0Num k).symm
    have hsum :
        ∑ t ∈ Finset.range rest.length,
          ((rest.getD t 0 : Int) : ℝ) * (((r + (k + 1) + t).choose r : Nat) : ℝ) *
            (u0Num : ℝ) ^ (k + 1 + t) * (u0Den : ℝ) ^ (rest.length - 1 - t) =
        ∑ t ∈ Finset.range rest.length,
          (((c :: rest).getD (t + 1) 0 : Int) : ℝ) * (((r + k + (t + 1)).choose r : Nat) : ℝ) *
            (u0Num : ℝ) ^ (k + (t + 1)) * (u0Den : ℝ) ^ (rest.length + 1 - 1 - (t + 1)) := by
      refine Finset.sum_congr rfl fun t _ => by
        rw [List.getD_cons_succ, show r + (k + 1) + t = r + k + (t + 1) by omega,
            show k + 1 + t = k + (t + 1) by omega,
            show rest.length + 1 - 1 - (t + 1) = rest.length - 1 - t by omega]
    cases c with
    | ofNat n =>
      dsimp only [shiftCoeffNatGo]
      rw [hch, hpow, ih (k + 1), hsum]
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD_cons_zero,
        Nat.add_sub_cancel, Nat.sub_zero, pow_succ, Int.ofNat_eq_natCast, Int.cast_natCast]
      push_cast; ring
    | negSucc n =>
      dsimp only [shiftCoeffNatGo]
      rw [hch, hpow, ih (k + 1), hsum]
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD_cons_zero,
        Nat.add_sub_cancel, Nat.sub_zero, pow_succ, Int.cast_negSucc]
      push_cast; ring

private theorem polyShiftScaleNatGo_eval (u0Num u0Den sc : Nat) :
    ∀ (cs : List Int) (r : Nat) (y : ℝ),
      polyEvalR (polyShiftScaleNatGo u0Num u0Den sc r ((u0Den * sc) ^ r) cs) y =
        ∑ i ∈ Finset.range cs.length,
          ((u0Den : ℝ) * (sc : ℝ)) ^ (r + i) *
            (∑ t ∈ Finset.range (cs.length - i),
              ((cs.getD (i + t) 0 : Int) : ℝ) * (((r + i + t).choose (r + i) : Nat) : ℝ) *
                (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (cs.length - i - 1 - t)) * y ^ i := by
  intro cs
  induction cs with
  | nil =>
    intro r y
    simp [polyShiftScaleNatGo, polyEvalR]
  | cons c rest ih =>
    intro r y
    have hcoeff := shiftCoeffNatGo_spec r u0Num u0Den (c :: rest) 0 0 0
    simp only [Nat.add_zero, Nat.choose_self, pow_zero, Nat.cast_zero, sub_self, zero_mul,
      zero_add, List.length_cons, Nat.add_sub_cancel] at hcoeff
    have hpow : (u0Den * sc) ^ r * (u0Den * sc) = (u0Den * sc) ^ (r + 1) := (pow_succ _ _).symm
    dsimp only [polyShiftScaleNatGo]
    rw [hpow, polyEvalR, ih (r + 1) y, Int.cast_mul, hcoeff]
    simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero, pow_zero,
      mul_one, Nat.add_sub_cancel]
    rw [add_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : rest.length + 1 - (i + 1) = rest.length - i := by omega
      have hidx : r + 1 + i = r + (i + 1) := by omega
      rw [hsub, hidx, pow_succ']
      have hinner :
          ∑ t ∈ Finset.range (rest.length - i),
            ((rest.getD (i + t) 0 : Int) : ℝ) * (((r + (i + 1) + t).choose (r + (i + 1)) : Nat) : ℝ) *
              (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (rest.length - i - 1 - t) =
          ∑ t ∈ Finset.range (rest.length - i),
            (((c :: rest).getD (i + 1 + t) 0 : Int) : ℝ) *
              (((r + (i + 1) + t).choose (r + (i + 1)) : Nat) : ℝ) *
              (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (rest.length - i - 1 - t) := by
        refine Finset.sum_congr rfl fun t _ => by
          rw [show i + 1 + t = (i + t) + 1 by omega, List.getD_cons_succ]
      rw [hinner]; ring
    · push_cast
      simp only [Nat.zero_add]

theorem polyEvalR_shiftScaleNat (P : List Int) (u0Num u0Den sc : Nat) (hden : 0 < u0Den) (y : ℝ) :
    polyEvalR (polyShiftScaleNat P u0Num u0Den sc) y =
      (u0Den : ℝ) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) / (u0Den : ℝ)) := by
  unfold polyShiftScaleNat
  have h := polyShiftScaleNatGo_eval u0Num u0Den sc P 0 y
  simp only [pow_zero, Nat.zero_add] at h
  rw [h, polyEvalR_eq_sum, Finset.mul_sum]
  have hmul :
      ∑ i ∈ Finset.range P.length,
        ((u0Den : ℝ) * (sc : ℝ)) ^ i *
          (∑ t ∈ Finset.range (P.length - i),
            ((P.getD (i + t) 0 : Int) : ℝ) * (((i + t).choose i : Nat) : ℝ) *
              (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (P.length - i - 1 - t)) * y ^ i =
      ∑ i ∈ Finset.range P.length,
        ∑ t ∈ Finset.range (P.length - i),
          ((P.getD (i + t) 0 : Int) : ℝ) * (u0Den : ℝ) ^ (P.length - 1 - (i + t)) *
            ((((i + t).choose i : Nat) : ℝ) * ((u0Den : ℝ) * (sc : ℝ) * y) ^ i *
              (u0Num : ℝ) ^ ((i + t) - i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.add_sub_cancel_left, show P.length - i - 1 - t = P.length - 1 - (i + t) by omega, mul_pow]
    ring
  rw [hmul, sum_upper_tri (N := P.length) (fun r k =>
    ((P.getD k 0 : Int) : ℝ) * (u0Den : ℝ) ^ (P.length - 1 - k) *
      (((k.choose r : Nat) : ℝ) * ((u0Den : ℝ) * (sc : ℝ) * y) ^ r * (u0Num : ℝ) ^ (k - r)))]
  have hdenR : (u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < P.length := Finset.mem_range.mp hk
  rw [← Finset.mul_sum]
  have hbinom :
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : Nat) : ℝ) * ((u0Den : ℝ) * (sc : ℝ) * y) ^ r * (u0Num : ℝ) ^ (k - r) =
      ((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) ^ k := by
    rw [add_comm (u0Num : ℝ), add_pow]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hbinom, div_pow]
  have hpow : (u0Den : ℝ) ^ (P.length - 1) = (u0Den : ℝ) ^ (P.length - 1 - k) * (u0Den : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp [pow_ne_zero k hdenR]

/-! ## Section 4: Pure-`Nat` Direct Left-Half Möbius Transform (`polyMobiusNat`) -/

def binomNatGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | rem + 1, i, cur => binomNatGo n rem (i + 1) (cur * (n - i) / (i + 1))

def mobiusCoeffNatGo (N u0Num u0Den : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List Int → Int
  | 0, _, _, _, pos, neg, [] => (pos : Int) - (neg : Int)
  | 0, _, binom, uNumPow, pos, neg, c :: _ =>
    let w := binom * uNumPow
    match c with
    | Int.ofNat n => ((pos * u0Den + n * w : Nat) : Int) - ((neg * u0Den : Nat) : Int)
    | Int.negSucc n => ((pos * u0Den : Nat) : Int) - ((neg * u0Den + (n + 1) * w : Nat) : Int)
  | rem + 1, j, binom, uNumPow, pos, neg, c :: cs =>
    let w := binom * uNumPow
    let binom' := binom * (rem + 1) / (N - j)
    let uNumPow' := uNumPow * u0Num
    match c with
    | Int.ofNat n =>
      mobiusCoeffNatGo N u0Num u0Den rem (j + 1) binom' uNumPow' (pos * u0Den + n * w) (neg * u0Den) cs
    | Int.negSucc n =>
      mobiusCoeffNatGo N u0Num u0Den rem (j + 1) binom' uNumPow' (pos * u0Den) (neg * u0Den + (n + 1) * w) cs
  | _, _, _, _, pos, neg, [] => (pos : Int) - (neg : Int)

def polyMobiusNatGo (N u0Num u0Den : Nat) (P : List Int) : Nat → Nat → List Int
  | 0, uDenPow => [(uDenPow : Int) * mobiusCoeffNatGo N u0Num u0Den 0 0 (binomNatGo N 0 0 1) 1 0 0 P]
  | r + 1, uDenPow =>
    let coeff := (uDenPow : Int) * mobiusCoeffNatGo N u0Num u0Den (r + 1) 0 (binomNatGo N (r + 1) 0 1) 1 0 0 P
    coeff :: polyMobiusNatGo N u0Num u0Den P r (uDenPow * u0Den)

def polyMobiusNat (P : List Int) (u0Num u0Den : Nat) : List Int :=
  match P with
  | [] => []
  | _ => (polyMobiusNatGo (P.length - 1) u0Num u0Den P (P.length - 1) 1).reverse

private theorem binomNatGo_spec (n : Nat) :
    ∀ (rem i : Nat), i + rem ≤ n → binomNatGo n rem i (n.choose i) = n.choose (i + rem) := by
  intro rem
  induction rem with
  | zero => intro i _; simp [binomNatGo]
  | succ rem ih =>
    intro i hi
    dsimp only [binomNatGo]
    have hstep : n.choose i * (n - i) / (i + 1) = n.choose (i + 1) := by
      refine Nat.div_eq_of_eq_mul_left (Nat.succ_pos i) ?_
      exact (Nat.choose_succ_right_eq n i).symm
    rw [hstep, ih (i + 1) (by omega), show i + 1 + rem = i + (rem + 1) by omega]

private theorem mobiusCoeffNatGo_spec (N u0Num u0Den : Nat) :
    ∀ (rem j pos neg : Nat) (cs : List Int),
      j + rem ≤ N →
      rem < cs.length →
      ((mobiusCoeffNatGo N u0Num u0Den rem j ((N - j).choose rem) (u0Num ^ j) pos neg cs : Int) : ℝ) =
        ((pos : ℝ) - (neg : ℝ)) * (u0Den : ℝ) ^ (rem + 1) +
          ∑ t ∈ Finset.range (rem + 1),
            ((cs.getD t 0 : Int) : ℝ) * (((N - (j + t)).choose (rem - t) : Nat) : ℝ) *
              (u0Num : ℝ) ^ (j + t) * (u0Den : ℝ) ^ (rem - t) := by
  intro rem
  induction rem with
  | zero =>
    intro j pos neg cs _ hlen
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      cases c with
      | ofNat n =>
        simp only [mobiusCoeffNatGo, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.add_zero, Nat.sub_zero, List.getD_cons_zero, pow_zero, pow_one, mul_one,
          Int.ofNat_eq_natCast, Int.cast_natCast]
        push_cast; ring
      | negSucc n =>
        simp only [mobiusCoeffNatGo, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.add_zero, Nat.sub_zero, List.getD_cons_zero, pow_zero, pow_one, mul_one,
          Int.cast_negSucc]
        push_cast; ring
  | succ rem ih =>
    intro j pos neg cs hle hlen
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      have hch : (N - j).choose (rem + 1) * (rem + 1) / (N - j) = (N - (j + 1)).choose rem :=
        choose_mobius_step N j rem (by omega)
      have hpow : u0Num ^ j * u0Num = u0Num ^ (j + 1) := (pow_succ u0Num j).symm
      have hsum :
          ∑ t ∈ Finset.range (rem + 1),
            ((rest.getD t 0 : Int) : ℝ) * (((N - (j + 1 + t)).choose (rem - t) : Nat) : ℝ) *
              (u0Num : ℝ) ^ (j + 1 + t) * (u0Den : ℝ) ^ (rem - t) =
          ∑ t ∈ Finset.range (rem + 1),
            (((c :: rest).getD (t + 1) 0 : Int) : ℝ) *
              (((N - (j + (t + 1))).choose (rem + 1 - (t + 1)) : Nat) : ℝ) *
              (u0Num : ℝ) ^ (j + (t + 1)) * (u0Den : ℝ) ^ (rem + 1 - (t + 1)) := by
        refine Finset.sum_congr rfl fun t _ => by
          rw [List.getD_cons_succ, show j + 1 + t = j + (t + 1) by omega,
              show rem + 1 - (t + 1) = rem - t by omega]
      cases c with
      | ofNat n =>
        dsimp only [mobiusCoeffNatGo]
        rw [hch, hpow, ih (j + 1) _ _ rest (by omega) (by simp at hlen; omega), hsum]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, Nat.sub_zero, List.getD_cons_zero, pow_succ,
          Int.ofNat_eq_natCast, Int.cast_natCast]
        push_cast; ring
      | negSucc n =>
        dsimp only [mobiusCoeffNatGo]
        rw [hch, hpow, ih (j + 1) _ _ rest (by omega) (by simp at hlen; omega), hsum]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, Nat.sub_zero, List.getD_cons_zero, pow_succ, Int.cast_negSucc]
        push_cast; ring

private theorem polyMobiusNatGo_len (N u0Num u0Den : Nat) (P : List Int) :
    ∀ (r uDenPow : Nat), (polyMobiusNatGo N u0Num u0Den P r uDenPow).length = r + 1 := by
  intro r
  induction r with
  | zero => intro _; simp [polyMobiusNatGo]
  | succ r ih => intro _; simp [polyMobiusNatGo, ih]

private theorem polyMobiusNatGo_getD (N u0Num u0Den : Nat) (P : List Int) :
    ∀ (r d0 i : Nat),
      i ≤ r →
      (polyMobiusNatGo N u0Num u0Den P r (u0Den ^ d0)).getD i 0 =
        ((u0Den ^ (d0 + i) : Nat) : Int) *
          mobiusCoeffNatGo N u0Num u0Den (r - i) 0 (binomNatGo N (r - i) 0 1) 1 0 0 P := by
  intro r
  induction r with
  | zero =>
    intro d0 i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp [polyMobiusNatGo]
  | succ r ih =>
    intro d0 i hi
    cases i with
    | zero => simp [polyMobiusNatGo]
    | succ i' =>
      dsimp only [polyMobiusNatGo]
      rw [List.getD_cons_succ, show u0Den ^ d0 * u0Den = u0Den ^ (d0 + 1) by rw [pow_succ]]
      rw [ih (d0 + 1) i' (by omega)]
      rw [show d0 + 1 + i' = d0 + (i' + 1) by omega, show r + 1 - (i' + 1) = r - i' by omega]

theorem polyEvalR_mobiusNat (P : List Int) (u0Num u0Den : Nat) (hden : 0 < u0Den)
    {t : ℝ} (ht : 0 ≤ t) :
    polyEvalR (polyMobiusNat P u0Num u0Den) t =
      ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) * t) / ((u0Den : ℝ) * (1 + t))) := by
  cases P with
  | nil => simp [polyMobiusNat, polyEvalR]
  | cons c0 cs =>
    set P := c0 :: cs
    set N := P.length - 1
    have hP_len : P.length = N + 1 := by simp [P, N]
    unfold polyMobiusNat
    rw [polyEvalR_eq_sum]
    have hgo_len : (polyMobiusNatGo N u0Num u0Den P N 1).length = N + 1 :=
      polyMobiusNatGo_len N u0Num u0Den P N 1
    rw [List.length_reverse, hgo_len]
    have hterm :
        ∑ r ∈ Finset.range (N + 1),
          (((polyMobiusNatGo N u0Num u0Den P N 1).reverse.getD r 0 : Int) : ℝ) * t ^ r =
        ∑ r ∈ Finset.range (N + 1),
          ∑ j ∈ Finset.range (r + 1),
            ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
              (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (N - j) * t ^ r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
      have hrev : (polyMobiusNatGo N u0Num u0Den P N 1).reverse.getD r 0 =
          (polyMobiusNatGo N u0Num u0Den P N 1).getD (N - r) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by omega), hgo_len, show N + 1 - 1 - r = N - r by omega]
      rw [hrev]
      have hget := polyMobiusNatGo_getD N u0Num u0Den P N 0 (N - r) (by omega)
      simp only [pow_zero, Nat.zero_add, show N - (N - r) = r by omega] at hget
      rw [hget]
      have hbin : binomNatGo N r 0 1 = N.choose r := by
        simpa using binomNatGo_spec N r 0 (by omega)
      rw [hbin]
      have hmc := mobiusCoeffNatGo_spec N u0Num u0Den r 0 0 0 P (by omega) (by omega)
      simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, sub_self, zero_mul, zero_add] at hmc
      rw [Int.cast_mul, hmc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
      have hpowD : (u0Den : ℝ) ^ (N - r) * (u0Den : ℝ) ^ (r - j) = (u0Den : ℝ) ^ (N - j) := by
        rw [← pow_add, show N - r + (r - j) = N - j by omega]
      push_cast
      calc
        (u0Den : ℝ) ^ (N - r) *
            (((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
              (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (r - j)) * t ^ r
            = ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
                (u0Num : ℝ) ^ j * ((u0Den : ℝ) ^ (N - r) * (u0Den : ℝ) ^ (r - j)) * t ^ r := by ring
        _ = ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
              (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (N - j) * t ^ r := by rw [hpowD]
    rw [hterm]
    rw [← sum_upper_tri (N := N + 1) (fun j r =>
      ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
        (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (N - j) * t ^ r)]
    rw [polyEvalR_eq_sum, hP_len, Finset.mul_sum]
    have hden_pos : (0 : ℝ) < (u0Den : ℝ) * (1 + t) := mul_pos (by exact_mod_cast hden) (by linarith)
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hsub : N + 1 - j = (N - j) + 1 := by omega
    rw [hsub]
    have hinner :
        ∑ m ∈ Finset.range ((N - j) + 1),
          ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (j + m - j) : Nat) : ℝ) *
            (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (N - j) * t ^ (j + m) =
        ((P.getD j 0 : Int) : ℝ) * ((u0Num : ℝ) * t) ^ j * (u0Den : ℝ) ^ (N - j) *
          (∑ m ∈ Finset.range ((N - j) + 1),
            t ^ m * (1 : ℝ) ^ ((N - j) - m) * (((N - j).choose m : Nat) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by
        rw [Nat.add_sub_cancel_left, pow_add, mul_pow, one_pow, mul_one]; ring
    rw [hinner, ← add_pow, add_comm t 1, div_pow, mul_pow, mul_pow]
    have hpow : (u0Den : ℝ) ^ N = (u0Den : ℝ) ^ (N - j) * (u0Den : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjN]
    have hpow1 : (1 + t) ^ N = (1 + t) ^ (N - j) * (1 + t) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjN]
    have hden_ne : ((u0Den : ℝ) * (1 + t)) ^ j ≠ 0 := pow_ne_zero j hden_pos.ne'
    rw [mul_pow] at hden_ne
    rw [hpow, hpow1]
    have hmul_j : ((u0Den : ℝ) * (1 + t)) ^ j = (u0Den : ℝ) ^ j * (1 + t) ^ j := mul_pow _ _ _
    rw [hmul_j]
    field_simp [hden_ne]

/-! ## Section 5: Master Soundness Theorem (`checkCeCertFastI_sound`) -/

structure CeCertFastI where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int
  P : List Int
  Q : List Int
  wP : SosWitnessI
  wQR : SosWitnessI
  wQL : SosWitnessI

private theorem pi_gt_ce_fast : ((15707963 : ℝ) / 5000000) < Real.pi := by
  have h := Real.pi_gt_d20
  linarith

/-- **Fast Pure-`Nat` Master Soundness Theorem**: verifies `P, Q` once against `a`, then reuses
literal `c.P, c.Q` across the three pure-`Nat` SOS checks. -/
theorem checkCeCertFastI_sound (c : CeCertFastI) (gNum gDen : Nat)
    (hpos : (0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.scP && 0 < c.scQ &&
             0 < gDen && 0 < c.a.length && 0 < c.P.headD 0 && 0 < c.Q.headD 0) = true)
    (hlag : checkLagPairFast c.d c.a c.P c.Q = true)
    (hchkP : checkSosI (polyScaleI (-1) (polyShiftScaleNat c.P c.u0Num c.u0Den c.scP)) c.wP = true)
    (hchkQR : checkSosI (polyShiftScaleNat c.Q c.u0Num c.u0Den c.scQ) c.wQR = true)
    (hchkQL : checkSosI (polyMobiusNat c.Q c.u0Num c.u0Den) c.wQL = true)
    (hbound : decide (c.u0Num ^ c.d * 5000000 ^ c.d * (c.P.headD 0).toNat ^ 2 * gDen ^ c.d ≤
                      c.u0Den ^ c.d * 31415926 ^ c.d * (c.Q.headD 0).toNat ^ 2 * gNum ^ c.d) = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos hbound
  rcases hpos with ⟨⟨⟨⟨⟨⟨⟨⟨hd, hu0N⟩, hu0D⟩, hscP⟩, hscQ⟩, hgD⟩, haLen⟩, hP0_pos⟩, hQ0_pos⟩
  simp only [checkLagPairFast, Bool.and_eq_true, beq_iff_eq] at hlag
  rcases hlag with ⟨hP_eq_list, hQ_eq_list⟩
  let coeffs : Fin c.a.length → ℝ := fun i =>
    ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
  let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
  have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
  have hP_eq : ∀ u : ℝ,
      ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
        polyEvalR c.P u := fun u => by
    rw [← hP_eq_list, (polyEvalR_buildLagNat c.d c.a u).1, polyEvalR_buildLaguerreComb hd false c.a u]
    refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
  have hQ_eq : ∀ u : ℝ,
      ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
        polyEvalR c.Q u := fun u => by
    rw [← hQ_eq_list, (polyEvalR_buildLagNat c.d c.a u).2, polyEvalR_buildLaguerreComb hd true c.a u]
    refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
  set P0 := c.P.headD 0
  set Q0 := c.Q.headD 0
  have hP0_val : polyEvalR c.P 0 = (P0 : ℝ) := by
    cases hP : c.P with
    | nil => simp [P0, hP, polyEvalR]
    | cons a as => simp [P0, hP, polyEvalR]
  have hQ0_val : polyEvalR c.Q 0 = (Q0 : ℝ) := by
    cases hQ : c.Q with
    | nil => simp [Q0, hQ, polyEvalR]
    | cons a as => simp [Q0, hQ, polyEvalR]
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
    rw [polyEvalR_scale, polyEvalR_shiftScaleNat c.P c.u0Num c.u0Den c.scP hu0D y] at hsos
    have harg : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y) / (c.u0Den : ℝ) = u := by
      have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
      have hscPR_ne : (c.scP : ℝ) ≠ 0 := hscPR.ne'
      simp only [y, u0]
      field_simp [hu0DR, hscPR_ne]
      ring
    rw [harg] at hsos
    have hpow_pos : (0 : ℝ) < (c.u0Den : ℝ) ^ (c.P.length - 1) :=
      pow_pos (by exact_mod_cast hu0D) _
    have hneg : 0 ≤ -(polyEvalR c.P u) := by
      simp only [Int.cast_neg, Int.cast_one] at hsos
      have : 0 ≤ (c.u0Den : ℝ) ^ (c.P.length - 1) * -(polyEvalR c.P u) := by linarith
      exact nonneg_of_mul_nonneg_right this hpow_pos
    linarith
  have hQ_ge : ∀ u : ℝ, 0 ≤ u →
      0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
    intro u hu
    rw [hQ_eq u]
    by_cases hge : u0 ≤ u
    · let y : ℝ := (u - u0) / (c.scQ : ℝ)
      have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
      have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
      have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
      rw [polyEvalR_shiftScaleNat c.Q c.u0Num c.u0Den c.scQ hu0D y] at hsos
      have harg : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scQ : ℝ) * y) / (c.u0Den : ℝ) = u := by
        have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
        have hscQR_ne : (c.scQ : ℝ) ≠ 0 := hscQR.ne'
        simp only [y, u0]
        field_simp [hu0DR, hscQR_ne]
        ring
      rw [harg] at hsos
      exact nonneg_of_mul_nonneg_right hsos (pow_pos (by exact_mod_cast hu0D) _)
    · have hu_lt : u < u0 := not_le.mp hge
      let t : ℝ := u / (u0 - u)
      have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
      have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
      rw [polyEvalR_mobiusNat c.Q c.u0Num c.u0Den hu0D ht_nn] at hsos
      have harg : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u := by
        have h1t : 1 + t ≠ 0 := by linarith
        have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
        have h1 : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u0 * t / (1 + t) := by
          dsimp only [u0]; field_simp [hu0DR, h1t]
        rw [h1]
        have hsub : u0 - u ≠ 0 := by linarith
        rw [div_eq_iff h1t]
        dsimp only [t]
        field_simp [hsub]
        ring
      rw [harg] at hsos
      have hden_pos : (0 : ℝ) < ((c.u0Den : ℝ) * (1 + t)) ^ (c.Q.length - 1) :=
        pow_pos (mul_pos (by exact_mod_cast hu0D) (by linarith)) _
      exact nonneg_of_mul_nonneg_right hsos hden_pos
  have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
  obtain ⟨v, hv_ne, hv_le⟩ := cohn_elkies_upperTriangular hd R hR_upper' hdiag coeffs hu0_pos
    (by rw [hP_eq, hP0_val]; exact hP0R)
    (by rw [hQ_eq, hQ0_val]; exact hQ0R)
    hP_le hQ_ge
  rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
  have hprimal_eq : primalSq R v 0 =
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
    unfold primalSq
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Pi.zero_apply, add_zero]
    exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
      have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
      rw [hR_upper' i j hij, zero_mul]).symm
  refine ⟨v, hv_ne, ?_⟩
  rw [← hprimal_eq]
  have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _
  refine hv_le.trans (mul_le_mul_of_nonneg_right ?_ hdet_nn)
  have hP0_eq : (P0.toNat : ℝ) = (P0 : ℝ) := by
    have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
    exact_mod_cast this
  have hQ0_eq : (Q0.toNat : ℝ) = (Q0 : ℝ) := by
    have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
    exact_mod_cast this
  have hpi : ((15707963 : ℝ) / 5000000) < Real.pi := pi_gt_ce_fast
  have hRHS_nn : 0 ≤ (gNum : ℝ) / (gDen : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow_le :
      ((u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
        ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
    have h2pi : (31415926 : ℝ) / 5000000 < 2 * Real.pi := by linarith
    have hu0_2pi : u0 / (2 * Real.pi) ≤ (c.u0Num : ℝ) * 5000000 / ((c.u0Den : ℝ) * 31415926) := by
      have h1 : u0 / (2 * Real.pi) ≤ u0 / ((31415926 : ℝ) / 5000000) :=
        div_le_div_of_nonneg_left hu0_pos.le (by positivity) h2pi.le
      refine h1.trans_eq ?_
      simp only [u0]
      have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
      field_simp [hu0DR]
    have hrpow :
        (((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d = ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hP0R.le hQ0R.le)]
      have hdR : (c.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hmul : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := div_mul_cancel₀ 2 hdR
      rw [hmul, Real.rpow_two]
    rw [mul_pow, hrpow]
    have hstep1 :
        (u0 / (2 * Real.pi)) ^ c.d * ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) ≤
          ((c.u0Num : ℝ) * 5000000 / ((c.u0Den : ℝ) * 31415926)) ^ c.d *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hu0_pos.le (by positivity)) hu0_2pi c.d)
        (sq_nonneg _)
    refine hstep1.trans ?_
    have hboundR :
        ((c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
          ((c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
      exact_mod_cast hbound
    push_cast at hboundR
    rw [hP0_eq, hQ0_eq] at hboundR
    have hu0DR : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0D
    have hgDR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgD
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (mul_pos (pow_pos hu0DR _) (by positivity)) (sq_pos_of_pos hQ0R))
        (pow_pos hgDR _)]
    linarith
  have hd_ne : c.d ≠ 0 := Nat.ne_of_gt hd
  by_contra hlt
  push Not at hlt
  have hstrict :
      ((gNum : ℝ) / (gDen : ℝ)) ^ c.d <
        ((u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d :=
    pow_lt_pow_left₀ hlt hRHS_nn hd_ne
  linarith

/-! ## Section 6: Zero-Redundancy Slim Verifier (`CeCertSlimI` — omits `P`, `Q`, and `R`) -/

structure SosWitnessSlimI where
  M : Nat
  A : List Int
  B : List Int
  N : List Nat

def intLeBool : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

private theorem intLeBool_sound (x y : Int) (h : intLeBool x y = true) : (x : ℝ) ≤ (y : ℝ) := by
  have hle : x ≤ y := by
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
      | negSucc b => cases h
    | negSucc a =>
      cases y with
      | ofNat b => exact le_trans (Int.negSucc_le_zero a) (Int.ofNat_nonneg b)
      | negSucc b =>
        have hba : b ≤ a := Nat.le_of_ble_eq_true h
        omega
  exact_mod_cast hle

def polyAllNonnegI : List Int → Bool
  | [] => true
  | y :: ys => intLeBool 0 y && polyAllNonnegI ys

private theorem polyEvalR_nonneg_of_allNonneg : ∀ ys : List Int,
    polyAllNonnegI ys = true → ∀ z : ℝ, 0 ≤ z → 0 ≤ polyEvalR ys z
  | [], _, _, _ => le_rfl
  | y :: ys, h, z, hz => by
      simp only [polyAllNonnegI, Bool.and_eq_true] at h
      simp only [polyEvalR]
      have h1 : (0 : ℝ) ≤ (y : ℝ) := by simpa using intLeBool_sound 0 y h.1
      have h2 := polyEvalR_nonneg_of_allNonneg ys h.2 z hz
      nlinarith

def polyLeListI : List Int → List Int → Bool
  | [], ys => polyAllNonnegI ys
  | x :: xs, ys =>
    match ys with
    | [] => intLeBool x 0 && polyLeListI xs []
    | y :: ys' => intLeBool x y && polyLeListI xs ys'

private theorem polyEvalR_le_of_polyLeListI : ∀ (p q : List Int),
    polyLeListI p q = true → ∀ z : ℝ, 0 ≤ z → polyEvalR p z ≤ polyEvalR q z
  | [], ys, h, z, hz => by
      simp only [polyEvalR]
      exact polyEvalR_nonneg_of_allNonneg ys h z hz
  | x :: xs, [], h, z, hz => by
      simp only [polyLeListI, Bool.and_eq_true] at h
      simp only [polyEvalR]
      have h1 : (x : ℝ) ≤ 0 := by simpa using intLeBool_sound x 0 h.1
      have h2 := polyEvalR_le_of_polyLeListI xs [] h.2 z hz
      simp only [polyEvalR] at h2
      nlinarith
  | x :: xs, y :: ys', h, z, hz => by
      simp only [polyLeListI, Bool.and_eq_true] at h
      simp only [polyEvalR]
      have h1 : (x : ℝ) ≤ (y : ℝ) := intLeBool_sound x y h.1
      have h2 := polyEvalR_le_of_polyLeListI xs ys' h.2 z hz
      nlinarith

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private def splitIntList : List Int → List Nat × List Nat
  | [] => ([], [])
  | .ofNat n :: xs => let (p, q) := splitIntList xs; (n :: p, 0 :: q)
  | .negSucc n :: xs => let (p, q) := splitIntList xs; (0 :: p, (n + 1) :: q)

private def packNat (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + B * packNat B as

private def unpackNat (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % B) :: unpackNat B n (v / B)

private def polyAddNat : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddNat as bs

private def polyScaleNat (c : Nat) (p : List Nat) : List Nat :=
  p.map (fun a => c * a)

private def polyMulNat : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, q => polyAddNat (polyScaleNat a q) (0 :: polyMulNat as q)

private def checkNegLe (M : Nat) : List Nat → List Int → Bool
  | [], ys => polyAllNonnegI ys
  | _ :: _, [] => true
  | q :: qs, y :: ys =>
    (match y with
     | .ofNat _ => true
     | .negSucc f => Nat.ble (M * (f + 1)) q) &&
    checkNegLe M qs ys

private def checkScaledDiffLe (M : Nat) : List Nat → List Nat → List Int → Bool
  | [], qs, ys => checkNegLe M qs ys
  | p :: ps, qs, ys =>
    match qs, ys with
    | [], [] => Nat.beq p 0 && checkScaledDiffLe M ps [] []
    | q :: qs', [] => Nat.ble p q && checkScaledDiffLe M ps qs' []
    | [], y :: ys' =>
      (match y with
       | .ofNat f => Nat.ble p (M * f)
       | .negSucc f => Nat.beq p 0 && Nat.beq (M * (f + 1)) 0) &&
      checkScaledDiffLe M ps [] ys'
    | q :: qs', y :: ys' =>
      (match y with
       | .ofNat f => Nat.ble p (q + M * f)
       | .negSucc f => Nat.ble (p + M * (f + 1)) q) &&
      checkScaledDiffLe M ps qs' ys'

private theorem polyEvalR_ofNat_add (p q : List Nat) (x : ℝ) :
    polyEvalR (polyOfNat (polyAddNat p q)) x =
      polyEvalR (polyOfNat p) x + polyEvalR (polyOfNat q) x := by
  induction p generalizing q with
  | nil => simp [polyAddNat, polyOfNat, polyEvalR]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat, polyOfNat, polyEvalR]
    | cons b bs =>
      simp only [polyAddNat, polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast,
        Int.cast_natCast]
      have h := ih bs
      simp only [polyOfNat] at h
      push_cast
      rw [h]; ring

private theorem polyEvalR_ofNat_scale (c : Nat) (p : List Nat) (x : ℝ) :
    polyEvalR (polyOfNat (polyScaleNat c p)) x = (c : ℝ) * polyEvalR (polyOfNat p) x := by
  induction p with
  | nil => simp [polyScaleNat, polyOfNat, polyEvalR]
  | cons a as ih =>
    simp only [polyScaleNat, polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast,
      Int.cast_natCast]
    simp only [polyScaleNat, polyOfNat] at ih
    push_cast
    rw [ih]; ring

private theorem polyEvalR_ofNat_mul (p q : List Nat) (x : ℝ) :
    polyEvalR (polyOfNat (polyMulNat p q)) x =
      polyEvalR (polyOfNat p) x * polyEvalR (polyOfNat q) x := by
  induction p with
  | nil => simp [polyMulNat, polyOfNat, polyEvalR]
  | cons a as ih =>
    rw [polyMulNat, polyEvalR_ofNat_add, polyEvalR_ofNat_scale]
    simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast,
      Nat.cast_zero, zero_add]
    simp only [polyOfNat] at ih
    rw [ih]; ring

private theorem polyEvalR_splitIntList (p : List Int) (x : ℝ) :
    polyEvalR (polyOfNat (splitIntList p).1) x - polyEvalR (polyOfNat (splitIntList p).2) x =
      polyEvalR p x := by
  induction p with
  | nil => simp [splitIntList, polyOfNat, polyEvalR]
  | cons a as ih =>
    cases a with
    | ofNat n =>
      simp only [splitIntList, polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast,
        Int.cast_natCast, Nat.cast_zero, zero_add]
      simp only [polyOfNat] at ih
      rw [← ih]; ring
    | negSucc n =>
      simp only [splitIntList, polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast,
        Int.cast_natCast, Nat.cast_zero, zero_add, Int.cast_negSucc]
      simp only [polyOfNat] at ih
      push_cast
      rw [← ih]; ring

private theorem splitIntList_length (p : List Int) :
    (splitIntList p).1.length = p.length ∧ (splitIntList p).2.length = p.length := by
  induction p with
  | nil => simp [splitIntList]
  | cons a as ih =>
    cases a <;> simp [splitIntList, ih.1, ih.2]

private theorem packNat_add (B : Nat) (p q : List Nat) :
    packNat B (polyAddNat p q) = packNat B p + packNat B q := by
  induction p generalizing q with
  | nil => simp [polyAddNat, packNat]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat, packNat]
    | cons b bs => simp only [polyAddNat, packNat, ih bs]; ring

private theorem packNat_scale (B c : Nat) (p : List Nat) :
    packNat B (polyScaleNat c p) = c * packNat B p := by
  induction p with
  | nil => simp [polyScaleNat, packNat]
  | cons a as ih => simp only [polyScaleNat, List.map_cons, packNat]; simp only [polyScaleNat] at ih; rw [ih]; ring

private theorem packNat_mul (B : Nat) (p q : List Nat) :
    packNat B (polyMulNat p q) = packNat B p * packNat B q := by
  induction p with
  | nil => simp [polyMulNat, packNat]
  | cons a as ih => simp only [polyMulNat, packNat_add, packNat_scale, packNat, ih]; ring

private theorem packNat_append_zeros (B : Nat) (p : List Nat) (k : Nat) :
    packNat B (p ++ List.replicate k 0) = packNat B p := by
  induction p with
  | nil =>
    simp only [List.nil_append, packNat]
    induction k with
    | zero => rfl
    | succ k ihk => simp [List.replicate_succ, packNat, ihk]
  | cons a as ih => simp [packNat, ih]

private theorem sumNat_add (p q : List Nat) :
    sumNat (polyAddNat p q) = sumNat p + sumNat q := by
  induction p generalizing q with
  | nil => simp [polyAddNat, sumNat]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat, sumNat]
    | cons b bs => simp only [polyAddNat, sumNat, ih bs]; omega

private theorem sumNat_scale (c : Nat) (p : List Nat) :
    sumNat (polyScaleNat c p) = c * sumNat p := by
  induction p with
  | nil => simp [polyScaleNat, sumNat]
  | cons a as ih => simp only [polyScaleNat, List.map_cons, sumNat]; simp only [polyScaleNat] at ih; rw [ih]; ring

private theorem sumNat_mul (p q : List Nat) :
    sumNat (polyMulNat p q) = sumNat p * sumNat q := by
  induction p with
  | nil => simp [polyMulNat, sumNat]
  | cons a as ih => simp only [polyMulNat, sumNat_add, sumNat_scale, sumNat, ih]; ring

private theorem mem_le_sumNat {p : List Nat} {c : Nat} (hc : c ∈ p) : c ≤ sumNat p := by
  induction p with
  | nil => cases hc
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · simp only [sumNat]; omega
    · have := ih h; simp only [sumNat]; omega

private theorem length_polyAddNat_le (p q : List Nat) :
    (polyAddNat p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAddNat]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat]
    | cons b bs =>
      simp only [polyAddNat, List.length_cons]
      have := ih bs
      omega

private theorem length_polyMulNat_le (p q : List Nat) :
    (polyMulNat p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [polyMulNat]
  | cons a as ih =>
    simp only [polyMulNat, List.length_cons]
    have h1 := length_polyAddNat_le (polyScaleNat a q) (0 :: polyMulNat as q)
    have h2 : (polyScaleNat a q).length = q.length := by simp [polyScaleNat]
    simp only [List.length_cons, h2] at h1
    omega

private theorem unpackNat_zero (B n : Nat) :
    unpackNat B n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unpackNat, List.replicate_succ, ih]

private theorem unpackNat_packNat (B : Nat) (hB : 0 < B) :
    ∀ (n : Nat) (r : List Nat), (∀ c ∈ r, c < B) → r.length ≤ n →
      unpackNat B n (packNat B r) = r ++ List.replicate (n - r.length) 0 := by
  intro n
  induction n with
  | zero =>
    intro r _ hlen
    cases r with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro r hlt hlen
    cases r with
    | nil =>
      simp only [packNat, List.length_nil, Nat.sub_zero, List.nil_append]
      exact unpackNat_zero B (n + 1)
    | cons c rs =>
      have hc : c < B := hlt c (List.mem_cons_self ..)
      have hrs : ∀ x ∈ rs, x < B := fun x hx => hlt x (List.mem_cons_of_mem c hx)
      have hlen' : rs.length ≤ n := by simp at hlen; omega
      have hmod : (c + B * packNat B rs) % B = c := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      have hdiv : (c + B * packNat B rs) / B = packNat B rs := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add]
      simp only [packNat, unpackNat, hmod, hdiv, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.cons_append]
      rw [ih rs hrs hlen']

private theorem polyEvalR_ofNat_append_zeros (p : List Nat) (k : Nat) (x : ℝ) :
    polyEvalR (polyOfNat (p ++ List.replicate k 0)) x = polyEvalR (polyOfNat p) x := by
  have h : polyOfNat (p ++ List.replicate k 0) = polyOfNat p ++ List.replicate k 0 := by
    simp [polyOfNat, List.map_append, List.map_replicate]
  rw [h, polyEvalR_append_zeros]

private theorem checkNegLe_sound (M : Nat) (qs : List Nat) (ys : List Int)
    (h : checkNegLe M qs ys = true) :
    ∀ z : ℝ, 0 ≤ z → -(polyEvalR (polyOfNat qs) z) ≤ (M : ℝ) * polyEvalR ys z := by
  induction qs generalizing ys with
  | nil =>
    intro z hz
    simp only [polyOfNat, List.map_nil, polyEvalR, neg_zero]
    exact mul_nonneg (Nat.cast_nonneg M) (polyEvalR_nonneg_of_allNonneg ys h z hz)
  | cons q qs' ih =>
    intro z hz
    cases ys with
    | nil =>
      simp only [polyEvalR, mul_zero]
      have := polyEvalR_ofNat_nonneg (q :: qs') hz
      linarith
    | cons y ys' =>
      simp only [checkNegLe, Bool.and_eq_true] at h
      have htail := ih ys' h.2 z hz
      simp only [polyOfNat] at htail
      simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast]
      cases y with
      | ofNat f =>
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hmf : (0 : ℝ) ≤ (M : ℝ) * (f : ℝ) := by positivity
        nlinarith
      | negSucc f =>
        have hle : M * (f + 1) ≤ q := Nat.le_of_ble_eq_true h.1
        have hleR : (M : ℝ) * ((f : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hle
        simp only [Int.cast_negSucc]
        push_cast
        nlinarith

private theorem checkScaledDiffLe_sound (M : Nat) (ps qs : List Nat) (ys : List Int)
    (h : checkScaledDiffLe M ps qs ys = true) :
    ∀ z : ℝ, 0 ≤ z →
      polyEvalR (polyOfNat ps) z - polyEvalR (polyOfNat qs) z ≤ (M : ℝ) * polyEvalR ys z := by
  induction ps generalizing qs ys with
  | nil =>
    intro z hz
    simp only [polyOfNat, List.map_nil, polyEvalR, zero_sub]
    exact checkNegLe_sound M qs ys h z hz
  | cons p ps' ih =>
    intro z hz
    cases qs with
    | nil =>
      cases ys with
      | nil =>
        simp only [checkScaledDiffLe, Bool.and_eq_true] at h
        have hp0 : p = 0 := Nat.eq_of_beq_eq_true h.1
        have htail := ih [] [] h.2 z hz
        simp only [polyOfNat, List.map_nil, polyEvalR, sub_zero, mul_zero] at htail
        simp only [polyOfNat, List.map_cons, List.map_nil, polyEvalR, hp0, Int.ofNat_eq_natCast,
          sub_zero, mul_zero]
        push_cast
        nlinarith
      | cons y ys' =>
        simp only [checkScaledDiffLe, Bool.and_eq_true] at h
        have htail := ih [] ys' h.2 z hz
        simp only [polyOfNat, List.map_nil, polyEvalR, sub_zero] at htail
        simp only [polyOfNat, List.map_cons, List.map_nil, polyEvalR, Int.ofNat_eq_natCast,
          Int.cast_natCast, sub_zero]
        cases y with
        | ofNat f =>
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have hle : p ≤ M * f := Nat.le_of_ble_eq_true h.1
          have hleR : (p : ℝ) ≤ (M : ℝ) * (f : ℝ) := by exact_mod_cast hle
          nlinarith
        | negSucc f =>
          simp only [Bool.and_eq_true] at h
          have hp0 : p = 0 := Nat.eq_of_beq_eq_true h.1.1
          have hmf0 : M * (f + 1) = 0 := Nat.eq_of_beq_eq_true h.1.2
          have hmfR : (M : ℝ) * ((f : ℝ) + 1) = 0 := by exact_mod_cast hmf0
          simp only [hp0, Nat.cast_zero, Int.cast_negSucc]
          push_cast
          nlinarith
    | cons q qs' =>
      cases ys with
      | nil =>
        simp only [checkScaledDiffLe, Bool.and_eq_true] at h
        have hle : p ≤ q := Nat.le_of_ble_eq_true h.1
        have hleR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
        have htail := ih qs' [] h.2 z hz
        simp only [polyOfNat, polyEvalR, mul_zero] at htail
        simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast,
          mul_zero]
        nlinarith
      | cons y ys' =>
        simp only [checkScaledDiffLe, Bool.and_eq_true] at h
        have htail := ih qs' ys' h.2 z hz
        simp only [polyOfNat] at htail
        simp only [polyOfNat, List.map_cons, polyEvalR, Int.ofNat_eq_natCast, Int.cast_natCast]
        cases y with
        | ofNat f =>
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have hle : p ≤ q + M * f := Nat.le_of_ble_eq_true h.1
          have hleR : (p : ℝ) ≤ (q : ℝ) + (M : ℝ) * (f : ℝ) := by exact_mod_cast hle
          nlinarith
        | negSucc f =>
          have hle : p + M * (f + 1) ≤ q := Nat.le_of_ble_eq_true h.1
          have hleR : (p : ℝ) + (M : ℝ) * ((f : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hle
          simp only [Int.cast_negSucc]
          push_cast
          nlinarith

private def packBinAux (B : Nat) : Nat → Nat → List Nat → Nat × List Nat
  | _, 0, xs => (0, xs)
  | _, 1, x :: xs => (x, xs)
  | _, 1, [] => (0, [])
  | 0, _, xs => (0, xs)
  | fuel + 1, n, xs =>
    let h := n / 2
    let (lo, xs1) := packBinAux B fuel h xs
    let (hi, xs2) := packBinAux B fuel (n - h) xs1
    (lo + Nat.pow B h * hi, xs2)

private def packNatBin (B : Nat) (xs : List Nat) : Nat :=
  (packBinAux B 16 xs.length xs).1

private def unpackBinAux (B : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | _, 0, _, tail => tail
  | _, 1, v, tail => (v % B) :: tail
  | 0, _, _, tail => tail
  | fuel + 1, n, v, tail =>
    let h := n / 2
    let bh := Nat.pow B h
    let tail1 := unpackBinAux B fuel (n - h) (v / bh) tail
    unpackBinAux B fuel h (v % bh) tail1

private def unpackNatBin (B n v : Nat) : List Nat :=
  unpackBinAux B 16 n v []

private theorem packNat_append (B : Nat) (p q : List Nat) :
    packNat B (p ++ q) = packNat B p + B ^ p.length * packNat B q := by
  induction p with
  | nil => simp [packNat]
  | cons a as ih =>
    simp only [List.cons_append, packNat, ih, List.length_cons, pow_succ']
    ring

private theorem packBinAux_eq (B : Nat) :
    ∀ (fuel n : Nat) (xs : List Nat),
      n ≤ 2 ^ fuel → n ≤ xs.length →
      (packBinAux B fuel n xs).1 = packNat B (xs.take n) ∧
      (packBinAux B fuel n xs).2 = xs.drop n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n xs hn hlen
    have hn1 : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases hn1 with rfl | rfl
    · simp [packBinAux, packNat]
    · cases xs with
      | nil => simp at hlen
      | cons x rest => simp [packBinAux, packNat]
  | succ f ih =>
    intro n xs hn hlen
    match n with
    | 0 => simp [packBinAux, packNat]
    | 1 =>
      cases xs with
      | nil => simp at hlen
      | cons x rest => simp [packBinAux, packNat]
    | m + 2 =>
      set h := (m + 2) / 2
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
      have hh : h ≤ 2 ^ f := by omega
      have hr : m + 2 - h ≤ 2 ^ f := by omega
      have ⟨h1a, h1b⟩ := ih h xs hh (by omega)
      have ⟨h2a, h2b⟩ := ih (m + 2 - h) (xs.drop h) hr (by simp; omega)
      have hstep : packBinAux B (f + 1) (m + 2) xs =
          let (lo, xs1) := packBinAux B f h xs
          let (hi, xs2) := packBinAux B f (m + 2 - h) xs1
          (lo + Nat.pow B h * hi, xs2) := rfl
      rw [hstep]; dsimp only
      rw [h1a, h1b, h2a, h2b]
      have htake : xs.take (m + 2) = xs.take h ++ (xs.drop h).take (m + 2 - h) := by
        conv_lhs => rw [show m + 2 = h + (m + 2 - h) by omega]
        exact List.take_add
      have hlen_t : (xs.take h).length = h := by simp; omega
      refine ⟨?_, ?_⟩
      · rw [htake, packNat_append, hlen_t, Nat.pow_eq]
      · rw [List.drop_drop, show h + (m + 2 - h) = m + 2 by omega]

private theorem packNatBin_eq (B : Nat) (xs : List Nat) (h : xs.length ≤ 65536) :
    packNatBin B xs = packNat B xs := by
  unfold packNatBin
  have h1 := (packBinAux_eq B 16 xs.length xs (by omega) le_rfl).1
  simpa using h1

private theorem unpackNat_add (B : Nat) :
    ∀ (h m v : Nat),
      unpackNat B (h + m) v = unpackNat B h (v % B ^ h) ++ unpackNat B m (v / B ^ h) := by
  intro h
  induction h with
  | zero => intro m v; simp [unpackNat]
  | succ h' ih =>
    intro m v
    rw [show h' + 1 + m = (h' + m) + 1 by omega]
    simp only [unpackNat, List.cons_append]
    have hmod : v % B ^ (h' + 1) % B = v % B := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hdiv1 : v % B ^ (h' + 1) / B = (v / B) % B ^ h' := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdiv2 : v / B ^ (h' + 1) = (v / B) / B ^ h' := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hmod, hdiv1, hdiv2, ih m (v / B)]

private theorem unpackBinAux_eq (B : Nat) :
    ∀ (fuel n v : Nat) (tail : List Nat),
      n ≤ 2 ^ fuel →
      unpackBinAux B fuel n v tail = unpackNat B n v ++ tail := by
  intro fuel
  induction fuel with
  | zero =>
    intro n v tail hn
    have hn1 : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases hn1 with rfl | rfl
    · simp [unpackBinAux, unpackNat]
    · simp [unpackBinAux, unpackNat]
  | succ f ih =>
    intro n v tail hn
    match n with
    | 0 => simp [unpackBinAux, unpackNat]
    | 1 => simp [unpackBinAux, unpackNat]
    | m + 2 =>
      set h := (m + 2) / 2
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
      have hh : h ≤ 2 ^ f := by omega
      have hr : m + 2 - h ≤ 2 ^ f := by omega
      have hstep : unpackBinAux B (f + 1) (m + 2) v tail =
          unpackBinAux B f h (v % Nat.pow B h) (unpackBinAux B f (m + 2 - h) (v / Nat.pow B h) tail) := rfl
      rw [hstep]
      rw [ih (m + 2 - h) (v / Nat.pow B h) tail hr]
      rw [ih h (v % Nat.pow B h) _ hh]
      rw [← List.append_assoc, Nat.pow_eq, ← unpackNat_add B h (m + 2 - h) v]
      rw [show h + (m + 2 - h) = m + 2 by omega]

private theorem unpackNatBin_eq (B n v : Nat) (hn : n ≤ 65536) :
    unpackNatBin B n v = unpackNat B n v := by
  unfold unpackNatBin
  simpa using unpackBinAux_eq B 16 n v [] (by omega)

private theorem unpackNat_len (B : Nat) : ∀ (m v : Nat), (unpackNat B m v).length = m
  | 0, _ => rfl
  | m + 1, v => by simp [unpackNat, unpackNat_len B m (v / B)]

private theorem polyAddNat_getD (p q : List Nat) (r : Nat) :
    (polyAddNat p q).getD r 0 = p.getD r 0 + q.getD r 0 := by
  induction p generalizing q r with
  | nil => simp [polyAddNat]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat]
    | cons b bs =>
      cases r with
      | zero => simp [polyAddNat]
      | succ r' => simpa [polyAddNat] using ih bs r'

private theorem polyScaleNat_getD (c : Nat) (p : List Nat) (r : Nat) :
    (polyScaleNat c p).getD r 0 = c * p.getD r 0 := by
  induction p generalizing r with
  | nil => simp [polyScaleNat]
  | cons a as ih =>
    cases r with
    | zero => simp [polyScaleNat]
    | succ r' => simpa [polyScaleNat] using ih r'

private theorem polyMulNat_getD (p q : List Nat) (r : Nat) :
    (polyMulNat p q).getD r 0 = ∑ j ∈ Finset.range (r + 1), p.getD j 0 * q.getD (r - j) 0 := by
  induction p generalizing r with
  | nil => simp [polyMulNat]
  | cons a as ih =>
    rw [polyMulNat, polyAddNat_getD, polyScaleNat_getD]
    cases r with
    | zero => simp
    | succ r' =>
      rw [List.getD_cons_succ, ih r']
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, List.getD_cons_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        rw [List.getD_cons_succ, show r' + 1 - (j + 1) = r' - j by omega]

private theorem unpackNat_packNat_getD (B : Nat) (hB : 0 < B) :
    ∀ (m : Nat) (r : List Nat), (∀ c ∈ r, c < B) →
      ∀ k < m, (unpackNat B m (packNat B r)).getD k 0 = r.getD k 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ hk; omega
  | succ m' ih =>
    intro r hlt k hk
    cases r with
    | nil =>
      simp only [packNat, unpackNat, Nat.zero_mod, Nat.zero_div]
      cases k with
      | zero => simp
      | succ k' =>
        rw [List.getD_cons_succ]
        have := ih [] (by simp) k' (by omega)
        simpa [packNat] using this
    | cons c rs =>
      have hc : c < B := hlt c (List.mem_cons_self ..)
      have hrs : ∀ x ∈ rs, x < B := fun x hx => hlt x (List.mem_cons_of_mem c hx)
      have hmod : (c + B * packNat B rs) % B = c := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      have hdiv : (c + B * packNat B rs) / B = packNat B rs := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add]
      simp only [packNat, unpackNat, hmod, hdiv]
      cases k with
      | zero => simp
      | succ k' =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih rs hrs k' (by omega)

private theorem unpack_mul_getD (B m : Nat) (p q : List Nat)
    (hB : sumNat p * sumNat q < B) (hm : m ≤ 65536) (hp : p.length ≤ 65536) (hq : q.length ≤ 65536)
    (k : Nat) (hk : k < m) :
    (unpackNatBin B m (packNatBin B p * packNatBin B q)).getD k 0 =
      ∑ j ∈ Finset.range (k + 1), p.getD j 0 * q.getD (k - j) 0 := by
  have hBpos : 0 < B := by omega
  rw [packNatBin_eq B p hp, packNatBin_eq B q hq, unpackNatBin_eq B m _ hm, ← packNat_mul]
  rw [unpackNat_packNat_getD B hBpos m (polyMulNat p q) (fun c hc =>
    lt_of_le_of_lt (mem_le_sumNat hc) (by rw [sumNat_mul]; exact hB)) k hk]
  exact polyMulNat_getD p q k

def checkSosSlimI (F : List Int) (w : SosWitnessSlimI) : Bool :=
  Nat.blt 0 w.M &&
  (if w.N.isEmpty then
     polyLeListI [] F
   else if !Nat.ble (w.A.length + w.B.length + w.N.length) 32768 then
     false
   else
     let (ap, an) := splitIntList w.A
     let (bp, bn) := splitIntList w.B
     let sA := sumNat ap + sumNat an
     let sB := sumNat bp + sumNat bn
     let B1 := sA * sA + sB * sB + 1
     let mAB := if Nat.ble w.A.length w.B.length then w.B.length else w.A.length
     let len1 := mAB + mAB
     let pap := packNatBin B1 ap
     let pan := packNatBin B1 an
     let pbp := packNatBin B1 bp
     let pbn := packNatBin B1 bn
     let pos1 := unpackNatBin B1 len1 (pap * pap + pan * pan + pbp * pbp + pbn * pbn)
     let neg1 := unpackNatBin B1 len1 (2 * (pap * pan + pbp * pbn))
     let sN := sumNat w.N
     let B2 := (sA * sA + sB * sB) * sN + 1
     let len2 := len1 + w.N.length
     let pN := packNatBin B2 w.N
     let lhsP := unpackNatBin B2 len2 (packNatBin B2 pos1 * pN)
     let lhsN := unpackNatBin B2 len2 (packNatBin B2 neg1 * pN)
     checkScaledDiffLe w.M lhsP lhsN F)

theorem checkSosSlimI_sound (F : List Int) (w : SosWitnessSlimI) (hchk : checkSosSlimI F w = true) :
    ∀ y : ℝ, 0 ≤ y → 0 ≤ polyEvalR F y := by
  unfold checkSosSlimI at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hM_blt, hbody⟩
  have hM : 0 < w.M := Nat.le_of_ble_eq_true hM_blt
  intro y hy
  by_cases hempty : w.N.isEmpty = true
  · simp only [hempty, ↓reduceIte] at hbody
    have hle := polyEvalR_le_of_polyLeListI [] F hbody y hy
    simpa [polyEvalR] using hle
  · have hf : w.N.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hbody
    cases hsz : Nat.ble (w.A.length + w.B.length + w.N.length) 32768 with
    | false => simp [hsz] at hbody
    | true =>
    have hsz_le : w.A.length + w.B.length + w.N.length ≤ 32768 := Nat.le_of_ble_eq_true hsz
    simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    set ap := (splitIntList w.A).1
    set an := (splitIntList w.A).2
    set bp := (splitIntList w.B).1
    set bn := (splitIntList w.B).2
    set sA := sumNat ap + sumNat an
    set sB := sumNat bp + sumNat bn
    set B1 := sA * sA + sB * sB + 1
    set mAB := if Nat.ble w.A.length w.B.length then w.B.length else w.A.length
    set len1 := mAB + mAB
    set pos1Poly := polyAddNat (polyAddNat (polyMulNat ap ap) (polyMulNat an an))
                               (polyAddNat (polyMulNat bp bp) (polyMulNat bn bn))
    set neg1Poly := polyScaleNat 2 (polyAddNat (polyMulNat ap an) (polyMulNat bp bn))
    have hB1_pos : 0 < B1 := Nat.succ_pos _
    have hlenA := splitIntList_length w.A
    have hlenB := splitIntList_length w.B
    have hmAB_A : w.A.length ≤ mAB := by
      dsimp only [mAB]; split <;> rename_i h
      · exact Nat.le_of_ble_eq_true h
      · exact le_rfl
    have hmAB_B : w.B.length ≤ mAB := by
      dsimp only [mAB]; split <;> rename_i h
      · exact le_rfl
      · have : ¬(w.A.length ≤ w.B.length) := fun hle => h (Nat.ble_eq_true_of_le hle)
        omega
    have hmAB_le : mAB ≤ w.A.length + w.B.length := by
      dsimp only [mAB]; split <;> omega
    have hlen1_le : len1 ≤ 65536 := by dsimp only [len1]; omega
    have hlen2_le : len1 + w.N.length ≤ 65536 := by dsimp only [len1]; omega
    have hap : ap.length = w.A.length := hlenA.1
    have hanL : an.length = w.A.length := hlenA.2
    have hbp : bp.length = w.B.length := hlenB.1
    have hbnL : bn.length = w.B.length := hlenB.2
    have hap_le : ap.length ≤ 65536 := by omega
    have han_le : an.length ≤ 65536 := by omega
    have hbp_le : bp.length ≤ 65536 := by omega
    have hbn_le : bn.length ≤ 65536 := by omega
    have hN_le : w.N.length ≤ 65536 := by omega
    rw [packNatBin_eq B1 ap hap_le, packNatBin_eq B1 an han_le,
        packNatBin_eq B1 bp hbp_le, packNatBin_eq B1 bn hbn_le,
        unpackNatBin_eq B1 len1 _ hlen1_le, unpackNatBin_eq B1 len1 _ hlen1_le,
        packNatBin_eq _ w.N hN_le,
        packNatBin_eq _ (unpackNat B1 len1 _) (by rw [unpackNat_len]; exact hlen1_le),
        packNatBin_eq _ (unpackNat B1 len1 _) (by rw [unpackNat_len]; exact hlen1_le),
        unpackNatBin_eq _ (len1 + w.N.length) _ hlen2_le,
        unpackNatBin_eq _ (len1 + w.N.length) _ hlen2_le] at hbody
    have hpos1_len : pos1Poly.length ≤ len1 := by
      have h1 := length_polyAddNat_le (polyAddNat (polyMulNat ap ap) (polyMulNat an an))
                                      (polyAddNat (polyMulNat bp bp) (polyMulNat bn bn))
      have h2 := length_polyAddNat_le (polyMulNat ap ap) (polyMulNat an an)
      have h3 := length_polyAddNat_le (polyMulNat bp bp) (polyMulNat bn bn)
      have haa := length_polyMulNat_le ap ap
      have han := length_polyMulNat_le an an
      have hbb := length_polyMulNat_le bp bp
      have hbn := length_polyMulNat_le bn bn
      have hap : ap.length = w.A.length := hlenA.1
      have hanL : an.length = w.A.length := hlenA.2
      have hbp : bp.length = w.B.length := hlenB.1
      have hbnL : bn.length = w.B.length := hlenB.2
      change (polyAddNat (polyAddNat (polyMulNat ap ap) (polyMulNat an an))
                         (polyAddNat (polyMulNat bp bp) (polyMulNat bn bn))).length ≤ mAB + mAB
      omega
    have hneg1_len : neg1Poly.length ≤ len1 := by
      have hsc : neg1Poly.length = (polyAddNat (polyMulNat ap an) (polyMulNat bp bn)).length := by
        simp [neg1Poly, polyScaleNat]
      have h1 := length_polyAddNat_le (polyMulNat ap an) (polyMulNat bp bn)
      have ha := length_polyMulNat_le ap an
      have hb := length_polyMulNat_le bp bn
      have hap : ap.length = w.A.length := hlenA.1
      have hanL : an.length = w.A.length := hlenA.2
      have hbp : bp.length = w.B.length := hlenB.1
      have hbnL : bn.length = w.B.length := hlenB.2
      change neg1Poly.length ≤ mAB + mAB
      omega
    have hpos1_sum : sumNat pos1Poly ≤ sA * sA + sB * sB := by
      have hs : sumNat pos1Poly = sumNat ap * sumNat ap + sumNat an * sumNat an +
          (sumNat bp * sumNat bp + sumNat bn * sumNat bn) := by
        simp [pos1Poly, sumNat_add, sumNat_mul]
      rw [hs]
      have hA : sumNat ap * sumNat ap + sumNat an * sumNat an ≤ sA * sA := by
        dsimp only [sA]; nlinarith
      have hB : sumNat bp * sumNat bp + sumNat bn * sumNat bn ≤ sB * sB := by
        dsimp only [sB]; nlinarith
      omega
    have hneg1_sum : sumNat neg1Poly ≤ sA * sA + sB * sB := by
      have hs : sumNat neg1Poly = 2 * (sumNat ap * sumNat an + sumNat bp * sumNat bn) := by
        simp [neg1Poly, sumNat_scale, sumNat_add, sumNat_mul]
      rw [hs]
      have hA : 2 * (sumNat ap * sumNat an) ≤ sA * sA := by
        dsimp only [sA]; nlinarith
      have hB : 2 * (sumNat bp * sumNat bn) ≤ sB * sB := by
        dsimp only [sB]; nlinarith
      omega
    have hpack_pos1 : packNat B1 pos1Poly =
        packNat B1 ap * packNat B1 ap + packNat B1 an * packNat B1 an +
        packNat B1 bp * packNat B1 bp + packNat B1 bn * packNat B1 bn := by
      simp [pos1Poly, packNat_add, packNat_mul]; ring
    have hpack_neg1 : packNat B1 neg1Poly =
        2 * (packNat B1 ap * packNat B1 an + packNat B1 bp * packNat B1 bn) := by
      simp [neg1Poly, packNat_scale, packNat_add, packNat_mul]
    have hunpack_pos1 : unpackNat B1 len1 (packNat B1 ap * packNat B1 ap + packNat B1 an * packNat B1 an +
        packNat B1 bp * packNat B1 bp + packNat B1 bn * packNat B1 bn) =
        pos1Poly ++ List.replicate (len1 - pos1Poly.length) 0 := by
      rw [← hpack_pos1]
      exact unpackNat_packNat B1 hB1_pos len1 pos1Poly
        (fun c hc => lt_of_le_of_lt (mem_le_sumNat hc) (by omega)) hpos1_len
    have hunpack_neg1 : unpackNat B1 len1 (2 * (packNat B1 ap * packNat B1 an + packNat B1 bp * packNat B1 bn)) =
        neg1Poly ++ List.replicate (len1 - neg1Poly.length) 0 := by
      rw [← hpack_neg1]
      exact unpackNat_packNat B1 hB1_pos len1 neg1Poly
        (fun c hc => lt_of_le_of_lt (mem_le_sumNat hc) (by omega)) hneg1_len
    set sN := sumNat w.N
    set B2 := (sA * sA + sB * sB) * sN + 1
    set len2 := len1 + w.N.length
    have hB2_pos : 0 < B2 := Nat.succ_pos _
    set lhsPPoly := polyMulNat pos1Poly w.N
    set lhsNPoly := polyMulNat neg1Poly w.N
    have hlhsP_len : lhsPPoly.length ≤ len2 := by
      have := length_polyMulNat_le pos1Poly w.N
      change (polyMulNat pos1Poly w.N).length ≤ len1 + w.N.length
      omega
    have hlhsN_len : lhsNPoly.length ≤ len2 := by
      have := length_polyMulNat_le neg1Poly w.N
      change (polyMulNat neg1Poly w.N).length ≤ len1 + w.N.length
      omega
    have hlhsP_sum : sumNat lhsPPoly < B2 := by
      have : sumNat lhsPPoly = sumNat pos1Poly * sN := sumNat_mul pos1Poly w.N
      rw [this]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right sN hpos1_sum)
    have hlhsN_sum : sumNat lhsNPoly < B2 := by
      have : sumNat lhsNPoly = sumNat neg1Poly * sN := sumNat_mul neg1Poly w.N
      rw [this]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right sN hneg1_sum)
    have hpack_lhsP : packNat B2 (pos1Poly ++ List.replicate (len1 - pos1Poly.length) 0) * packNat B2 w.N =
        packNat B2 lhsPPoly := by
      rw [packNat_append_zeros, ← packNat_mul]
    have hpack_lhsN : packNat B2 (neg1Poly ++ List.replicate (len1 - neg1Poly.length) 0) * packNat B2 w.N =
        packNat B2 lhsNPoly := by
      rw [packNat_append_zeros, ← packNat_mul]
    have hunpack_lhsP : unpackNat B2 len2 (packNat B2 (pos1Poly ++ List.replicate (len1 - pos1Poly.length) 0) * packNat B2 w.N) =
        lhsPPoly ++ List.replicate (len2 - lhsPPoly.length) 0 := by
      rw [hpack_lhsP]
      exact unpackNat_packNat B2 hB2_pos len2 lhsPPoly
        (fun c hc => lt_of_le_of_lt (mem_le_sumNat hc) hlhsP_sum) hlhsP_len
    have hunpack_lhsN : unpackNat B2 len2 (packNat B2 (neg1Poly ++ List.replicate (len1 - neg1Poly.length) 0) * packNat B2 w.N) =
        lhsNPoly ++ List.replicate (len2 - lhsNPoly.length) 0 := by
      rw [hpack_lhsN]
      exact unpackNat_packNat B2 hB2_pos len2 lhsNPoly
        (fun c hc => lt_of_le_of_lt (mem_le_sumNat hc) hlhsN_sum) hlhsN_len
    have hle := checkScaledDiffLe_sound w.M _ _ F hbody y hy
    rw [hunpack_pos1, hunpack_neg1, hunpack_lhsP, hunpack_lhsN] at hle
    rw [polyEvalR_ofNat_append_zeros, polyEvalR_ofNat_append_zeros] at hle
    simp only [lhsPPoly, lhsNPoly, pos1Poly, neg1Poly, polyEvalR_ofNat_mul, polyEvalR_ofNat_add,
      polyEvalR_ofNat_scale, Nat.cast_ofNat] at hle
    have hA_eq := polyEvalR_splitIntList w.A y
    have hB_eq := polyEvalR_splitIntList w.B y
    have hlhs_eq :
        ((polyEvalR (polyOfNat ap) y * polyEvalR (polyOfNat ap) y +
          polyEvalR (polyOfNat an) y * polyEvalR (polyOfNat an) y +
          (polyEvalR (polyOfNat bp) y * polyEvalR (polyOfNat bp) y +
           polyEvalR (polyOfNat bn) y * polyEvalR (polyOfNat bn) y)) * polyEvalR (polyOfNat w.N) y) -
        ((2 : ℝ) * (polyEvalR (polyOfNat ap) y * polyEvalR (polyOfNat an) y +
                    polyEvalR (polyOfNat bp) y * polyEvalR (polyOfNat bn) y) * polyEvalR (polyOfNat w.N) y) =
        (polyEvalR w.A y * polyEvalR w.A y + polyEvalR w.B y * polyEvalR w.B y) * polyEvalR (polyOfNat w.N) y := by
      rw [← hA_eq, ← hB_eq]; ring
    rw [hlhs_eq] at hle
    have hsq : 0 ≤ polyEvalR w.A y * polyEvalR w.A y + polyEvalR w.B y * polyEvalR w.B y :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hN : 0 ≤ polyEvalR (polyOfNat w.N) y := polyEvalR_ofNat_nonneg w.N hy
    have hMpos : (0 : ℝ) < (w.M : ℝ) := by exact_mod_cast hM
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hsq hN).trans hle) hMpos

/-! ## Section 7: `O(N log N)` Kronecker Laguerre, Shift-Scale & Möbius Transforms (`4×` Faster!) -/

private def factListGo : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, k, cur => cur :: factListGo rem (k + 1) (cur * (k + 1))

private theorem factListGo_len : ∀ (rem k cur : Nat), (factListGo rem k cur).length = rem
  | 0, _, _ => rfl
  | rem + 1, k, cur => by simp [factListGo, factListGo_len rem]

private theorem factListGo_getD : ∀ (rem k i : Nat), i < rem →
    (factListGo rem k k.factorial).getD i 0 = (k + i).factorial
  | 0, _, _, hi => by omega
  | rem + 1, k, 0, _ => by simp [factListGo]
  | rem + 1, k, i + 1, hi => by
    unfold factListGo
    rw [List.getD_cons_succ, show k.factorial * (k + 1) = (k + 1).factorial by rw [Nat.factorial_succ, mul_comm]]
    rw [factListGo_getD rem (k + 1) i (by omega), show k + 1 + i = k + (i + 1) by omega]

private def invFactMulListGo (N : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | rem + 1, m, cur, acc => invFactMulListGo N rem (m - 1) (cur * m) (cur :: acc)

private theorem invFactMulListGo_spec (N : Nat) :
    ∀ (rem m : Nat) (acc : List Nat),
      rem ≤ m + 1 → m ≤ N →
      (∀ t < acc.length, (m + 1 + t).factorial * acc.getD t 0 = N.factorial) →
      (invFactMulListGo N rem m (N.factorial / m.factorial) acc).length = rem + acc.length ∧
      (∀ t < rem + acc.length, (m + 1 - rem + t).factorial *
        (invFactMulListGo N rem m (N.factorial / m.factorial) acc).getD t 0 = N.factorial) := by
  intro rem
  induction rem with
  | zero => intro m acc _ _ hacc; simpa [invFactMulListGo] using hacc
  | succ r ih =>
    intro m acc hr hm hacc
    have hcur_eq : m.factorial * (N.factorial / m.factorial) = N.factorial :=
      Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hm)
    cases r with
    | zero =>
      simp only [invFactMulListGo, List.length_cons, Nat.add_sub_cancel]
      refine ⟨by omega, fun t ht => ?_⟩
      cases t with
      | zero => simpa using hcur_eq
      | succ t' =>
        rw [List.getD_cons_succ, show m + (t' + 1) = m + 1 + t' by omega]
        exact hacc t' (by omega)
    | succ r' =>
      have hm1 : 1 ≤ m := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      unfold invFactMulListGo
      have hdiv_step : N.factorial / (m' + 1).factorial * (m' + 1) = N.factorial / m'.factorial := by
        have hdvd1 : (m' + 1).factorial ∣ N.factorial := Nat.factorial_dvd_factorial hm
        have hdvd2 : m'.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (by omega)
        have hm'_pos : 0 < m'.factorial := Nat.factorial_pos _
        have hmul1 : N.factorial / (m' + 1).factorial * (m' + 1).factorial = N.factorial := Nat.div_mul_cancel hdvd1
        have hmul2 : N.factorial / m'.factorial * m'.factorial = N.factorial := Nat.div_mul_cancel hdvd2
        refine Nat.eq_of_mul_eq_mul_right hm'_pos ?_
        rw [hmul2, Nat.mul_assoc, show (m' + 1) * m'.factorial = (m' + 1).factorial from (Nat.factorial_succ m').symm]
        exact hmul1
      simp only [Nat.add_sub_cancel]
      rw [hdiv_step]
      have hacc' : ∀ t < (N.factorial / (m' + 1).factorial :: acc).length,
          (m' + 1 + t).factorial * (N.factorial / (m' + 1).factorial :: acc).getD t 0 = N.factorial := by
        intro t ht
        cases t with
        | zero => simpa using hcur_eq
        | succ t' =>
          simp only [List.length_cons] at ht
          rw [List.getD_cons_succ, show m' + 1 + (t' + 1) = m' + 1 + 1 + t' by omega]
          exact hacc t' (by omega)
      have hrec := ih m' (N.factorial / (m' + 1).factorial :: acc) (by omega) (by omega) hacc'
      simp only [List.length_cons] at hrec
      refine ⟨by omega, fun t ht => ?_⟩
      have hsub : m' + 1 - (r' + 1) + t = m' + 1 + 1 - (r' + 1 + 1) + t := by omega
      rw [← hsub]; exact hrec.2 t (by omega)

private theorem invFact_spec (N : Nat) :
    let invF := invFactMulListGo N (N + 1) N 1 []
    invF.length = N + 1 ∧ invF.headD 1 = N.factorial ∧
    ∀ t ≤ N, t.factorial * invF.getD t 0 = N.factorial := by
  have h1 : (1 : Nat) = N.factorial / N.factorial := (Nat.div_self (Nat.factorial_pos N)).symm
  have h := invFactMulListGo_spec N (N + 1) N [] (by omega) le_rfl (by simp)
  rw [← h1] at h
  simp only [List.length_nil, Nat.add_zero, Nat.sub_self, Nat.zero_add] at h
  refine ⟨h.1, ?_, fun t ht => h.2 t (by omega)⟩
  have h0 := h.2 0 (by omega)
  simp only [Nat.factorial_zero, Nat.one_mul] at h0
  cases hlist : invFactMulListGo N (N + 1) N 1 [] with
  | nil => rw [hlist] at h; simp at h
  | cons x xs => rw [hlist] at h0; simpa using h0

private theorem invFact_mul_choose (N r t : Nat) (hrt : r + t ≤ N) :
    let invF := invFactMulListGo N (N + 1) N 1 []
    (r + t).factorial * invF.getD t 0 = N.factorial * r.factorial * (r + t).choose r := by
  have hinv := (invFact_spec N).2.2 t (by omega)
  have hch := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + t by omega)
  rw [Nat.add_sub_cancel_left] at hch
  have ht_pos : 0 < t.factorial := Nat.factorial_pos t
  refine Nat.eq_of_mul_eq_mul_left ht_pos ?_
  calc
    t.factorial * ((r + t).factorial * (invFactMulListGo N (N + 1) N 1 []).getD t 0)
        = (r + t).factorial * (t.factorial * (invFactMulListGo N (N + 1) N 1 []).getD t 0) := by ring
    _ = (r + t).factorial * N.factorial := by rw [hinv]
    _ = ((r + t).choose r * r.factorial * t.factorial) * N.factorial := by rw [← hch]
    _ = t.factorial * (N.factorial * r.factorial * (r + t).choose r) := by ring

private theorem invFact_mul_choose_mob (N r j : Nat) (hjr : j ≤ r) (hrN : r ≤ N) :
    let invF := invFactMulListGo N (N + 1) N 1 []
    (N - j).factorial * invF.getD (r - j) 0 = N.factorial * (N - r).factorial * (N - j).choose (r - j) := by
  have hinv := (invFact_spec N).2.2 (r - j) (by omega)
  have hch := Nat.choose_mul_factorial_mul_factorial (show r - j ≤ N - j by omega)
  have hsub : N - j - (r - j) = N - r := by omega
  rw [hsub] at hch
  have hpos : 0 < (r - j).factorial := Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc
    (r - j).factorial * ((N - j).factorial * (invFactMulListGo N (N + 1) N 1 []).getD (r - j) 0)
        = (N - j).factorial * ((r - j).factorial * (invFactMulListGo N (N + 1) N 1 []).getD (r - j) 0) := by ring
    _ = (N - j).factorial * N.factorial := by rw [hinv]
    _ = ((N - j).choose (r - j) * (r - j).factorial * (N - r).factorial) * N.factorial := by rw [← hch]
    _ = (r - j).factorial * (N.factorial * (N - r).factorial * (N - j).choose (r - j)) := by ring

private theorem fallEven_mul_prod (d k : Nat) :
    ∀ t, fallEven d (k + t) (k + t) = fallEven d k k * fallEven d (k + t) t := by
  intro t
  induction t with
  | zero => simp [fallEven]
  | succ t' ih =>
    rw [show k + (t' + 1) = (k + t') + 1 by omega]
    rw [fallEven_succ, fallEven_succ, ih]; ring

private theorem fallEven_self_pos (d : Nat) (hd : 0 < d) : ∀ k, 0 < fallEven d k k
  | 0 => by simp [fallEven]
  | k + 1 => by
    rw [fallEven_succ]
    exact Nat.mul_pos (by omega) (fallEven_self_pos d hd k)

private theorem signedDiv_eq (denom scPow p n : Nat) (S : Int) (hd : 0 < denom)
    (heq : (p : Int) - (n : Int) = (denom : Int) * S) :
    (match Nat.ble n p with
     | true => ((scPow * ((p - n) / denom) : Nat) : Int)
     | false => -((scPow * ((n - p) / denom) : Nat) : Int)) = (scPow : Int) * S := by
  cases h : Nat.ble n p with
  | true =>
    have hnp : n ≤ p := Nat.le_of_ble_eq_true h
    have hS0 : 0 ≤ S := by nlinarith
    have hnat : p - n = denom * S.toNat := by
      zify [hnp]; rw [Int.toNat_of_nonneg hS0]; exact heq
    rw [hnat, Nat.mul_div_cancel_left _ hd]
    push_cast; rw [Int.toNat_of_nonneg hS0]
  | false =>
    have hpn : p < n := by
      by_contra h1; exact absurd (Nat.ble_eq_true_of_le (show n ≤ p by omega)) (by rw [h]; decide)
    have hS0 : 0 ≤ -S := by nlinarith
    have hnat : n - p = denom * (-S).toNat := by
      zify [hpn.le]; rw [Int.toNat_of_nonneg hS0]; linarith
    rw [hnat, Nat.mul_div_cancel_left _ hd]
    push_cast; rw [Int.toNat_of_nonneg hS0]; ring

private def buildLagAB (d : Nat) : Nat → Nat → Nat → Bool → List Int → List Nat × List Nat × List Nat × List Nat
  | _, _, _, _, [] => ([], [], [], [])
  | k, kFact, Fk, isOdd, a :: as =>
    let (ep, en, op, on_) := buildLagAB d (k + 1) (kFact * (k + 1)) (Fk * (d + 2 * k)) (!isOdd) as
    let w := kFact * Fk
    match a with
    | .ofNat n => if isOdd then (0 :: ep, 0 :: en, n * w :: op, 0 :: on_) else (n * w :: ep, 0 :: en, 0 :: op, 0 :: on_)
    | .negSucc n => if isOdd then (0 :: ep, 0 :: en, 0 :: op, (n + 1) * w :: on_) else (0 :: ep, (n + 1) * w :: en, 0 :: op, 0 :: on_)

private theorem buildLagAB_spec (d : Nat) :
    ∀ (as : List Int) (k : Nat),
      let r := buildLagAB d k k.factorial (fallEven d k k) (k % 2 == 1) as
      r.1.length = as.length ∧ r.2.1.length = as.length ∧ r.2.2.1.length = as.length ∧ r.2.2.2.length = as.length ∧
      ∀ i < as.length,
        (((r.1.getD i 0 + r.2.2.1.getD i 0 : Nat) : Int) - ((r.2.1.getD i 0 + r.2.2.2.getD i 0 : Nat) : Int) : ℝ) =
          ((as.getD i 0 : Int) : ℝ) * (((k + i).factorial * fallEven d (k + i) (k + i) : Nat) : ℝ) ∧
        (((r.1.getD i 0 + r.2.2.2.getD i 0 : Nat) : Int) - ((r.2.1.getD i 0 + r.2.2.1.getD i 0 : Nat) : Int) : ℝ) =
          (-1 : ℝ) ^ (k + i) * ((as.getD i 0 : Int) : ℝ) * (((k + i).factorial * fallEven d (k + i) (k + i) : Nat) : ℝ) := by
  intro as
  induction as with
  | nil => intro k; simp [buildLagAB]
  | cons a rest ih =>
    intro k
    have hfac : k.factorial * (k + 1) = (k + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    have hfe : fallEven d k k * (d + 2 * k) = fallEven d (k + 1) (k + 1) := by rw [fallEven_succ, mul_comm]
    have hodd : (!(k % 2 == 1)) = ((k + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]
    have hrec := ih (k + 1)
    dsimp only [buildLagAB]
    rw [hfac, hfe, hodd]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hm : (k % 2 == 1) = false := by simp [hk]
      have hpow : (-1 : ℝ) ^ k = 1 := by
        have := negOne_pow_of_mod k; simp [hk] at this; exact this.symm
      cases a with
      | ofNat n =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte, List.length_cons, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2,
          true_and]
        intro i hi
        cases i with
        | zero => simp [hpow]
        | succ i' =>
          have h := hrec.2.2.2.2 i' (by omega)
          simpa [show k + 1 + i' = k + (i' + 1) by omega] using h
      | negSucc n =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte, List.length_cons, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2,
          true_and]
        intro i hi
        cases i with
        | zero => simp [hpow, Int.cast_negSucc]; push_cast; ring
        | succ i' =>
          have h := hrec.2.2.2.2 i' (by omega)
          simpa [show k + 1 + i' = k + (i' + 1) by omega] using h
    · have hm : (k % 2 == 1) = true := by simp [hk]
      have hpow : (-1 : ℝ) ^ k = -1 := by
        have := negOne_pow_of_mod k; simp [hk] at this; exact this.symm
      cases a with
      | ofNat n =>
        simp only [hm, ↓reduceIte, List.length_cons, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2, true_and]
        intro i hi
        cases i with
        | zero => simp [hpow]
        | succ i' =>
          have h := hrec.2.2.2.2 i' (by omega)
          simpa [show k + 1 + i' = k + (i' + 1) by omega] using h
      | negSucc n =>
        simp only [hm, ↓reduceIte, List.length_cons, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2, true_and]
        intro i hi
        cases i with
        | zero => simp [hpow, Int.cast_negSucc]; push_cast; ring
        | succ i' =>
          have h := hrec.2.2.2.2 i' (by omega)
          simpa [show k + 1 + i' = k + (i' + 1) by omega] using h

private def checkLagEqGo (d N_fact : Nat) : Nat → Nat → Nat → Nat → Bool → List Nat → List Nat → List Nat → List Nat → List Int → List Int → Bool
  | _, _, _, _, _, [], _, _, _, [], [] => true
  | r, rFact, Fr, p2, rOdd, pP :: pPs, nP :: nPs, pQ :: pQs, nQ :: nQs, P :: Ps, Q :: Qs =>
    let denom := N_fact * rFact * Fr
    let lhsP : Int := (if rOdd then -(p2 : Int) else (p2 : Int)) * ((pP : Int) - (nP : Int))
    let lhsQ : Int := (if rOdd then -(p2 : Int) else (p2 : Int)) * ((pQ : Int) - (nQ : Int))
    (lhsP == P * (denom : Int)) && (lhsQ == Q * (denom : Int)) &&
      checkLagEqGo d N_fact (r + 1) (rFact * (r + 1)) (Fr * (d + 2 * r)) (2 * p2) (!rOdd) pPs nPs pQs nQs Ps Qs
  | _, _, _, _, _, _, _, _, _, _, _ => false

private theorem checkLagEqGo_spec (d N_fact : Nat) :
    ∀ (pPs nPs pQs nQs : List Nat) (Ps Qs : List Int) (r : Nat),
      checkLagEqGo d N_fact r r.factorial (fallEven d r r) (2 ^ r) (r % 2 == 1) pPs nPs pQs nQs Ps Qs = true →
      Ps.length = pPs.length ∧ Qs.length = pPs.length ∧
      ∀ i < pPs.length,
        (Ps.getD i 0 : ℝ) * ((N_fact * (r + i).factorial * fallEven d (r + i) (r + i) : Nat) : ℝ) =
          (-1 : ℝ) ^ (r + i) * (2 : ℝ) ^ (r + i) * (((pPs.getD i 0 : Int) - (nPs.getD i 0 : Int) : Int) : ℝ) ∧
        (Qs.getD i 0 : ℝ) * ((N_fact * (r + i).factorial * fallEven d (r + i) (r + i) : Nat) : ℝ) =
          (-1 : ℝ) ^ (r + i) * (2 : ℝ) ^ (r + i) * (((pQs.getD i 0 : Int) - (nQs.getD i 0 : Int) : Int) : ℝ) := by
  intro pPs
  induction pPs with
  | nil =>
    intro nPs pQs nQs Ps Qs r h
    cases Ps <;> cases Qs <;> simp [checkLagEqGo] at h ⊢
  | cons pP pPs' ih =>
    intro nPs pQs nQs Ps Qs r h
    cases nPs with | nil => simp [checkLagEqGo] at h | cons nP nPs' =>
    cases pQs with | nil => simp [checkLagEqGo] at h | cons pQ pQs' =>
    cases nQs with | nil => simp [checkLagEqGo] at h | cons nQ nQs' =>
    cases Ps with | nil => simp [checkLagEqGo] at h | cons P Ps' =>
    cases Qs with | nil => simp [checkLagEqGo] at h | cons Q Qs' =>
    unfold checkLagEqGo at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hP, hQ⟩, htail⟩
    have hfac : r.factorial * (r + 1) = (r + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    have hfe : fallEven d r r * (d + 2 * r) = fallEven d (r + 1) (r + 1) := by rw [fallEven_succ, mul_comm]
    have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
    have hodd : (!(r % 2 == 1)) = ((r + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h, Nat.add_mod]
    rw [hfac, hfe, h2, hodd] at htail
    have hrec := ih nPs' pQs' nQs' Ps' Qs' (r + 1) htail
    have hs2 : ((if r % 2 = 1 then -((2 ^ r : Nat) : Int) else ((2 ^ r : Nat) : Int) : Int) : ℝ) =
        (-1 : ℝ) ^ r * (2 : ℝ) ^ r := by
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · have hp : (-1 : ℝ) ^ r = 1 := by have := negOne_pow_of_mod r; simp [hr] at this; exact this.symm
        simp [hr, hp]
      · have hp : (-1 : ℝ) ^ r = -1 := by have := negOne_pow_of_mod r; simp [hr] at this; exact this.symm
        simp [hr, hp]
    refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have hPR : (((if r % 2 = 1 then -((2 ^ r : Nat) : Int) else ((2 ^ r : Nat) : Int)) *
          ((pP : Int) - (nP : Int)) : Int) : ℝ) = ((P * ((N_fact * r.factorial * fallEven d r r : Nat) : Int) : Int) : ℝ) :=
        congrArg Int.cast hP
      have hQR : (((if r % 2 = 1 then -((2 ^ r : Nat) : Int) else ((2 ^ r : Nat) : Int)) *
          ((pQ : Int) - (nQ : Int)) : Int) : ℝ) = ((Q * ((N_fact * r.factorial * fallEven d r r : Nat) : Int) : Int) : ℝ) :=
        congrArg Int.cast hQ
      simp only [Int.cast_mul, Int.cast_natCast, hs2] at hPR hQR
      exact ⟨hPR.symm, hQR.symm⟩
    | succ i' =>
      simp only [List.length_cons] at hi
      have h := hrec.2.2 i' (by omega)
      simpa [show r + 1 + i' = r + (i' + 1) by omega] using h

def checkLagPairBin (d : Nat) (a P Q : List Int) : Bool :=
  match a with
  | [] => P.isEmpty && Q.isEmpty
  | _ =>
    if !Nat.ble a.length 65536 then false
    else
      let N := a.length - 1
      let (epF, enF, opF, onF) := buildLagAB d 0 1 1 false a
      let ep := epF.reverse; let en := enF.reverse; let op := opF.reverse; let on_ := onF.reverse
      let invF := invFactMulListGo N (N + 1) N 1 []
      let N_fact := invF.headD 1
      let sE := sumNat ep + sumNat en + sumNat op + sumNat on_
      let base := sE * sumNat invF + 1
      let pB := packNatBin base invF
      let pEP := packNatBin base ep; let pEN := packNatBin base en
      let pOP := packNatBin base op; let pON := packNatBin base on_
      let ppP := unpackNatBin base (N + 1) ((pEP + pOP) * pB)
      let pnP := unpackNatBin base (N + 1) ((pEN + pON) * pB)
      let ppQ := unpackNatBin base (N + 1) ((pEP + pON) * pB)
      let pnQ := unpackNatBin base (N + 1) ((pEN + pOP) * pB)
      checkLagEqGo d N_fact 0 1 1 1 false ppP.reverse pnP.reverse ppQ.reverse pnQ.reverse P Q

private theorem unpack_lag_diff_sum (N base : Nat) (x1 y1 x2 y2 invF : List Nat) (r : Nat)
    (hN1 : N + 1 ≤ 65536) (hBpos : 0 < base)
    (hx1 : x1.length = N + 1) (hy1 : y1.length = N + 1)
    (hx2 : x2.length = N + 1) (hy2 : y2.length = N + 1) (hinv : invF.length = N + 1)
    (hs1 : (sumNat x1 + sumNat y1) * sumNat invF < base)
    (hs2 : (sumNat x2 + sumNat y2) * sumNat invF < base)
    (hrN : r ≤ N) :
    ((((unpackNatBin base (N + 1) ((packNatBin base x1 + packNatBin base y1) * packNatBin base invF)).reverse.getD r 0 : Int) -
      ((unpackNatBin base (N + 1) ((packNatBin base x2 + packNatBin base y2) * packNatBin base invF)).reverse.getD r 0 : Int) : Int) : ℝ) =
    ∑ t ∈ Finset.range (N + 1 - r),
      ((((x1.reverse.getD (r + t) 0 + y1.reverse.getD (r + t) 0 : Nat) : Int) -
        ((x2.reverse.getD (r + t) 0 + y2.reverse.getD (r + t) 0 : Nat) : Int) : Int) : ℝ) *
      (invF.getD t 0 : ℝ) := by
  have hrev_getD : ∀ (l : List Nat) (k : Nat), l.length = N + 1 → k ≤ N →
      l.reverse.getD k 0 = l.getD (N - k) 0 := by
    intro l k hl hk
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega), hl, show N + 1 - 1 - k = N - k by omega]
  have hu_len : ∀ v, (unpackNatBin base (N + 1) v).length = N + 1 := fun v => by
    rw [unpackNatBin_eq base (N + 1) v hN1, unpackNat_len]
  have hpack_add : ∀ (x y : List Nat), x.length = N + 1 → y.length = N + 1 →
      (sumNat x + sumNat y) * sumNat invF < base →
      ∀ k < N + 1,
        (unpackNatBin base (N + 1) ((packNatBin base x + packNatBin base y) * packNatBin base invF)).getD k 0 =
          ∑ j ∈ Finset.range (k + 1), (x.getD j 0 + y.getD j 0) * invF.getD (k - j) 0 := by
    intro x y hx hy hlt k hk
    rw [packNatBin_eq base x (by omega), packNatBin_eq base y (by omega), ← packNat_add,
        packNatBin_eq base invF (by omega), unpackNatBin_eq base (N + 1) _ hN1, ← packNat_mul]
    have hlt' : sumNat (polyMulNat (polyAddNat x y) invF) < base := by
      rw [sumNat_mul, sumNat_add]; exact hlt
    rw [unpackNat_packNat_getD base hBpos (N + 1) _ (fun c hc => lt_of_le_of_lt (mem_le_sumNat hc) hlt') k hk]
    rw [polyMulNat_getD]
    refine Finset.sum_congr rfl fun j _ => by rw [polyAddNat_getD]
  rw [hrev_getD _ r (hu_len _) hrN, hrev_getD _ r (hu_len _) hrN]
  rw [hpack_add x1 y1 hx1 hy1 hs1 (N - r) (by omega),
      hpack_add x2 y2 hx2 hy2 hs2 (N - r) (by omega)]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun j _ => N - r - j)
    (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
    (fun t ht => ⟨N - r - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by have := Finset.mem_range.mp ht; omega⟩)
    (fun j hj => ?_)
  have hj_le : j ≤ N - r := by have := Finset.mem_range.mp hj; omega
  have hidx2 : r + (N - r - j) = N - j := by omega
  rw [hidx2, hrev_getD x1 (N - j) hx1 (by omega), hrev_getD y1 (N - j) hy1 (by omega),
      hrev_getD x2 (N - j) hx2 (by omega), hrev_getD y2 (N - j) hy2 (by omega),
      show N - (N - j) = j by omega]
  push_cast; ring

theorem checkLagPairBin_eval (d : Nat) (hd : 0 < d) (a P Q : List Int)
    (hchk : checkLagPairBin d a P Q = true) (u : ℝ) :
    polyEvalR P u = polyEvalR (buildLagNat d a).1 u ∧
    polyEvalR Q u = polyEvalR (buildLagNat d a).2 u := by
  cases a with
  | nil =>
    simp only [checkLagPairBin, Bool.and_eq_true, List.isEmpty_iff] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp [buildLagNat, buildLagNatGo]
  | cons a0 as =>
    set a := a0 :: as
    set N := a.length - 1
    have ha_len : a.length = N + 1 := by simp [a, N]
    unfold checkLagPairBin at hchk; dsimp only at hchk
    cases hle : Nat.ble a.length 65536 with
    | false => simp [hle] at hchk
    | true =>
      have ha_le : a.length ≤ 65536 := Nat.le_of_ble_eq_true hle
      simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hAB := buildLagAB_spec d a 0
      simp only [Nat.factorial_zero, show fallEven d 0 0 = 1 by rfl, Nat.zero_mod,
        show (0 == 1) = false by decide, Nat.zero_add] at hAB
      set ab := buildLagAB d 0 1 1 false a
      set ep := ab.1.reverse; set en := ab.2.1.reverse
      set op := ab.2.2.1.reverse; set on_ := ab.2.2.2.reverse
      set invF := invFactMulListGo N (N + 1) N 1 []
      have hinv := invFact_spec N
      have hNf : invF.headD 1 = N.factorial := hinv.2.1
      set base := (sumNat ep + sumNat en + sumNat op + sumNat on_) * sumNat invF + 1
      have hBpos : 0 < base := Nat.succ_pos _
      have hN1_le : N + 1 ≤ 65536 := by omega
      have hu_len : ∀ v, (unpackNatBin base (N + 1) v).length = N + 1 := fun v => by
        rw [unpackNatBin_eq base (N + 1) v hN1_le, unpackNat_len]
      have hchk' : checkLagEqGo d N.factorial 0 (Nat.factorial 0) (fallEven d 0 0) (2 ^ 0) (0 % 2 == 1)
          (unpackNatBin base (N + 1) ((packNatBin base ep + packNatBin base op) * packNatBin base invF)).reverse
          (unpackNatBin base (N + 1) ((packNatBin base en + packNatBin base on_) * packNatBin base invF)).reverse
          (unpackNatBin base (N + 1) ((packNatBin base ep + packNatBin base on_) * packNatBin base invF)).reverse
          (unpackNatBin base (N + 1) ((packNatBin base en + packNatBin base op) * packNatBin base invF)).reverse
          P Q = true := by
        have hfe0 : fallEven d 0 0 = 1 := rfl
        rw [← hNf, Nat.factorial_zero, hfe0, pow_zero]
        exact hchk
      have heq := checkLagEqGo_spec d N.factorial _ _ _ _ P Q 0 hchk'
      simp only [Nat.zero_add, List.length_reverse, hu_len] at heq
      have hLag := buildLagNatGo_eval d a 0 u
      simp only [pow_zero, Nat.zero_mod, show (0 == 1) = false by decide, Nat.zero_add, ha_len] at hLag
      unfold buildLagNat
      rw [hLag.1, hLag.2, polyEvalR_eq_sum, polyEvalR_eq_sum, heq.1, heq.2.1]
      have hrev_rev_ep : ep.reverse = ab.1 := List.reverse_reverse ab.1
      have hrev_rev_en : en.reverse = ab.2.1 := List.reverse_reverse ab.2.1
      have hrev_rev_op : op.reverse = ab.2.2.1 := List.reverse_reverse ab.2.2.1
      have hrev_rev_on : on_.reverse = ab.2.2.2 := List.reverse_reverse ab.2.2.2
      have hlen_ep : ep.length = N + 1 := by simp only [ep, List.length_reverse, hAB.1, ha_len]
      have hlen_en : en.length = N + 1 := by simp only [en, List.length_reverse, hAB.2.1, ha_len]
      have hlen_op : op.length = N + 1 := by simp only [op, List.length_reverse, hAB.2.2.1, ha_len]
      have hlen_on : on_.length = N + 1 := by simp only [on_, List.length_reverse, hAB.2.2.2.1, ha_len]
      have hs_eo : (sumNat ep + sumNat op) * sumNat invF < base := by
        have := Nat.mul_le_mul_right (sumNat invF) (show sumNat ep + sumNat op ≤ sumNat ep + sumNat en + sumNat op + sumNat on_ by omega)
        dsimp only [base]; omega
      have hs_enon : (sumNat en + sumNat on_) * sumNat invF < base := by
        have := Nat.mul_le_mul_right (sumNat invF) (show sumNat en + sumNat on_ ≤ sumNat ep + sumNat en + sumNat op + sumNat on_ by omega)
        dsimp only [base]; omega
      have hs_epon : (sumNat ep + sumNat on_) * sumNat invF < base := by
        have := Nat.mul_le_mul_right (sumNat invF) (show sumNat ep + sumNat on_ ≤ sumNat ep + sumNat en + sumNat op + sumNat on_ by omega)
        dsimp only [base]; omega
      have hs_enop : (sumNat en + sumNat op) * sumNat invF < base := by
        have := Nat.mul_le_mul_right (sumNat invF) (show sumNat en + sumNat op ≤ sumNat ep + sumNat en + sumNat op + sumNat on_ by omega)
        dsimp only [base]; omega
      constructor
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
        have hden_pos : (0 : ℝ) < ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos N) (Nat.factorial_pos r)) (fallEven_self_pos d hd r)
        congr 1
        refine mul_right_cancel₀ hden_pos.ne' ?_
        rw [(heq.2.2 r (by omega)).1]
        rw [unpack_lag_diff_sum N base ep op en on_ invF r hN1_le hBpos hlen_ep hlen_op hlen_en hlen_on hinv.1 hs_eo hs_enon hrN]
        rw [hrev_rev_ep, hrev_rev_op, hrev_rev_en, hrev_rev_on]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hrt : r + t ≤ N := by have := Finset.mem_range.mp ht; omega
        rw [Int.cast_sub, (hAB.2.2.2.2 (r + t) (by omega)).1]
        have hch := invFact_mul_choose N r t hrt
        have hfe := fallEven_mul_prod d r t
        have hnat : ((r + t).factorial * fallEven d (r + t) (r + t)) * invF.getD t 0 =
            (N.factorial * r.factorial * fallEven d r r) * ((r + t).choose r * fallEven d (r + t) t) := by
          calc ((r + t).factorial * fallEven d (r + t) (r + t)) * invF.getD t 0
              = ((r + t).factorial * invF.getD t 0) * fallEven d (r + t) (r + t) := by ring
            _ = (N.factorial * r.factorial * (r + t).choose r) * (fallEven d r r * fallEven d (r + t) t) := by rw [hch, hfe]
            _ = (N.factorial * r.factorial * fallEven d r r) * ((r + t).choose r * fallEven d (r + t) t) := by ring
        have hnatR : (((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ) =
            ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ) := by
          exact_mod_cast hnat
        calc (-1 : ℝ) ^ r * (2 : ℝ) ^ r *
              (((a.getD (r + t) 0 : Int) : ℝ) * (((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ))
            = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((a.getD (r + t) 0 : Int) : ℝ) *
                ((((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ)) := by ring
          _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((a.getD (r + t) 0 : Int) : ℝ) *
                (((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ)) := by rw [hnatR]
          _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * (((a.getD (r + t) 0 : Int) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ)) *
                ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) := by ring
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
        have hden_pos : (0 : ℝ) < ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos N) (Nat.factorial_pos r)) (fallEven_self_pos d hd r)
        congr 1
        refine mul_right_cancel₀ hden_pos.ne' ?_
        rw [(heq.2.2 r (by omega)).2]
        rw [unpack_lag_diff_sum N base ep on_ en op invF r hN1_le hBpos hlen_ep hlen_on hlen_en hlen_op hinv.1 hs_epon hs_enop hrN]
        rw [hrev_rev_ep, hrev_rev_op, hrev_rev_en, hrev_rev_on]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hrt : r + t ≤ N := by have := Finset.mem_range.mp ht; omega
        rw [Int.cast_sub, (hAB.2.2.2.2 (r + t) (by omega)).2]
        have hch := invFact_mul_choose N r t hrt
        have hfe := fallEven_mul_prod d r t
        have hnat : ((r + t).factorial * fallEven d (r + t) (r + t)) * invF.getD t 0 =
            (N.factorial * r.factorial * fallEven d r r) * ((r + t).choose r * fallEven d (r + t) t) := by
          calc ((r + t).factorial * fallEven d (r + t) (r + t)) * invF.getD t 0
              = ((r + t).factorial * invF.getD t 0) * fallEven d (r + t) (r + t) := by ring
            _ = (N.factorial * r.factorial * (r + t).choose r) * (fallEven d r r * fallEven d (r + t) t) := by rw [hch, hfe]
            _ = (N.factorial * r.factorial * fallEven d r r) * ((r + t).choose r * fallEven d (r + t) t) := by ring
        have hnatR : (((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ) =
            ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ) := by
          exact_mod_cast hnat
        calc (-1 : ℝ) ^ r * (2 : ℝ) ^ r *
              ((-1 : ℝ) ^ (r + t) * ((a.getD (r + t) 0 : Int) : ℝ) * (((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ))
            = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * (-1 : ℝ) ^ (r + t) * ((a.getD (r + t) 0 : Int) : ℝ) *
                ((((r + t).factorial * fallEven d (r + t) (r + t) : Nat) : ℝ) * (invF.getD t 0 : ℝ)) := by ring
          _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * (-1 : ℝ) ^ (r + t) * ((a.getD (r + t) 0 : Int) : ℝ) *
                (((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ)) := by rw [hnatR]
          _ = (-1 : ℝ) ^ r * (2 : ℝ) ^ r * ((-1 : ℝ) ^ (r + t) * ((a.getD (r + t) 0 : Int) : ℝ) * (((r + t).choose r * fallEven d (r + t) t : Nat) : ℝ)) *
                ((N.factorial * r.factorial * fallEven d r r : Nat) : ℝ) := by ring

private def buildShiftA2 (u0Den : Nat) : Nat → Nat → List Int → List Nat × List Nat × Nat
  | _, _, [] => ([], [], 1)
  | k, kFact, c :: cs =>
    let (ap1, an1, uDPow) := buildShiftA2 u0Den (k + 1) (kFact * (k + 1)) cs
    let w := kFact * uDPow
    match c with
    | .ofNat n => (n * w :: ap1, 0 :: an1, uDPow * u0Den)
    | .negSucc n => (0 :: ap1, (n + 1) * w :: an1, uDPow * u0Den)

private theorem buildShiftA2_spec (u0Den : Nat) :
    ∀ (P : List Int) (k : Nat),
      let r := buildShiftA2 u0Den k k.factorial P
      r.1.length = P.length ∧ r.2.1.length = P.length ∧ r.2.2 = u0Den ^ P.length ∧
      ∀ i < P.length,
        (r.1.getD i 0 : Int) - (r.2.1.getD i 0 : Int) =
          P.getD i 0 * (((k + i).factorial * u0Den ^ (P.length - 1 - i) : Nat) : Int) := by
  intro P
  induction P with
  | nil => intro k; simp [buildShiftA2]
  | cons c cs ih =>
    intro k
    have hfac : k.factorial * (k + 1) = (k + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    have hrec := ih (k + 1)
    dsimp only [buildShiftA2]; rw [hfac]
    cases c with
    | ofNat n =>
      dsimp only
      refine ⟨by simp [hrec.1], by simp [hrec.2.1], by rw [hrec.2.2.1, List.length_cons, pow_succ], fun i hi => ?_⟩
      cases i with
      | zero => simp [hrec.2.2.1]
      | succ i' =>
        simp only [List.length_cons] at hi ⊢
        have h := hrec.2.2.2 i' (by omega)
        simpa [show k + 1 + i' = k + (i' + 1) by omega, show cs.length - (i' + 1) = cs.length - 1 - i' by omega] using h
    | negSucc n =>
      dsimp only
      refine ⟨by simp [hrec.1], by simp [hrec.2.1], by rw [hrec.2.2.1, List.length_cons, pow_succ], fun i hi => ?_⟩
      cases i with
      | zero => simp [hrec.2.2.1, Int.negSucc_eq]; ring
      | succ i' =>
        simp only [List.length_cons] at hi ⊢
        have h := hrec.2.2.2 i' (by omega)
        simpa [show k + 1 + i' = k + (i' + 1) by omega, show cs.length - (i' + 1) = cs.length - 1 - i' by omega] using h

private def buildShiftB (u0Num : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | uNPow, invF :: rest => (invF * uNPow) :: buildShiftB u0Num (uNPow * u0Num) rest

private theorem buildShiftB_spec (u0Num : Nat) :
    ∀ (xs : List Nat) (k : Nat),
      (buildShiftB u0Num (u0Num ^ k) xs).length = xs.length ∧
      ∀ i < xs.length, (buildShiftB u0Num (u0Num ^ k) xs).getD i 0 = xs.getD i 0 * u0Num ^ (k + i) := by
  intro xs
  induction xs with
  | nil => intro k; simp [buildShiftB]
  | cons x rest ih =>
    intro k
    have hpow : u0Num ^ k * u0Num = u0Num ^ (k + 1) := (pow_succ _ _).symm
    have hrec := ih (k + 1)
    dsimp only [buildShiftB]; rw [hpow]
    refine ⟨by simp [hrec.1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.length_cons] at hi
      have h := hrec.2 i' (by omega)
      simpa [show k + 1 + i' = k + (i' + 1) by omega] using h

private def subDivList (u0DenSc N_fact : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Int
  | _, _, _, [], _ => []
  | _, _, _, _, [] => []
  | r, rFact, scPow, p :: ps, n :: ns =>
    let denom := N_fact * rFact
    let val : Int :=
      match Nat.ble n p with
      | true => ((scPow * ((p - n) / denom) : Nat) : Int)
      | false => -((scPow * ((n - p) / denom) : Nat) : Int)
    val :: subDivList u0DenSc N_fact (r + 1) (rFact * (r + 1)) (scPow * u0DenSc) ps ns

private theorem subDivList_spec (u0DenSc N_fact : Nat) (hNf : 0 < N_fact) :
    ∀ (ps ns : List Nat) (r : Nat),
      ps.length = ns.length →
      (subDivList u0DenSc N_fact r r.factorial (u0DenSc ^ r) ps ns).length = ps.length ∧
      ∀ i < ps.length,
        ∀ S : Int, (ps.getD i 0 : Int) - (ns.getD i 0 : Int) = ((N_fact * (r + i).factorial : Nat) : Int) * S →
        (subDivList u0DenSc N_fact r r.factorial (u0DenSc ^ r) ps ns).getD i 0 = ((u0DenSc ^ (r + i) : Nat) : Int) * S := by
  intro ps
  induction ps with
  | nil => intro ns r hlen; cases ns <;> simp [subDivList] at hlen ⊢
  | cons p ps' ih =>
    intro ns r hlen
    cases ns with | nil => simp at hlen | cons n ns' =>
    have hfac : r.factorial * (r + 1) = (r + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    have hpow : u0DenSc ^ r * u0DenSc = u0DenSc ^ (r + 1) := (pow_succ _ _).symm
    have hrec := ih ns' (r + 1) (by simpa using hlen)
    dsimp only [subDivList]; rw [hfac, hpow]
    refine ⟨by simp [hrec.1], fun i hi S heq => ?_⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero] at heq ⊢
      exact signedDiv_eq (N_fact * r.factorial) (u0DenSc ^ r) p n S (Nat.mul_pos hNf (Nat.factorial_pos r)) heq
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at heq ⊢
      have h := hrec.2 i' (by omega) S (by simpa [show r + 1 + i' = r + (i' + 1) by omega] using heq)
      simpa [show r + 1 + i' = r + (i' + 1) by omega] using h

def polyShiftScaleBin (P : List Int) (u0Num u0Den sc : Nat) : List Int :=
  match P with
  | [] => []
  | _ =>
    if !Nat.ble P.length 65536 then polyShiftScaleNat P u0Num u0Den sc
    else
      let N := P.length - 1
      let (apFwd, anFwd, _) := buildShiftA2 u0Den 0 1 P
      let ap := apFwd.reverse; let an := anFwd.reverse
      let invF := invFactMulListGo N (N + 1) N 1 []
      let N_fact := invF.headD 1
      let Bvec := buildShiftB u0Num 1 invF
      let base := (sumNat ap + sumNat an) * sumNat Bvec + 1
      let pB := packNatBin base Bvec
      let prodP := unpackNatBin base (N + 1) (packNatBin base ap * pB)
      let prodN := unpackNatBin base (N + 1) (packNatBin base an * pB)
      subDivList (u0Den * sc) N_fact 0 1 1 prodP.reverse prodN.reverse

theorem polyEvalR_shiftScaleBin (P : List Int) (u0Num u0Den sc : Nat) (hden : 0 < u0Den) (y : ℝ) :
    polyEvalR (polyShiftScaleBin P u0Num u0Den sc) y =
      (u0Den : ℝ) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) + (u0Den : ℝ) * (sc : ℝ) * y) / (u0Den : ℝ)) := by
  rw [← polyEvalR_shiftScaleNat P u0Num u0Den sc hden y]
  cases P with
  | nil => simp [polyShiftScaleBin, polyShiftScaleNat, polyShiftScaleNatGo]
  | cons c0 cs =>
    set P := c0 :: cs
    set N := P.length - 1
    have hP_len : P.length = N + 1 := by simp [P, N]
    have hbin_eq : polyShiftScaleBin P u0Num u0Den sc =
        if !Nat.ble P.length 65536 then polyShiftScaleNat P u0Num u0Den sc
        else
          let (apFwd, anFwd, _) := buildShiftA2 u0Den 0 1 P
          let ap := apFwd.reverse; let an := anFwd.reverse
          let invF := invFactMulListGo N (N + 1) N 1 []
          let N_fact := invF.headD 1
          let Bvec := buildShiftB u0Num 1 invF
          let base := (sumNat ap + sumNat an) * sumNat Bvec + 1
          let pB := packNatBin base Bvec
          let prodP := unpackNatBin base (N + 1) (packNatBin base ap * pB)
          let prodN := unpackNatBin base (N + 1) (packNatBin base an * pB)
          subDivList (u0Den * sc) N_fact 0 1 1 prodP.reverse prodN.reverse := rfl
    rw [hbin_eq]
    cases hle : Nat.ble P.length 65536 with
    | false => simp
    | true =>
      have hP_le : P.length ≤ 65536 := Nat.le_of_ble_eq_true hle
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hA := buildShiftA2_spec u0Den P 0
      simp only [Nat.factorial_zero, Nat.zero_add, hP_len] at hA
      set aRes := buildShiftA2 u0Den 0 1 P
      set ap := aRes.1.reverse; set an := aRes.2.1.reverse
      set invF := invFactMulListGo N (N + 1) N 1 []
      have hinv := invFact_spec N
      have hNf : invF.headD 1 = N.factorial := hinv.2.1
      have hB := buildShiftB_spec u0Num invF 0
      simp only [pow_zero, Nat.zero_add] at hB
      set Bvec := buildShiftB u0Num 1 invF
      set base := (sumNat ap + sumNat an) * sumNat Bvec + 1
      have hN1_le : N + 1 ≤ 65536 := by omega
      have hap_len : ap.length = N + 1 := by simp [ap, hA.1]
      have han_len : an.length = N + 1 := by simp [an, hA.2.1]
      have hBv_len : Bvec.length = N + 1 := by rw [hB.1, hinv.1]
      set prodP := unpackNatBin base (N + 1) (packNatBin base ap * packNatBin base Bvec)
      set prodN := unpackNatBin base (N + 1) (packNatBin base an * packNatBin base Bvec)
      have hprodP_len : prodP.length = N + 1 := by
        dsimp only [prodP]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
      have hprodN_len : prodN.length = N + 1 := by
        dsimp only [prodN]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
      have hsub := subDivList_spec (u0Den * sc) N.factorial (Nat.factorial_pos N) prodP.reverse prodN.reverse 0
        (by simp [hprodP_len, hprodN_len])
      simp only [Nat.factorial_zero, pow_zero, Nat.zero_add, List.length_reverse, hprodP_len] at hsub
      have hrev_getD : ∀ (l : List Nat) (k : Nat), l.length = N + 1 → k ≤ N →
          l.reverse.getD k 0 = l.getD (N - k) 0 := by
        intro l k hl hk
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by omega), hl, show N + 1 - 1 - k = N - k by omega]
      rw [hNf, polyEvalR_eq_sum, hsub.1]
      have hgo := polyShiftScaleNatGo_eval u0Num u0Den sc P 0 y
      simp only [pow_zero, Nat.zero_add, hP_len] at hgo
      unfold polyShiftScaleNat
      rw [hgo]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
      congr 1
      set Sr : Int := ∑ t ∈ Finset.range (N + 1 - r),
        P.getD (r + t) 0 * (((r + t).choose r : Nat) : Int) * (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t)
      have hdiff_eq : (prodP.reverse.getD r 0 : Int) - (prodN.reverse.getD r 0 : Int) =
          ((N.factorial * r.factorial : Nat) : Int) * Sr := by
        rw [hrev_getD prodP r hprodP_len hrN, hrev_getD prodN r hprodN_len hrN]
        have hltP : sumNat ap * sumNat Bvec < base := by
          have := Nat.mul_le_mul_right (sumNat Bvec) (Nat.le_add_right (sumNat ap) (sumNat an))
          dsimp only [base]; omega
        have hltN : sumNat an * sumNat Bvec < base := by
          have := Nat.mul_le_mul_right (sumNat Bvec) (Nat.le_add_left (sumNat an) (sumNat ap))
          dsimp only [base]; omega
        rw [unpack_mul_getD base (N + 1) ap Bvec hltP hN1_le (by omega) (by omega) (N - r) (by omega),
            unpack_mul_getD base (N + 1) an Bvec hltN hN1_le (by omega) (by omega) (N - r) (by omega)]
        push_cast
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => N - r - j)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
          (fun t ht => ⟨N - r - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by have := Finset.mem_range.mp ht; omega⟩)
          (fun j hj => ?_)
        have hj_le : j ≤ N - r := by have := Finset.mem_range.mp hj; omega
        set t := N - r - j
        have hrt : r + t = N - j := by omega
        have hsubA : (ap.getD j 0 : Int) - (an.getD j 0 : Int) =
            P.getD (r + t) 0 * (((r + t).factorial * u0Den ^ (N - (r + t)) : Nat) : Int) := by
          have h1 : ap.getD j 0 = aRes.1.getD (N - j) 0 := by
            simpa [ap] using hrev_getD aRes.1 j hA.1 (by omega)
          have h2 : an.getD j 0 = aRes.2.1.getD (N - j) 0 := by
            simpa [an] using hrev_getD aRes.2.1 j hA.2.1 (by omega)
          rw [h1, h2, ← hrt]
          have hAi := hA.2.2.2 (r + t) (by omega)
          simpa [show N + 1 - 1 - (r + t) = N - (r + t) by omega] using hAi
        have hBt : Bvec.getD (N - r - j) 0 = invF.getD t 0 * u0Num ^ t := by
          exact hB.2 t (by rw [hinv.1]; omega)
        have hch := invFact_mul_choose N r t (by omega)
        have hchI : (((r + t).factorial : Int) * (invF.getD t 0 : Int)) =
            ((N.factorial * r.factorial : Nat) : Int) * (((r + t).choose r : Nat) : Int) := by
          exact_mod_cast hch
        rw [show (ap.getD j 0 : Int) * (Bvec.getD (N - r - j) 0 : Int) -
              (an.getD j 0 : Int) * (Bvec.getD (N - r - j) 0 : Int) =
              ((ap.getD j 0 : Int) - (an.getD j 0 : Int)) * (Bvec.getD (N - r - j) 0 : Int) by ring]
        rw [hsubA, hBt]
        push_cast
        have hsub_eq : N - (r + t) = N - r - t := by omega
        rw [hsub_eq]
        calc P.getD (r + t) 0 * (((r + t).factorial : Int) * (u0Den : Int) ^ (N - r - t)) *
              ((invF.getD t 0 : Int) * (u0Num : Int) ^ t)
            = P.getD (r + t) 0 * (((r + t).factorial : Int) * (invF.getD t 0 : Int)) *
                (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t) := by ring
          _ = P.getD (r + t) 0 * (((N.factorial * r.factorial : Nat) : Int) * (((r + t).choose r : Nat) : Int)) *
                (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t) := by rw [hchI]
          _ = ((N.factorial * r.factorial : Nat) : Int) *
                (P.getD (r + t) 0 * (((r + t).choose r : Nat) : Int) * (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t)) := by ring
      have hcoeff := hsub.2 r (by omega) Sr hdiff_eq
      rw [hcoeff]
      simp only [Sr, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Nat.cast_pow, Nat.cast_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by
        rw [show N + 1 - r - 1 - t = N - r - t by omega]

/-- General unscaled binary-split Kronecker linear transform:
`polyEvalR (polyShiftBinCore P a d b) y = d^(P.length - 1) * polyEvalR P ((a + b * y) / d)`
for all `P.length ≤ 65536` and `0 < d`. -/
def polyShiftBinCore (P : List Int) (u0Num u0Den stepNum : Nat) : List Int :=
  match P with
  | [] => []
  | _ =>
    let N := P.length - 1
    let (apFwd, anFwd, _) := buildShiftA2 u0Den 0 1 P
    let ap := apFwd.reverse; let an := anFwd.reverse
    let invF := invFactMulListGo N (N + 1) N 1 []
    let N_fact := invF.headD 1
    let Bvec := buildShiftB u0Num 1 invF
    let base := (sumNat ap + sumNat an) * sumNat Bvec + 1
    let pB := packNatBin base Bvec
    let prodP := unpackNatBin base (N + 1) (packNatBin base ap * pB)
    let prodN := unpackNatBin base (N + 1) (packNatBin base an * pB)
    subDivList stepNum N_fact 0 1 1 prodP.reverse prodN.reverse

theorem polyShiftBinCore_spec (P : List Int) (u0Num u0Den stepNum : Nat)
    (hden : 0 < u0Den) (hP_le : P.length ≤ 65536) (y : ℝ) :
    (polyShiftBinCore P u0Num u0Den stepNum).length = P.length ∧
    polyEvalR (polyShiftBinCore P u0Num u0Den stepNum) y =
      (u0Den : ℝ) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) + (stepNum : ℝ) * y) / (u0Den : ℝ)) := by
  cases P with
  | nil => simp [polyShiftBinCore, polyEvalR]
  | cons c0 cs =>
    set P := c0 :: cs
    set N := P.length - 1
    have hP_len : P.length = N + 1 := by simp [P, N]
    have hbin_eq : polyShiftBinCore P u0Num u0Den stepNum =
        let (apFwd, anFwd, _) := buildShiftA2 u0Den 0 1 P
        let ap := apFwd.reverse; let an := anFwd.reverse
        let invF := invFactMulListGo N (N + 1) N 1 []
        let N_fact := invF.headD 1
        let Bvec := buildShiftB u0Num 1 invF
        let base := (sumNat ap + sumNat an) * sumNat Bvec + 1
        let pB := packNatBin base Bvec
        let prodP := unpackNatBin base (N + 1) (packNatBin base ap * pB)
        let prodN := unpackNatBin base (N + 1) (packNatBin base an * pB)
        subDivList stepNum N_fact 0 1 1 prodP.reverse prodN.reverse := rfl
    rw [hbin_eq]
    have hA := buildShiftA2_spec u0Den P 0
    simp only [Nat.factorial_zero, Nat.zero_add, hP_len] at hA
    set aRes := buildShiftA2 u0Den 0 1 P
    set ap := aRes.1.reverse; set an := aRes.2.1.reverse
    set invF := invFactMulListGo N (N + 1) N 1 []
    have hinv := invFact_spec N
    have hNf : invF.headD 1 = N.factorial := hinv.2.1
    have hB := buildShiftB_spec u0Num invF 0
    simp only [pow_zero, Nat.zero_add] at hB
    set Bvec := buildShiftB u0Num 1 invF
    set base := (sumNat ap + sumNat an) * sumNat Bvec + 1
    have hN1_le : N + 1 ≤ 65536 := by omega
    have hap_len : ap.length = N + 1 := by simp [ap, hA.1]
    have han_len : an.length = N + 1 := by simp [an, hA.2.1]
    have hBv_len : Bvec.length = N + 1 := by rw [hB.1, hinv.1]
    set prodP := unpackNatBin base (N + 1) (packNatBin base ap * packNatBin base Bvec)
    set prodN := unpackNatBin base (N + 1) (packNatBin base an * packNatBin base Bvec)
    have hprodP_len : prodP.length = N + 1 := by
      dsimp only [prodP]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
    have hprodN_len : prodN.length = N + 1 := by
      dsimp only [prodN]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
    have hsub := subDivList_spec stepNum N.factorial (Nat.factorial_pos N) prodP.reverse prodN.reverse 0
      (by simp [hprodP_len, hprodN_len])
    simp only [Nat.factorial_zero, pow_zero, Nat.zero_add, List.length_reverse, hprodP_len] at hsub
    have hrev_getD : ∀ (l : List Nat) (k : Nat), l.length = N + 1 → k ≤ N →
        l.reverse.getD k 0 = l.getD (N - k) 0 := by
      intro l k hl hk
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (by omega), hl, show N + 1 - 1 - k = N - k by omega]
    dsimp only
    rw [hNf]
    refine ⟨by rw [hsub.1, hP_len], ?_⟩
    set y' : ℝ := (stepNum : ℝ) * y / (u0Den : ℝ)
    have hu0DR : (0 : ℝ) < (u0Den : ℝ) := by exact_mod_cast hden
    have harg : (((u0Num : ℝ) + (stepNum : ℝ) * y) / (u0Den : ℝ)) =
        (((u0Num : ℝ) + (u0Den : ℝ) * (1 : Nat) * y') / (u0Den : ℝ)) := by
      dsimp only [y']; push_cast; field_simp [hu0DR.ne']
    rw [harg, ← polyEvalR_shiftScaleNat P u0Num u0Den 1 hden y']
    rw [polyEvalR_eq_sum, hsub.1]
    have hgo := polyShiftScaleNatGo_eval u0Num u0Den 1 P 0 y'
    simp only [pow_zero, Nat.zero_add, hP_len] at hgo
    unfold polyShiftScaleNat
    rw [hgo]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
    set Sr : Int := ∑ t ∈ Finset.range (N + 1 - r),
      P.getD (r + t) 0 * (((r + t).choose r : Nat) : Int) * (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t)
    have hdiff_eq : (prodP.reverse.getD r 0 : Int) - (prodN.reverse.getD r 0 : Int) =
        ((N.factorial * r.factorial : Nat) : Int) * Sr := by
      rw [hrev_getD prodP r hprodP_len hrN, hrev_getD prodN r hprodN_len hrN]
      have hltP : sumNat ap * sumNat Bvec < base := by
        have := Nat.mul_le_mul_right (sumNat Bvec) (Nat.le_add_right (sumNat ap) (sumNat an))
        dsimp only [base]; omega
      have hltN : sumNat an * sumNat Bvec < base := by
        have := Nat.mul_le_mul_right (sumNat Bvec) (Nat.le_add_left (sumNat an) (sumNat ap))
        dsimp only [base]; omega
      rw [unpack_mul_getD base (N + 1) ap Bvec hltP hN1_le (by omega) (by omega) (N - r) (by omega),
          unpack_mul_getD base (N + 1) an Bvec hltN hN1_le (by omega) (by omega) (N - r) (by omega)]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => N - r - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
        (fun t ht => ⟨N - r - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by have := Finset.mem_range.mp ht; omega⟩)
        (fun j hj => ?_)
      have hj_le : j ≤ N - r := by have := Finset.mem_range.mp hj; omega
      set t := N - r - j
      have hrt : r + t = N - j := by omega
      have hsubA : (ap.getD j 0 : Int) - (an.getD j 0 : Int) =
          P.getD (r + t) 0 * (((r + t).factorial * u0Den ^ (N - (r + t)) : Nat) : Int) := by
        have h1 : ap.getD j 0 = aRes.1.getD (N - j) 0 := by
          simpa [ap] using hrev_getD aRes.1 j hA.1 (by omega)
        have h2 : an.getD j 0 = aRes.2.1.getD (N - j) 0 := by
          simpa [an] using hrev_getD aRes.2.1 j hA.2.1 (by omega)
        rw [h1, h2, ← hrt]
        have hAi := hA.2.2.2 (r + t) (by omega)
        simpa [show N + 1 - 1 - (r + t) = N - (r + t) by omega] using hAi
      have hBt : Bvec.getD (N - r - j) 0 = invF.getD t 0 * u0Num ^ t :=
        hB.2 t (by rw [hinv.1]; omega)
      have hch := invFact_mul_choose N r t (by omega)
      have hchI : (((r + t).factorial : Int) * (invF.getD t 0 : Int)) =
          ((N.factorial * r.factorial : Nat) : Int) * (((r + t).choose r : Nat) : Int) := by
        exact_mod_cast hch
      rw [show (ap.getD j 0 : Int) * (Bvec.getD (N - r - j) 0 : Int) -
            (an.getD j 0 : Int) * (Bvec.getD (N - r - j) 0 : Int) =
            ((ap.getD j 0 : Int) - (an.getD j 0 : Int)) * (Bvec.getD (N - r - j) 0 : Int) by ring]
      rw [hsubA, hBt]
      push_cast
      have hsub_eq : N - (r + t) = N - r - t := by omega
      rw [hsub_eq]
      calc P.getD (r + t) 0 * (((r + t).factorial : Int) * (u0Den : Int) ^ (N - r - t)) *
            ((invF.getD t 0 : Int) * (u0Num : Int) ^ t)
          = P.getD (r + t) 0 * (((r + t).factorial : Int) * (invF.getD t 0 : Int)) *
              (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t) := by ring
        _ = P.getD (r + t) 0 * (((N.factorial * r.factorial : Nat) : Int) * (((r + t).choose r : Nat) : Int)) *
              (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t) := by rw [hchI]
        _ = ((N.factorial * r.factorial : Nat) : Int) *
              (P.getD (r + t) 0 * (((r + t).choose r : Nat) : Int) * (u0Num : Int) ^ t * (u0Den : Int) ^ (N - r - t)) := by ring
    have hcoeff := hsub.2 r (by omega) Sr hdiff_eq
    rw [hcoeff]
    simp only [Sr, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_one, mul_one]
    have hsum_eq :
        (∑ t ∈ Finset.range (N + 1 - r),
          (P.getD (r + t) 0 : ℝ) * (((r + t).choose r : Nat) : ℝ) * (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (N - r - t)) =
        (∑ t ∈ Finset.range (N + 1 - r),
          (P.getD (r + t) 0 : ℝ) * (((r + t).choose r : Nat) : ℝ) * (u0Num : ℝ) ^ t * (u0Den : ℝ) ^ (N + 1 - r - 1 - t)) := by
      refine Finset.sum_congr rfl fun t _ => by rw [show N + 1 - r - 1 - t = N - r - t by omega]
    rw [hsum_eq]
    have hpow_y : (stepNum : ℝ) ^ r * y ^ r = (u0Den : ℝ) ^ r * y' ^ r := by
      dsimp only [y']; rw [div_pow, mul_pow]; field_simp [hu0DR.ne']
    rw [mul_right_comm ((stepNum : ℝ) ^ r), hpow_y, mul_right_comm ((u0Den : ℝ) ^ r)]

def altSignList : Bool → List Int → List Int
  | _, [] => []
  | false, c :: cs => c :: altSignList true cs
  | true, c :: cs => (-c) :: altSignList false cs

private theorem altSignList_len : ∀ (neg : Bool) (l : List Int), (altSignList neg l).length = l.length
  | _, [] => rfl
  | false, _ :: cs => by simp [altSignList, altSignList_len true cs]
  | true, _ :: cs => by simp [altSignList, altSignList_len false cs]

private theorem polyEvalR_altSignList :
    ∀ (l : List Int) (neg : Bool) (x : ℝ),
      polyEvalR (altSignList neg l) x = (if neg then (-1 : ℝ) else 1) * polyEvalR l (-x)
  | [], neg, _ => by cases neg <;> simp [altSignList, polyEvalR]
  | c :: cs, false, x => by
      simp only [altSignList, polyEvalR, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [polyEvalR_altSignList cs true x]; simp only [↓reduceIte]; ring
  | c :: cs, true, x => by
      simp only [altSignList, polyEvalR, ↓reduceIte, Int.cast_neg]
      rw [polyEvalR_altSignList cs false x]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

private theorem polyEvalR_reverse_eval (l : List Int) {z : ℝ} (hz : z ≠ 0) :
    polyEvalR l.reverse z = z ^ (l.length - 1) * polyEvalR l (1 / z) := by
  rw [polyEvalR_eq_sum, polyEvalR_eq_sum, List.length_reverse]
  cases l with
  | nil => simp
  | cons c0 cs =>
    set l := c0 :: cs
    set N := l.length - 1
    have hlen : l.length = N + 1 := by simp [l, N]
    rw [hlen, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => N - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
      (fun j hj => ⟨N - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk => ?_)
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hget : l.reverse.getD k 0 = l.getD (N - k) 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (by omega), hlen, show N + 1 - 1 - k = N - k by omega]
    rw [hget, one_div, inv_pow]
    have hpow : z ^ N * (z ^ (N - k))⁻¹ = z ^ k := by
      have hsplit : z ^ N = z ^ k * z ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le hkN]
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
    calc (l.getD (N - k) 0 : ℝ) * z ^ k
        = (l.getD (N - k) 0 : ℝ) * (z ^ N * (z ^ (N - k))⁻¹) := by rw [hpow]
      _ = z ^ N * ((l.getD (N - k) 0 : ℝ) * (z ^ (N - k))⁻¹) := by ring

/-- `O(N log N)` binary-split Kronecker interval Möbius transform (`2×` Kronecker multiplies!):
`polyEvalR (polyMobiusIntervalBin P lo hi den) y = (den * (1 + y))^(P.length - 1) * polyEvalR P ((lo + hi * y) / (den * (1 + y)))`
for `P.length ≤ 65536`, `lo ≤ hi`, `0 < den`, and `0 ≤ y`. -/
def polyMobiusIntervalBin (P : List Int) (loNum hiNum den : Nat) : List Int :=
  let Gp := polyShiftBinCore P hiNum den (hiNum - loNum)
  polyShiftScaleBin (altSignList false Gp).reverse 1 1 1

theorem polyEvalR_mobiusIntervalBin (P : List Int) (loNum hiNum den : Nat)
    (hden : 0 < den) (hlo : loNum ≤ hiNum) (hP_le : P.length ≤ 65536)
    {y : ℝ} (hy : 0 ≤ y) :
    polyEvalR (polyMobiusIntervalBin P loNum hiNum den) y =
      ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
        polyEvalR P (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y))) := by
  unfold polyMobiusIntervalBin
  have h1y_pos : (0 : ℝ) < 1 + y := by linarith
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  set Gp := polyShiftBinCore P hiNum den (hiNum - loNum)
  have hGp := polyShiftBinCore_spec P hiNum den (hiNum - loNum) hden hP_le (-(1 / (1 + y)))
  rw [polyEvalR_shiftScaleBin _ 1 1 1 Nat.one_pos y]
  simp only [Nat.cast_one, one_pow, one_mul, div_one]
  rw [polyEvalR_reverse_eval _ h1y_pos.ne', altSignList_len, hGp.1, polyEvalR_altSignList]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [hGp.2]
  have harg : (((hiNum : ℝ) + ((hiNum - loNum : Nat) : ℝ) * -(1 / (1 + y))) / (den : ℝ)) =
      (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y))) := by
    rw [Nat.cast_sub hlo]
    field_simp [h1y_pos.ne', hdenR.ne']
    ring
  rw [harg, mul_pow]
  ring

private def buildMobA (u0Num u0Den : Nat) : Nat → List Nat → List Int → List Nat × List Nat × Nat
  | _, [], _ => ([], [], 1)
  | _, _, [] => ([], [], 1)
  | uNPow, f :: fs, c :: cs =>
    let (ap, an, uDPow) := buildMobA u0Num u0Den (uNPow * u0Num) fs cs
    let w := f * uNPow * uDPow
    match c with
    | .ofNat n => (n * w :: ap, 0 :: an, uDPow * u0Den)
    | .negSucc n => (0 :: ap, (n + 1) * w :: an, uDPow * u0Den)

private theorem buildMobA_spec (u0Num u0Den : Nat) :
    ∀ (fs : List Nat) (P : List Int) (j : Nat),
      fs.length = P.length →
      let r := buildMobA u0Num u0Den (u0Num ^ j) fs P
      r.1.length = P.length ∧ r.2.1.length = P.length ∧ r.2.2 = u0Den ^ P.length ∧
      ∀ i < P.length,
        (r.1.getD i 0 : Int) - (r.2.1.getD i 0 : Int) =
          P.getD i 0 * ((fs.getD i 0 * u0Num ^ (j + i) * u0Den ^ (P.length - 1 - i) : Nat) : Int) := by
  intro fs
  induction fs with
  | nil => intro P j hlen; cases P <;> simp [buildMobA] at hlen ⊢
  | cons f fs' ih =>
    intro P j hlen
    cases P with | nil => simp at hlen | cons c cs =>
    have hpow : u0Num ^ j * u0Num = u0Num ^ (j + 1) := (pow_succ _ _).symm
    have hrec := ih cs (j + 1) (by simpa using hlen)
    dsimp only [buildMobA]; rw [hpow]
    cases c with
    | ofNat n =>
      dsimp only
      refine ⟨by simp [hrec.1], by simp [hrec.2.1], by rw [hrec.2.2.1, List.length_cons, pow_succ], fun i hi => ?_⟩
      cases i with
      | zero => simp [hrec.2.2.1]
      | succ i' =>
        simp only [List.length_cons] at hi ⊢
        have h := hrec.2.2.2 i' (by omega)
        simpa [show j + 1 + i' = j + (i' + 1) by omega, show cs.length - (i' + 1) = cs.length - 1 - i' by omega] using h
    | negSucc n =>
      dsimp only
      refine ⟨by simp [hrec.1], by simp [hrec.2.1], by rw [hrec.2.2.1, List.length_cons, pow_succ], fun i hi => ?_⟩
      cases i with
      | zero => simp [hrec.2.2.1, Int.negSucc_eq]; ring
      | succ i' =>
        simp only [List.length_cons] at hi ⊢
        have h := hrec.2.2.2 i' (by omega)
        simpa [show j + 1 + i' = j + (i' + 1) by omega, show cs.length - (i' + 1) = cs.length - 1 - i' by omega] using h

private def mobSubDiv (N_fact : Nat) : List Nat → List Nat → List Nat → List Int
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | f :: fs, p :: ps, n :: ns =>
    let denom := N_fact * f
    let val : Int :=
      match Nat.ble n p with
      | true => (((p - n) / denom : Nat) : Int)
      | false => -(((n - p) / denom : Nat) : Int)
    val :: mobSubDiv N_fact fs ps ns

private theorem mobSubDiv_spec (N_fact : Nat) (hNf : 0 < N_fact) :
    ∀ (fs ps ns : List Nat),
      fs.length = ps.length → ps.length = ns.length → (∀ f ∈ fs, 0 < f) →
      (mobSubDiv N_fact fs ps ns).length = ps.length ∧
      ∀ i < ps.length,
        ∀ S : Int, (ps.getD i 0 : Int) - (ns.getD i 0 : Int) = ((N_fact * fs.getD i 0 : Nat) : Int) * S →
        (mobSubDiv N_fact fs ps ns).getD i 0 = S := by
  intro fs
  induction fs with
  | nil => intro ps ns h1 h2 _; cases ps <;> cases ns <;> simp [mobSubDiv] at h1 h2 ⊢
  | cons f fs' ih =>
    intro ps ns h1 h2 hf
    cases ps with | nil => simp at h1 | cons p ps' =>
    cases ns with | nil => simp at h2 | cons n ns' =>
    have hf0 : 0 < f := hf f (List.mem_cons_self ..)
    have hrec := ih ps' ns' (by simpa using h1) (by simpa using h2) (fun x hx => hf x (List.mem_cons_of_mem f hx))
    dsimp only [mobSubDiv]
    refine ⟨by simp [hrec.1], fun i hi S heq => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at heq ⊢
      have h := signedDiv_eq (N_fact * f) 1 p n S (Nat.mul_pos hNf hf0) heq
      simpa using h
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at heq ⊢
      exact hrec.2 i' (by omega) S heq

def polyMobiusBin (P : List Int) (u0Num u0Den : Nat) : List Int :=
  match P with
  | [] => []
  | _ =>
    if !Nat.ble P.length 65536 then polyMobiusNat P u0Num u0Den
    else
      let N := P.length - 1
      let facts := (factListGo (N + 1) 0 1).reverse
      let (ap, an, _) := buildMobA u0Num u0Den 1 facts P
      let invF := invFactMulListGo N (N + 1) N 1 []
      let N_fact := invF.headD 1
      let base := (sumNat ap + sumNat an) * sumNat invF + 1
      let pB := packNatBin base invF
      let pp := unpackNatBin base (N + 1) (packNatBin base ap * pB)
      let pn := unpackNatBin base (N + 1) (packNatBin base an * pB)
      mobSubDiv N_fact facts pp pn

theorem polyEvalR_mobiusBin (P : List Int) (u0Num u0Den : Nat) (hden : 0 < u0Den)
    {t : ℝ} (ht : 0 ≤ t) :
    polyEvalR (polyMobiusBin P u0Num u0Den) t =
      ((u0Den : ℝ) * (1 + t)) ^ (P.length - 1) *
        polyEvalR P (((u0Num : ℝ) * t) / ((u0Den : ℝ) * (1 + t))) := by
  rw [← polyEvalR_mobiusNat P u0Num u0Den hden ht]
  cases P with
  | nil => simp [polyMobiusBin, polyMobiusNat]
  | cons c0 cs =>
    set P := c0 :: cs
    set N := P.length - 1
    have hP_len : P.length = N + 1 := by simp [P, N]
    have hmob_bin_eq : polyMobiusBin P u0Num u0Den =
        if !Nat.ble P.length 65536 then polyMobiusNat P u0Num u0Den
        else
          let facts := (factListGo (N + 1) 0 1).reverse
          let (ap, an, _) := buildMobA u0Num u0Den 1 facts P
          let invF := invFactMulListGo N (N + 1) N 1 []
          let N_fact := invF.headD 1
          let base := (sumNat ap + sumNat an) * sumNat invF + 1
          let pB := packNatBin base invF
          let pp := unpackNatBin base (N + 1) (packNatBin base ap * pB)
          let pn := unpackNatBin base (N + 1) (packNatBin base an * pB)
          mobSubDiv N_fact facts pp pn := rfl
    have hmob_nat_eq : polyMobiusNat P u0Num u0Den = (polyMobiusNatGo N u0Num u0Den P N 1).reverse := rfl
    rw [hmob_bin_eq]
    cases hle : Nat.ble P.length 65536 with
    | false => simp
    | true =>
      have hP_le : P.length ≤ 65536 := Nat.le_of_ble_eq_true hle
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set factsFwd := factListGo (N + 1) 0 1
      set facts := factsFwd.reverse
      have hf_len : facts.length = N + 1 := by simp [facts, factsFwd, factListGo_len]
      have hf_getD : ∀ i ≤ N, facts.getD i 0 = (N - i).factorial := fun i hi => by
        simp only [facts, List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by rw [factListGo_len]; omega), factListGo_len, show N + 1 - 1 - i = N - i by omega]
        simpa [factsFwd, List.getD_eq_getElem?_getD] using factListGo_getD (N + 1) 0 (N - i) (by omega)
      have hf_pos : ∀ f ∈ facts, 0 < f := fun f hf => by
        rw [List.mem_iff_getElem] at hf
        obtain ⟨i, hi, rfl⟩ := hf
        have hget : facts[i] = facts.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
        rw [hget, hf_getD i (by omega)]; exact Nat.factorial_pos _
      have hA := buildMobA_spec u0Num u0Den facts P 0 (by omega)
      simp only [pow_zero, Nat.zero_add, hP_len] at hA
      set aRes := buildMobA u0Num u0Den 1 facts P
      set ap := aRes.1; set an := aRes.2.1
      set invF := invFactMulListGo N (N + 1) N 1 []
      have hinv := invFact_spec N
      have hNf : invF.headD 1 = N.factorial := hinv.2.1
      set base := (sumNat ap + sumNat an) * sumNat invF + 1
      have hN1_le : N + 1 ≤ 65536 := by omega
      set pp := unpackNatBin base (N + 1) (packNatBin base ap * packNatBin base invF)
      set pn := unpackNatBin base (N + 1) (packNatBin base an * packNatBin base invF)
      have hpp_len : pp.length = N + 1 := by
        dsimp only [pp]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
      have hpn_len : pn.length = N + 1 := by
        dsimp only [pn]; rw [unpackNatBin_eq base (N + 1) _ hN1_le, unpackNat_len]
      have hsub := mobSubDiv_spec N.factorial (Nat.factorial_pos N) facts pp pn (by omega) (by omega) hf_pos
      rw [hNf, hmob_nat_eq, polyEvalR_eq_sum, polyEvalR_eq_sum, hsub.1, hpp_len]
      have hgo_len : (polyMobiusNatGo N u0Num u0Den P N 1).length = N + 1 :=
        polyMobiusNatGo_len N u0Num u0Den P N 1
      rw [List.length_reverse, hgo_len]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
      congr 1
      set Mr : Int := ∑ j ∈ Finset.range (r + 1),
        P.getD j 0 * (((N - j).choose (r - j) : Nat) : Int) * (u0Num : Int) ^ j * (u0Den : Int) ^ (N - j)
      have hdiff_eq : (pp.getD r 0 : Int) - (pn.getD r 0 : Int) =
          ((N.factorial * facts.getD r 0 : Nat) : Int) * Mr := by
        have hltP : sumNat ap * sumNat invF < base := by
          have := Nat.mul_le_mul_right (sumNat invF) (Nat.le_add_right (sumNat ap) (sumNat an))
          dsimp only [base]; omega
        have hltN : sumNat an * sumNat invF < base := by
          have := Nat.mul_le_mul_right (sumNat invF) (Nat.le_add_left (sumNat an) (sumNat ap))
          dsimp only [base]; omega
        rw [unpack_mul_getD base (N + 1) ap invF hltP hN1_le (by rw [hA.1]; omega) (by rw [hinv.1]; omega) r (by omega),
            unpack_mul_getD base (N + 1) an invF hltN hN1_le (by rw [hA.2.1]; omega) (by rw [hinv.1]; omega) r (by omega)]
        push_cast
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, hf_getD r hrN]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
        have hAi := hA.2.2.2 j (by omega)
        rw [hf_getD j (by omega), show N + 1 - 1 - j = N - j by omega] at hAi
        have hch := invFact_mul_choose_mob N r j hjr hrN
        have hchI : (((N - j).factorial : Int) * (invF.getD (r - j) 0 : Int)) =
            ((N.factorial * (N - r).factorial : Nat) : Int) * (((N - j).choose (r - j) : Nat) : Int) := by
          exact_mod_cast hch
        rw [show (ap.getD j 0 : Int) * (invF.getD (r - j) 0 : Int) -
              (an.getD j 0 : Int) * (invF.getD (r - j) 0 : Int) =
              ((ap.getD j 0 : Int) - (an.getD j 0 : Int)) * (invF.getD (r - j) 0 : Int) by ring]
        rw [hAi]; push_cast
        calc P.getD j 0 * (((N - j).factorial : Int) * (u0Num : Int) ^ j * (u0Den : Int) ^ (N - j)) *
              (invF.getD (r - j) 0 : Int)
            = P.getD j 0 * (((N - j).factorial : Int) * (invF.getD (r - j) 0 : Int)) *
                (u0Num : Int) ^ j * (u0Den : Int) ^ (N - j) := by ring
          _ = P.getD j 0 * (((N.factorial * (N - r).factorial : Nat) : Int) * (((N - j).choose (r - j) : Nat) : Int)) *
                (u0Num : Int) ^ j * (u0Den : Int) ^ (N - j) := by rw [hchI]
          _ = ((N.factorial * (N - r).factorial : Nat) : Int) *
                (P.getD j 0 * (((N - j).choose (r - j) : Nat) : Int) * (u0Num : Int) ^ j * (u0Den : Int) ^ (N - j)) := by ring
      have hcoeff := hsub.2 r (by omega) Mr hdiff_eq
      rw [hcoeff]
      have hrev : (polyMobiusNatGo N u0Num u0Den P N 1).reverse.getD r 0 =
          (polyMobiusNatGo N u0Num u0Den P N 1).getD (N - r) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by omega), hgo_len, show N + 1 - 1 - r = N - r by omega]
      rw [hrev]
      have hget := polyMobiusNatGo_getD N u0Num u0Den P N 0 (N - r) (by omega)
      simp only [pow_zero, Nat.zero_add, show N - (N - r) = r by omega] at hget
      rw [hget]
      have hbin : binomNatGo N r 0 1 = N.choose r := by simpa using binomNatGo_spec N r 0 (by omega)
      rw [hbin]
      have hmc := mobiusCoeffNatGo_spec N u0Num u0Den r 0 0 0 P (by omega) (by omega)
      simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, sub_self, zero_mul, zero_add] at hmc
      rw [Int.cast_mul, hmc, Finset.mul_sum]
      simp only [Mr, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
      have hpowD : (u0Den : ℝ) ^ (N - r) * (u0Den : ℝ) ^ (r - j) = (u0Den : ℝ) ^ (N - j) := by
        rw [← pow_add, show N - r + (r - j) = N - j by omega]
      push_cast
      calc ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) * (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (N - j)
          = ((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) * (u0Num : ℝ) ^ j *
              ((u0Den : ℝ) ^ (N - r) * (u0Den : ℝ) ^ (r - j)) := by rw [hpowD]
        _ = (u0Den : ℝ) ^ (N - r) * (((P.getD j 0 : Int) : ℝ) * (((N - j).choose (r - j) : Nat) : ℝ) *
              (u0Num : ℝ) ^ j * (u0Den : ℝ) ^ (r - j)) := by ring

structure CeCertSlimI where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int
  P : List Int
  Q : List Int
  wP : SosWitnessSlimI
  wQR : SosWitnessSlimI
  wQL : SosWitnessSlimI

def checkCeCertSlimAux (d u0Num u0Den scP scQ gNum gDen : Nat) (P Q : List Int)
    (wP wQR wQL : SosWitnessSlimI) : Bool :=
  match P, Q with
  | P0 :: _, Q0 :: _ =>
    0 < P0 && 0 < Q0 &&
    checkSosSlimI (polyScaleI (-1) (polyShiftScaleBin P u0Num u0Den scP)) wP &&
    checkSosSlimI (polyShiftScaleBin Q u0Num u0Den scQ) wQR &&
    checkSosSlimI (polyMobiusBin Q u0Num u0Den) wQL &&
    decide (u0Num ^ d * 5000000 ^ d * P0.toNat ^ 2 * gDen ^ d ≤
            u0Den ^ d * 31415926 ^ d * Q0.toNat ^ 2 * gNum ^ d)
  | _, _ => false

def checkCeCertSlimI (c : CeCertSlimI) (gNum gDen : Nat) : Bool :=
  if 0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.scP && 0 < c.scQ && 0 < gDen && 0 < c.a.length then
    checkLagPairBin c.d c.a c.P c.Q &&
    checkCeCertSlimAux c.d c.u0Num c.u0Den c.scP c.scQ gNum gDen c.P c.Q c.wP c.wQR c.wQL
  else false

theorem checkCeCertSlimI_sound (c : CeCertSlimI) (gNum gDen : Nat)
    (hchk : checkCeCertSlimI c gNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkCeCertSlimI at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    rcases hpos with ⟨⟨⟨⟨⟨⟨hd, hu0N⟩, hu0D⟩, hscP⟩, hscQ⟩, hgD⟩, haLen⟩
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlagchk, hchk⟩
    set P := c.P
    set Q := c.Q
    change checkCeCertSlimAux c.d c.u0Num c.u0Den c.scP c.scQ gNum gDen P Q c.wP c.wQR c.wQL = true at hchk
    unfold checkCeCertSlimAux at hchk
    cases hP_cons : P with
    | nil => rw [hP_cons] at hchk; simp at hchk
    | cons P0 Ps =>
      cases hQ_cons : Q with
      | nil => rw [hP_cons, hQ_cons] at hchk; simp at hchk
      | cons Q0 Qs =>
        rw [hP_cons, hQ_cons] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hP0_pos, hQ0_pos⟩, hchkP⟩, hchkQR⟩, hchkQL⟩, hbound⟩
        rw [← hP_cons] at hchkP
        rw [← hQ_cons] at hchkQR hchkQL
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
        have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P u := fun u => by
          rw [(checkLagPairBin_eval c.d hd c.a P Q hlagchk u).1,
              (polyEvalR_buildLagNat c.d c.a u).1, polyEvalR_buildLaguerreComb hd false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [(checkLagPairBin_eval c.d hd c.a P Q hlagchk u).2,
              (polyEvalR_buildLagNat c.d c.a u).2, polyEvalR_buildLaguerreComb hd true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P 0 = (P0 : ℝ) := by simp [hP_cons, polyEvalR]
        have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := by simp [hQ_cons, polyEvalR]
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        have hP_le : ∀ u : ℝ, u0 ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu
          rw [hP_eq u]
          let y : ℝ := (u - u0) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosSlimI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleBin P c.u0Num c.u0Den c.scP hu0D y] at hsos
          have harg : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y) / (c.u0Den : ℝ) = u := by
            have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
            have hscPR_ne : (c.scP : ℝ) ≠ 0 := hscPR.ne'
            simp only [y, u0]; field_simp [hu0DR, hscPR_ne]; ring
          rw [harg] at hsos
          have hpow_pos : (0 : ℝ) < (c.u0Den : ℝ) ^ (P.length - 1) := pow_pos (by exact_mod_cast hu0D) _
          have hneg : 0 ≤ -(polyEvalR P u) := by
            simp only [Int.cast_neg, Int.cast_one] at hsos
            have : 0 ≤ (c.u0Den : ℝ) ^ (P.length - 1) * -(polyEvalR P u) := by linarith
            exact nonneg_of_mul_nonneg_right this hpow_pos
          linarith
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu
          rw [hQ_eq u]
          by_cases hge : u0 ≤ u
          · let y : ℝ := (u - u0) / (c.scQ : ℝ)
            have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosSlimI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleBin Q c.u0Num c.u0Den c.scQ hu0D y] at hsos
            have harg : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scQ : ℝ) * y) / (c.u0Den : ℝ) = u := by
              have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
              have hscQR_ne : (c.scQ : ℝ) ≠ 0 := hscQR.ne'
              simp only [y, u0]; field_simp [hu0DR, hscQR_ne]; ring
            rw [harg] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (by exact_mod_cast hu0D) _)
          · have hu_lt : u < u0 := not_le.mp hge
            let t : ℝ := u / (u0 - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosSlimI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusBin Q c.u0Num c.u0Den hu0D ht_nn] at hsos
            have harg : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
              have h1 : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u0 * t / (1 + t) := by
                dsimp only [u0]; field_simp [hu0DR, h1t]
              rw [h1]
              have hsub : u0 - u ≠ 0 := by linarith
              rw [div_eq_iff h1t]; dsimp only [t]; field_simp [hsub]; ring
            rw [harg] at hsos
            have hden_pos : (0 : ℝ) < ((c.u0Den : ℝ) * (1 + t)) ^ (Q.length - 1) :=
              pow_pos (mul_pos (by exact_mod_cast hu0D) (by linarith)) _
            exact nonneg_of_mul_nonneg_right hsos hden_pos
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := cohn_elkies_upperTriangular hd R hR_upper' hdiag coeffs hu0_pos
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hP_le hQ_ge
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _
        refine hv_le.trans (mul_le_mul_of_nonneg_right ?_ hdet_nn)
        have hP0_eq : (P0.toNat : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
          exact_mod_cast this
        have hQ0_eq : (Q0.toNat : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
          exact_mod_cast this
        have hpi : ((15707963 : ℝ) / 5000000) < Real.pi := pi_gt_ce_fast
        have hRHS_nn : 0 ≤ (gNum : ℝ) / (gDen : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpow_le :
            ((u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
          have h2pi : (31415926 : ℝ) / 5000000 < 2 * Real.pi := by linarith
          have hu0_2pi : u0 / (2 * Real.pi) ≤ (c.u0Num : ℝ) * 5000000 / ((c.u0Den : ℝ) * 31415926) := by
            have h1 : u0 / (2 * Real.pi) ≤ u0 / ((31415926 : ℝ) / 5000000) :=
              div_le_div_of_nonneg_left hu0_pos.le (by positivity) h2pi.le
            refine h1.trans_eq ?_; simp only [u0]
            have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
            field_simp [hu0DR]
          have hrpow :
              (((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d = ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hP0R.le hQ0R.le)]
            have hdR : (c.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
            have hmul : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := div_mul_cancel₀ 2 hdR
            rw [hmul, Real.rpow_two]
          rw [mul_pow, hrpow]
          have hstep1 :
              (u0 / (2 * Real.pi)) ^ c.d * ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) ≤
                ((c.u0Num : ℝ) * 5000000 / ((c.u0Den : ℝ) * 31415926)) ^ c.d *
                  ((P0 : ℝ) / (Q0 : ℝ)) ^ (2 : Nat) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg hu0_pos.le (by positivity)) hu0_2pi c.d)
              (sq_nonneg _)
          refine hstep1.trans ?_
          have hboundR :
              ((c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
            exact_mod_cast hbound
          push_cast at hboundR
          rw [hP0_eq, hQ0_eq] at hboundR
          have hu0DR : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0D
          have hgDR : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgD
          rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, div_mul_div_comm,
            div_le_div_iff₀ (mul_pos (mul_pos (pow_pos hu0DR _) (by positivity)) (sq_pos_of_pos hQ0R))
              (pow_pos hgDR _)]
          linarith
        have hd_ne : c.d ≠ 0 := Nat.ne_of_gt hd
        by_contra hlt; push Not at hlt
        have hstrict :
            ((gNum : ℝ) / (gDen : ℝ)) ^ c.d <
              ((u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d :=
          pow_lt_pow_left₀ hlt hRHS_nn hd_ne
        linarith
  · cases hchk

end HermiteSVP.Bkz.CohnElkiesFast
