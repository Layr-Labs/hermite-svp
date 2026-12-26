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

def checkSosSlimI (F : List Int) (w : SosWitnessSlimI) : Bool :=
  0 < w.M &&
  (if w.N.isEmpty then
     polyLeListI [] F
   else
     polyLeListI
       (polyMulI (polyAddI (polyMulI w.A w.A) (polyMulI w.B w.B)) (polyOfNat w.N))
       (polyScaleI (w.M : Int) F))

theorem checkSosSlimI_sound (F : List Int) (w : SosWitnessSlimI) (hchk : checkSosSlimI F w = true) :
    ∀ y : ℝ, 0 ≤ y → 0 ≤ polyEvalR F y := by
  simp only [checkSosSlimI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hM, hbody⟩
  intro y hy
  by_cases hempty : w.N.isEmpty = true
  · simp only [hempty, ↓reduceIte] at hbody
    have hle := polyEvalR_le_of_polyLeListI [] F hbody y hy
    simpa [polyEvalR] using hle
  · have hf : w.N.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hbody
    have hle := polyEvalR_le_of_polyLeListI _ _ hbody y hy
    rw [polyEvalR_mul, polyEvalR_add, polyEvalR_mul, polyEvalR_mul, polyEvalR_scale] at hle
    have hsq : 0 ≤ polyEvalR w.A y * polyEvalR w.A y + polyEvalR w.B y * polyEvalR w.B y :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hN : 0 ≤ polyEvalR (polyOfNat w.N) y := polyEvalR_ofNat_nonneg w.N hy
    have hMpos : (0 : ℝ) < ((w.M : Int) : ℝ) := by exact_mod_cast hM
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hsq hN).trans hle) hMpos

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
    checkSosSlimI (polyScaleI (-1) (polyShiftScaleNat P u0Num u0Den scP)) wP &&
    checkSosSlimI (polyShiftScaleNat Q u0Num u0Den scQ) wQR &&
    checkSosSlimI (polyMobiusNat Q u0Num u0Den) wQL &&
    decide (u0Num ^ d * 5000000 ^ d * P0.toNat ^ 2 * gDen ^ d ≤
            u0Den ^ d * 31415926 ^ d * Q0.toNat ^ 2 * gNum ^ d)
  | _, _ => false

def checkCeCertSlimI (c : CeCertSlimI) (gNum gDen : Nat) : Bool :=
  if 0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.scP && 0 < c.scQ && 0 < gDen && 0 < c.a.length then
    checkLagPairFast c.d c.a c.P c.Q &&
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
    unfold checkLagPairFast at hlagchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hlagchk
    rcases hlagchk with ⟨hP_lag, hQ_lag⟩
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
          rw [show P = (buildLagNat c.d c.a).1 from hP_lag.symm,
              (polyEvalR_buildLagNat c.d c.a u).1, polyEvalR_buildLaguerreComb hd false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [show Q = (buildLagNat c.d c.a).2 from hQ_lag.symm,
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
          rw [polyEvalR_scale, polyEvalR_shiftScaleNat P c.u0Num c.u0Den c.scP hu0D y] at hsos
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
            rw [polyEvalR_shiftScaleNat Q c.u0Num c.u0Den c.scQ hu0D y] at hsos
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
            rw [polyEvalR_mobiusNat Q c.u0Num c.u0Den hu0D ht_nn] at hsos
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
