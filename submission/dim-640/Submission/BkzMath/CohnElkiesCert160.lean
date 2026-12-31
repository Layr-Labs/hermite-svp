import Submission.BkzMath.CohnElkies

/-!
# Fast Pure-`Nat` Sum-of-Squares Certificate Verifier for Cohn–Elkies (2003)

This module defines a fast pure-`Nat` executable certificate checker `checkCeCertI` and proves its
soundness theorem `checkCeCertI_sound` against `CohnElkies.cohn_elkies_upperTriangular`.

Instead of constructing `List Int` polynomials with `O(N^3)` Möbius/Laguerre loops inside Lean's
kernel, `checkCeCertI` verifies each polynomial SOS identity
`M * F(y) = (A(y)^2 + B(y)^2) * N(y) + R(y)` in `ℤ[y]` by:
1. Computing an explicit `ℓ¹` coefficient bound `B > ‖M * F‖₁ + ‖(A^2 + B^2) * N + R‖₁`,
2. Evaluating both sides at the single natural integer `y = B` using pure-`Nat` GMP arithmetic
   and the homogenized 3-term Laguerre recurrence
   `H_{k+2}(U, V) = ((4k + 4 + d) V - 2 U) H_{k+1}(U, V) - 2(k + 1)(2k + d) V^2 H_k(U, V)`,
3. Concluding exact polynomial equality in `ℤ[y]` via unique base-`B` representation.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.CohnElkiesCert160

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies

/-! ## Section 1: Pure-`Nat` Signed Integer Arithmetic (`SInt`) -/

/-- Sign-magnitude integer built directly on native GMP `Nat` primitives so kernel reduction
never unfolds `Int.add`, `Int.mul`, `HAdd`, `HMul`, or `Decidable`. -/
inductive SInt where
  | pos : Nat → SInt
  | neg : Nat → SInt

def SInt.toInt : SInt → Int
  | .pos n => (n : Int)
  | .neg n => -(n : Int)

def SInt.ofInt : Int → SInt
  | .ofNat n => .pos n
  | .negSucc n => .neg (Nat.add n 1)

def SInt.negate : SInt → SInt
  | .pos n => .neg n
  | .neg n => .pos n

def SInt.abs : SInt → Nat
  | .pos n => n
  | .neg n => n

def SInt.add : SInt → SInt → SInt
  | .pos a, .pos b => .pos (Nat.add a b)
  | .neg a, .neg b => .neg (Nat.add a b)
  | .pos a, .neg b =>
      match Nat.ble b a with
      | true => .pos (Nat.sub a b)
      | false => .neg (Nat.sub b a)
  | .neg a, .pos b =>
      match Nat.ble a b with
      | true => .pos (Nat.sub b a)
      | false => .neg (Nat.sub a b)

def SInt.sub : SInt → SInt → SInt
  | .pos a, .neg b => .pos (Nat.add a b)
  | .neg a, .pos b => .neg (Nat.add a b)
  | .pos a, .pos b =>
      match Nat.ble b a with
      | true => .pos (Nat.sub a b)
      | false => .neg (Nat.sub b a)
  | .neg a, .neg b =>
      match Nat.ble a b with
      | true => .pos (Nat.sub b a)
      | false => .neg (Nat.sub a b)

def SInt.mulNat (k : Nat) : SInt → SInt
  | .pos a => .pos (Nat.mul k a)
  | .neg a => .neg (Nat.mul k a)

def SInt.mul : SInt → SInt → SInt
  | .pos a, .pos b => .pos (Nat.mul a b)
  | .neg a, .neg b => .pos (Nat.mul a b)
  | .pos a, .neg b => .neg (Nat.mul a b)
  | .neg a, .pos b => .neg (Nat.mul a b)

def SInt.sqNat : SInt → Nat
  | .pos a => Nat.mul a a
  | .neg a => Nat.mul a a

def SInt.eqNat (s : SInt) (m : Nat) : Bool :=
  match s with
  | .pos a => Nat.beq a m
  | .neg a =>
      match Nat.beq a 0 with
      | true => Nat.beq m 0
      | false => false

def toSIntList : List Int → List SInt
  | [] => []
  | c :: cs => SInt.ofInt c :: toSIntList cs

private theorem nat_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hnot : ¬ a ≤ b := by
    intro hle
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr hle
    rw [h] at ht
    cases ht
  omega

private theorem SInt.toInt_ofInt (z : Int) : (SInt.ofInt z).toInt = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
      change -((Nat.add n 1 : Nat) : Int) = Int.negSucc n
      simp only [Nat.add_eq]
      omega

private theorem SInt.toInt_negate (s : SInt) : s.negate.toInt = -s.toInt := by
  cases s <;> simp [SInt.negate, SInt.toInt]

private theorem SInt.abs_eq_natAbs (s : SInt) : s.abs = s.toInt.natAbs := by
  cases s <;> simp [SInt.abs, SInt.toInt]

private theorem SInt.toInt_add (x y : SInt) : (SInt.add x y).toInt = x.toInt + y.toInt := by
  cases x with
  | pos a =>
      cases y with
      | pos b => simp [SInt.add, SInt.toInt]
      | neg b =>
          simp only [SInt.add, SInt.toInt]
          cases h : Nat.ble b a
          · have hlt : a < b := nat_ble_false h
            simp only [Nat.sub_eq]; omega
          · have hle : b ≤ a := Nat.ble_eq.mp h
            simp only [Nat.sub_eq]; omega
  | neg a =>
      cases y with
      | pos b =>
          simp only [SInt.add, SInt.toInt]
          cases h : Nat.ble a b
          · have hlt : b < a := nat_ble_false h
            simp only [Nat.sub_eq]; omega
          · have hle : a ≤ b := Nat.ble_eq.mp h
            simp only [Nat.sub_eq]; omega
      | neg b =>
          simp only [SInt.add, SInt.toInt, Nat.add_eq]
          omega

private theorem SInt.toInt_sub (x y : SInt) : (SInt.sub x y).toInt = x.toInt - y.toInt := by
  cases x with
  | pos a =>
      cases y with
      | pos b =>
          simp only [SInt.sub, SInt.toInt]
          cases h : Nat.ble b a
          · have hlt : a < b := nat_ble_false h
            simp only [Nat.sub_eq]; omega
          · have hle : b ≤ a := Nat.ble_eq.mp h
            simp only [Nat.sub_eq]; omega
      | neg b =>
          simp only [SInt.sub, SInt.toInt, Nat.add_eq]; omega
  | neg a =>
      cases y with
      | pos b =>
          simp only [SInt.sub, SInt.toInt, Nat.add_eq]; omega
      | neg b =>
          simp only [SInt.sub, SInt.toInt]
          cases h : Nat.ble a b
          · have hlt : b < a := nat_ble_false h
            simp only [Nat.sub_eq]; omega
          · have hle : a ≤ b := Nat.ble_eq.mp h
            simp only [Nat.sub_eq]; omega

private theorem SInt.toInt_mulNat (k : Nat) (x : SInt) :
    (SInt.mulNat k x).toInt = (k : Int) * x.toInt := by
  cases x <;> simp [SInt.mulNat, SInt.toInt]

private theorem SInt.toInt_mul (x y : SInt) : (SInt.mul x y).toInt = x.toInt * y.toInt := by
  cases x <;> cases y <;> simp [SInt.mul, SInt.toInt]

private theorem SInt.sqNat_cast (x : SInt) : ((x.sqNat : Nat) : Int) = x.toInt ^ 2 := by
  cases x <;> simp [SInt.sqNat, SInt.toInt, sq]

private theorem SInt.toInt_eq_of_eqNat {s : SInt} {m : Nat} (h : s.eqNat m = true) :
    s.toInt = (m : Int) := by
  cases s with
  | pos a =>
      have hab : a = m := by simpa [SInt.eqNat, Nat.beq_eq] using h
      simp [SInt.toInt, hab]
  | neg a =>
      simp only [SInt.eqNat] at h
      cases ha : Nat.beq a 0 <;> rw [ha] at h
      · simp at h
      · have ha0 : a = 0 := by simpa [Nat.beq_eq] using ha
        have hm0 : m = 0 := by simpa [Nat.beq_eq] using h
        simp [SInt.toInt, ha0, hm0]

/-! ## Section 2: `ℓ¹`-Norm and Unique Base-`B` Representation in `ℤ[X]` -/

private noncomputable def polyL1 (p : Polynomial ℤ) : ℕ :=
  p.sum fun _ c => c.natAbs

private theorem polyL1_eq_sum_range (p : Polynomial ℤ) (n : ℕ)
    (hn : ∀ i, n ≤ i → p.coeff i = 0) :
    polyL1 p = ∑ i ∈ Finset.range n, (p.coeff i).natAbs := by
  unfold polyL1
  rw [Polynomial.sum_def]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [Finset.mem_range]
    by_contra hge
    exact Polynomial.mem_support_iff.mp hi (hn i (Nat.le_of_not_lt hge))
  · intro i _ hi
    have hc : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
    simp [hc]

private theorem polyL1_zero : polyL1 0 = 0 := by
  rw [polyL1_eq_sum_range 0 0 (fun _ _ => rfl)]
  simp

private theorem polyL1_C (a : ℤ) : polyL1 (Polynomial.C a) = a.natAbs := by
  rw [polyL1_eq_sum_range (Polynomial.C a) 1]
  · simp
  · intro i hi
    rw [Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]

private theorem polyL1_neg (p : Polynomial ℤ) : polyL1 (-p) = polyL1 p := by
  have hn : ∀ i, p.natDegree + 1 ≤ i → p.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyL1_eq_sum_range (-p) (p.natDegree + 1) (fun i hi => by simp [hn i hi]),
      polyL1_eq_sum_range p (p.natDegree + 1) hn]
  refine Finset.sum_congr rfl fun i _ => by simp

private theorem polyL1_add_le (p q : Polynomial ℤ) :
    polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  let n := max p.natDegree q.natDegree + 1
  have hp : ∀ i, n ≤ i → p.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hq : ∀ i, n ≤ i → q.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyL1_eq_sum_range (p + q) n (fun i hi => by simp [hp i hi, hq i hi]),
      polyL1_eq_sum_range p n hp, polyL1_eq_sum_range q n hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Polynomial.coeff_add] using Int.natAbs_add_le (p.coeff i) (q.coeff i)

private theorem polyL1_sub_le (p q : Polynomial ℤ) :
    polyL1 (p - q) ≤ polyL1 p + polyL1 q := by
  rw [sub_eq_add_neg]
  simpa [polyL1_neg] using polyL1_add_le p (-q)

private theorem polyL1_C_mul (a : ℤ) (p : Polynomial ℤ) :
    polyL1 (Polynomial.C a * p) = a.natAbs * polyL1 p := by
  let n := p.natDegree + 1
  have hp : ∀ i, n ≤ i → p.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyL1_eq_sum_range (Polynomial.C a * p) n (fun i hi => by simp [hp i hi]),
      polyL1_eq_sum_range p n hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [Int.natAbs_mul]

private theorem polyL1_X_mul (p : Polynomial ℤ) : polyL1 (Polynomial.X * p) = polyL1 p := by
  let n := p.natDegree + 1
  have hp : ∀ i, n ≤ i → p.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hxp : ∀ i, n + 1 ≤ i → (Polynomial.X * p).coeff i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
        rw [Polynomial.coeff_X_mul]
        exact hp i (by omega)
  rw [polyL1_eq_sum_range (Polynomial.X * p) (n + 1) hxp,
      polyL1_eq_sum_range p n hp, Finset.sum_range_succ']
  simp [Polynomial.coeff_X_mul]

private theorem polyL1_divX_add (p : Polynomial ℤ) :
    polyL1 p = (p.coeff 0).natAbs + polyL1 p.divX := by
  let n := p.natDegree + 1
  have hp : ∀ i, n + 1 ≤ i → p.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hd : ∀ i, n ≤ i → p.divX.coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_divX]
    exact hp (i + 1) (by omega)
  rw [polyL1_eq_sum_range p (n + 1) hp, polyL1_eq_sum_range p.divX n hd,
      Finset.sum_range_succ', add_comm]
  simp [Polynomial.coeff_divX]

private theorem polyL1_mul_le_aux :
    ∀ (n : ℕ) (p q : Polynomial ℤ), (∀ i, n ≤ i → p.coeff i = 0) →
      polyL1 (p * q) ≤ polyL1 p * polyL1 q
  | 0, p, q, hp => by
      have hp0 : p = 0 := by ext i; exact hp i (Nat.zero_le i)
      simp [hp0, polyL1_zero]
  | n + 1, p, q, hp => by
      have hdecomp : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) :=
        (Polynomial.X_mul_divX_add p).symm
      have hd : ∀ i, n ≤ i → p.divX.coeff i = 0 := fun i hi => by
        rw [Polynomial.coeff_divX]; exact hp (i + 1) (by omega)
      have ih := polyL1_mul_le_aux n p.divX q hd
      have hmul : p * q = Polynomial.X * (p.divX * q) + Polynomial.C (p.coeff 0) * q := by
        conv_lhs => rw [hdecomp]
        ring
      calc
        polyL1 (p * q)
            = polyL1 (Polynomial.X * (p.divX * q) + Polynomial.C (p.coeff 0) * q) := by rw [hmul]
        _ ≤ polyL1 (Polynomial.X * (p.divX * q)) + polyL1 (Polynomial.C (p.coeff 0) * q) :=
              polyL1_add_le _ _
        _ = polyL1 (p.divX * q) + (p.coeff 0).natAbs * polyL1 q := by
              rw [polyL1_X_mul, polyL1_C_mul]
        _ ≤ polyL1 p.divX * polyL1 q + (p.coeff 0).natAbs * polyL1 q :=
              Nat.add_le_add_right ih _
        _ = ((p.coeff 0).natAbs + polyL1 p.divX) * polyL1 q := by ring
        _ = polyL1 p * polyL1 q := by rw [← polyL1_divX_add]

private theorem polyL1_mul_le (p q : Polynomial ℤ) :
    polyL1 (p * q) ≤ polyL1 p * polyL1 q :=
  polyL1_mul_le_aux (p.natDegree + 1) p q fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem polyL1_C_add_C_mul_X_le (a b : ℕ) :
    polyL1 (Polynomial.C (a : ℤ) + Polynomial.C (b : ℤ) * Polynomial.X) ≤ a + b := by
  have h1 : polyL1 (Polynomial.C (a : ℤ) + Polynomial.C (b : ℤ) * Polynomial.X) ≤
      polyL1 (Polynomial.C (a : ℤ)) + polyL1 (Polynomial.C (b : ℤ) * Polynomial.X) :=
    polyL1_add_le _ _
  have hX : polyL1 (Polynomial.X : Polynomial ℤ) = 1 := by
    rw [polyL1_eq_sum_range Polynomial.X 2]
    · simp [Finset.sum_range_succ]
    · intro i hi
      rw [Polynomial.coeff_X]
      have : 1 ≠ i := by omega
      simp [this]
  have h2 : polyL1 (Polynomial.C (b : ℤ) * Polynomial.X) = b := by
    rw [polyL1_C_mul, hX]; simp
  rw [polyL1_C, h2] at h1
  simpa using h1

private theorem natAbs_coeff_zero_le_polyL1 (p : Polynomial ℤ) :
    (p.coeff 0).natAbs ≤ polyL1 p := by
  rw [polyL1_divX_add]
  exact Nat.le_add_right _ _

private theorem poly_eq_zero_of_eval_eq_zero_aux :
    ∀ (n : ℕ) (p : Polynomial ℤ) (B : ℕ),
      (∀ i, n ≤ i → p.coeff i = 0) → polyL1 p < B → p.eval (B : ℤ) = 0 → p = 0
  | 0, p, _, hp, _, _ => by ext i; exact hp i (Nat.zero_le i)
  | n + 1, p, B, hp, hB, heval => by
      have hdecomp : Polynomial.X * p.divX + Polynomial.C (p.coeff 0) = p :=
        Polynomial.X_mul_divX_add p
      have heval' : (B : ℤ) * p.divX.eval (B : ℤ) + p.coeff 0 = 0 := by
        have := congrArg (Polynomial.eval (B : ℤ)) hdecomp
        simpa [heval] using this
      have hc0_eq : p.coeff 0 = -((B : ℤ) * p.divX.eval (B : ℤ)) := by omega
      have hc0_abs : (p.coeff 0).natAbs = B * (p.divX.eval (B : ℤ)).natAbs := by
        rw [hc0_eq, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      have hc0_lt : (p.coeff 0).natAbs < B := lt_of_le_of_lt (natAbs_coeff_zero_le_polyL1 p) hB
      have hq_abs : (p.divX.eval (B : ℤ)).natAbs = 0 := by
        by_contra hne
        have h1 : 1 ≤ (p.divX.eval (B : ℤ)).natAbs := Nat.pos_of_ne_zero hne
        have h2 : B ≤ B * (p.divX.eval (B : ℤ)).natAbs := Nat.le_mul_of_pos_right B h1
        omega
      have hq_eval : p.divX.eval (B : ℤ) = 0 := Int.natAbs_eq_zero.mp hq_abs
      have hc0_zero : p.coeff 0 = 0 := by rw [hc0_eq, hq_eval, mul_zero, neg_zero]
      have hdiv_L1 : polyL1 p.divX < B := by
        rw [polyL1_divX_add] at hB
        omega
      have hdiv_deg : ∀ i, n ≤ i → p.divX.coeff i = 0 := fun i hi => by
        rw [Polynomial.coeff_divX]; exact hp (i + 1) (by omega)
      have hdiv_zero : p.divX = 0 :=
        poly_eq_zero_of_eval_eq_zero_aux n p.divX B hdiv_deg hdiv_L1 hq_eval
      rw [← hdecomp, hdiv_zero, hc0_zero]
      simp

private theorem poly_eq_of_eval_eq {p q : Polynomial ℤ} {B : ℕ}
    (hB : polyL1 p + polyL1 q < B) (heval : p.eval (B : ℤ) = q.eval (B : ℤ)) :
    p = q := by
  have hsub : p - q = 0 :=
    poly_eq_zero_of_eval_eq_zero_aux ((p - q).natDegree + 1) (p - q) B
      (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      (lt_of_le_of_lt (polyL1_sub_le p q) hB)
      (by simp [heval])
  exact sub_eq_zero.mp hsub

/-! ## Section 3: 3-Term Recurrence for Generalized Laguerre Polynomials -/

private theorem ringChoose_absorb_right (y : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose y (m + 1) = (y - (m : ℝ)) * Ring.choose y m := by
  have h := Ring.choose_smul_choose y (Nat.le_succ m)
  have hch : Nat.choose (m + 1) m = m + 1 := Nat.choose_succ_self_right m
  have hsub : m + 1 - m = 1 := by omega
  rw [hch, hsub, Ring.choose_one_right, nsmul_eq_mul] at h
  linarith

private theorem ringChoose_absorb_both (y : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose (y + 1) (m + 1) = (y + 1) * Ring.choose y m := by
  have h := Ring.choose_smul_choose (y + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hch : Nat.choose (m + 1) 1 = m + 1 := Nat.choose_one_right (m + 1)
  have hsub : m + 1 - 1 = m := by omega
  rw [hch, hsub, Ring.choose_one_right, nsmul_eq_mul] at h
  have hy : y + 1 - ((1 : ℕ) : ℝ) = y := by push_cast; ring
  rw [hy] at h
  exact h

private theorem laguerrePoly_zero_arg (α : ℝ) (k : ℕ) :
    laguerrePoly α k 0 = Ring.choose (α + (k : ℝ)) k := by
  unfold laguerrePoly
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  have hrest :
      ∑ j ∈ Finset.range k,
        ((-0 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * Ring.choose (α + (k : ℝ)) (k - (j + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]
  rw [hrest, zero_add]

private theorem laguerrePoly_zero_idx (α x : ℝ) : laguerrePoly α 0 x = 1 := by
  simp [laguerrePoly]

private theorem laguerrePoly_one_idx (α x : ℝ) : laguerrePoly α 1 x = α + 1 - x := by
  simp [laguerrePoly, Finset.sum_range_succ]
  ring

private theorem laguerrePoly_recurrence (α x : ℝ) (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * laguerrePoly α (k + 2) x =
      (2 * ((k + 1 : ℕ) : ℝ) + α + 1 - x) * laguerrePoly α (k + 1) x -
        (((k + 1 : ℕ) : ℝ) + α) * laguerrePoly α k x := by
  -- Express all sums over `Finset.range (k + 3)` using extended term functions.
  let c : ℕ → ℕ → ℝ := fun n j =>
    if j ≤ n then ((-x) ^ j / (j.factorial : ℝ)) * Ring.choose (α + (n : ℝ)) (n - j) else 0
  have hlag : ∀ n, n ≤ k + 2 → laguerrePoly α n x = ∑ j ∈ Finset.range (k + 3), c n j := by
    intro n hn
    unfold laguerrePoly
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k + 3))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [c, hj']
    · intro j _ hj
      have hj' : ¬ j ≤ n := by
        rw [Finset.mem_range] at hj; omega
      simp [c, hj']
  -- Termwise shift for `(-x) * laguerrePoly α (k + 1) x`
  let sx : ℕ → ℝ := fun j =>
    match j with
    | 0 => 0
    | j' + 1 => (-x) * c (k + 1) j'
  have hmulx : (-x) * laguerrePoly α (k + 1) x = ∑ j ∈ Finset.range (k + 3), sx j := by
    rw [laguerrePoly, Finset.mul_sum]
    conv_rhs => rw [show k + 3 = (k + 2) + 1 from rfl, Finset.sum_range_succ']
    simp only [sx, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [c, hj']
  have hrhs :
      (2 * ((k + 1 : ℕ) : ℝ) + α + 1 - x) * laguerrePoly α (k + 1) x -
        (((k + 1 : ℕ) : ℝ) + α) * laguerrePoly α k x =
      ∑ j ∈ Finset.range (k + 3),
        ((2 * ((k + 1 : ℕ) : ℝ) + α + 1) * c (k + 1) j + sx j -
          (((k + 1 : ℕ) : ℝ) + α) * c k j) := by
    have hsplit :
        (2 * ((k + 1 : ℕ) : ℝ) + α + 1 - x) * laguerrePoly α (k + 1) x =
          (2 * ((k + 1 : ℕ) : ℝ) + α + 1) * laguerrePoly α (k + 1) x +
            (-x) * laguerrePoly α (k + 1) x := by ring
    rw [hsplit, hmulx, hlag (k + 1) (by omega), hlag k (by omega),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hlag (k + 2) le_rfl, Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < k + 3 := Finset.mem_range.mp hj
  -- Check each case of `j` by multiplying out `((-x)^j / j!)`.
  by_cases hj0 : j = 0
  · subst hj0
    simp only [c, sx, Nat.zero_le, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, Nat.sub_zero, add_zero]
    have habs1 := ringChoose_absorb_both (α + ((k + 1 : ℕ) : ℝ)) (k + 1)
    have habs2 := ringChoose_absorb_both (α + (k : ℝ)) k
    have hcast1 : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1] at habs1
    rw [hcast2] at habs2
    push_cast at habs1 habs2 ⊢
    linarith
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simp only [Nat.succ_eq_add_one] at hj hj_lt ⊢
    have hfac_j' : (j'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
    have hsx_eq :
        sx (j' + 1) =
          ((-x) ^ (j' + 1) / ((j' + 1).factorial : ℝ)) *
            (((j' + 1 : ℕ) : ℝ) * Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1 - j')) := by
      have hj'_le : j' ≤ k + 1 := by omega
      simp only [sx, c, hj'_le, ↓reduceIte, pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hsucc_ne : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfac_j', hsucc_ne]
    by_cases htop : j' + 1 = k + 2
    · have hj'_eq : j' = k + 1 := by omega
      subst j'
      have hnot1 : ¬ k + 2 ≤ k + 1 := by omega
      have hnot2 : ¬ k + 2 ≤ k := by omega
      have h12 : k + 1 + 1 = k + 2 := rfl
      rw [h12]
      simp only [c, hnot1, hnot2, ↓reduceIte, Nat.le_refl, Nat.sub_self, Ring.choose_zero_right,
        mul_zero, zero_add, sub_zero, hsx_eq]
      ring
    · by_cases hmid : j' + 1 = k + 1
      · have hj'_eq : j' = k := by omega
        subst j'
        have hnot2 : ¬ k + 1 ≤ k := by omega
        have hsub1 : k + 2 - (k + 1) = 1 := by omega
        have hsub2 : k + 1 - k = 1 := by omega
        have hle12 : k + 1 ≤ k + 2 := by omega
        simp only [c, hnot2, hle12, ↓reduceIte, Nat.le_refl, Nat.sub_self, hsub1, hsub2,
          Ring.choose_zero_right, Ring.choose_one_right, mul_zero, sub_zero, hsx_eq]
        push_cast; ring
      · have hle_k : j' + 1 ≤ k := by omega
        have hle_k1 : j' + 1 ≤ k + 1 := by omega
        have hle_k2 : j' + 1 ≤ k + 2 := by omega
        simp only [c, hle_k, hle_k1, hle_k2, ↓reduceIte, hsx_eq]
        set m := k - (j' + 1) with hm_def
        have hm1 : k + 1 - (j' + 1) = m + 1 := by omega
        have hm2 : k + 2 - (j' + 1) = m + 2 := by omega
        have hm3 : k + 1 - j' = m + 2 := by omega
        rw [hm1, hm2, hm3]
        -- Apply Pascal's identity + both absorption identities at `y = α + (k + 1)`.
        have hpascal := Ring.choose_succ_succ (α + ((k + 1 : ℕ) : ℝ)) (m + 1)
        have habs_r := ringChoose_absorb_right (α + ((k + 1 : ℕ) : ℝ)) (m + 1)
        have habs_b := ringChoose_absorb_both (α + (k : ℝ)) m
        have hcast1 : α + ((k + 1 : ℕ) : ℝ) + 1 = α + ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        have hcast2 : α + (k : ℝ) + 1 = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast1] at hpascal
        rw [hcast2] at habs_b
        have hjm : ((j' + 1 : ℕ) : ℝ) + (m : ℝ) = (k : ℝ) := by
          have : j' + 1 + m = k := by omega
          exact_mod_cast this
        set P := (-x) ^ (j' + 1) / ((j' + 1).factorial : ℝ)
        set C1 := Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (m + 1)
        set C2 := Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (m + 2)
        set C0 := Ring.choose (α + (k : ℝ)) m
        have hkey :
            ((k + 2 : ℕ) : ℝ) * Ring.choose (α + ((k + 2 : ℕ) : ℝ)) (m + 2) =
              (2 * ((k + 1 : ℕ) : ℝ) + α + 1) * C1 + ((j' + 1 : ℕ) : ℝ) * C2 -
                (((k + 1 : ℕ) : ℝ) + α) * C0 := by
          rw [hpascal]
          have hj'r : ((j' + 1 : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by linarith
          rw [hj'r]
          push_cast at habs_r habs_b ⊢
          linear_combination habs_r - habs_b
        calc
          ((k + 2 : ℕ) : ℝ) * (P * Ring.choose (α + ((k + 2 : ℕ) : ℝ)) (m + 2))
              = P * (((k + 2 : ℕ) : ℝ) * Ring.choose (α + ((k + 2 : ℕ) : ℝ)) (m + 2)) := by ring
          _ = P * ((2 * ((k + 1 : ℕ) : ℝ) + α + 1) * C1 + ((j' + 1 : ℕ) : ℝ) * C2 -
                (((k + 1 : ℕ) : ℝ) + α) * C0) := by rw [hkey]
          _ = (2 * ((k + 1 : ℕ) : ℝ) + α + 1) * (P * C1) + P * (((j' + 1 : ℕ) : ℝ) * C2) -
                (((k + 1 : ℕ) : ℝ) + α) * (P * C0) := by ring

/-! ## Section 4: Homogenized Laguerre Polynomials, Evaluation, and `ℓ¹` Bounds -/

private noncomputable def homLagPoly (d : ℕ) (U V : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.C (d : ℤ) * V - Polynomial.C 2 * U
  | k + 2 =>
      (Polynomial.C ((4 * (k + 1) + d : ℕ) : ℤ) * V - Polynomial.C 2 * U) *
        homLagPoly d U V (k + 1) -
      Polynomial.C ((2 * (k + 1) * (2 * k + d) : ℕ) : ℤ) * (V * V) *
        homLagPoly d U V k

private theorem aeval_homLagPoly (d : ℕ) (U V : Polynomial ℤ) (x : ℝ)
    (hV : Polynomial.aeval x V ≠ 0) :
    ∀ k : ℕ,
      Polynomial.aeval x (homLagPoly d U V k) =
        (Polynomial.aeval x V) ^ k *
          (((2 ^ k * k.factorial : ℕ) : ℝ) *
            laguerrePoly ((d : ℝ) / 2 - 1) k (Polynomial.aeval x U / Polynomial.aeval x V))
  | 0 => by
      simp [homLagPoly, laguerrePoly_zero_idx]
  | 1 => by
      simp only [homLagPoly, map_sub, map_mul, map_natCast, map_ofNat,
        pow_one, Nat.factorial_one, mul_one, laguerrePoly_one_idx]
      field_simp [hV]
      ring
  | k + 2 => by
      have ih1 := aeval_homLagPoly d U V x hV (k + 1)
      have ih0 := aeval_homLagPoly d U V x hV k
      have hrec := laguerrePoly_recurrence ((d : ℝ) / 2 - 1)
        (Polynomial.aeval x U / Polynomial.aeval x V) k
      simp only [homLagPoly, map_sub, map_mul, map_natCast, map_ofNat,
        ih1, ih0]
      set u := Polynomial.aeval x U
      set v := Polynomial.aeval x V
      set L0 := laguerrePoly ((d : ℝ) / 2 - 1) k (u / v)
      set L1 := laguerrePoly ((d : ℝ) / 2 - 1) (k + 1) (u / v)
      set L2 := laguerrePoly ((d : ℝ) / 2 - 1) (k + 2) (u / v)
      have hfac2 : ((2 ^ (k + 2) * (k + 2).factorial : ℕ) : ℝ) =
          2 * ((k + 2 : ℕ) : ℝ) * ((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac1 : ((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) =
          2 * ((k + 1 : ℕ) : ℝ) * ((2 ^ k * k.factorial : ℕ) : ℝ) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hfac2]
      have hL2 : ((k + 2 : ℕ) : ℝ) * L2 =
          (2 * ((k + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1) + 1 - u / v) * L1 -
            (((k + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1)) * L0 := hrec
      have hpow2 : v ^ (k + 2) = v * v ^ (k + 1) := by rw [pow_succ']
      have hpow1 : v ^ (k + 1) = v * v ^ k := by rw [pow_succ']
      calc
        (((4 * (k + 1) + d : ℕ) : ℝ) * v - 2 * u) *
            (v ^ (k + 1) * (((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) * L1)) -
          ((2 * (k + 1) * (2 * k + d) : ℕ) : ℝ) * (v * v) *
            (v ^ k * (((2 ^ k * k.factorial : ℕ) : ℝ) * L0))
            = v ^ (k + 2) * (((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) *
                (2 * ((2 * ((k + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1) + 1 - u / v) * L1 -
                  (((k + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1)) * L0))) := by
              rw [hfac1, hpow2, hpow1]
              push_cast
              field_simp [hV]
              ring
        _ = v ^ (k + 2) * (2 * ((k + 2 : ℕ) : ℝ) * ((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) * L2) := by
              rw [← hL2]; ring

/-- Formal homogenized linear combination in `ℤ[X]`:
`combPoly d alt U V a = ∑_{i=0}^{L-1} (±a_i) * V^{L-1-i} * H_i(U, V)`. -/
private noncomputable def combPolyAux (d : ℕ) (alt : Bool) (U V : Polynomial ℤ)
    (k : ℕ) (acc : Polynomial ℤ) : List Int → Polynomial ℤ
  | [] => acc
  | c :: cs =>
      let ck : ℤ := if alt && k % 2 == 1 then -c else c
      let acc' := V * acc + Polynomial.C ck * homLagPoly d U V k
      combPolyAux d alt U V (k + 1) acc' cs

private noncomputable def combPoly (d : ℕ) (alt : Bool) (U V : Polynomial ℤ) (a : List Int) :
    Polynomial ℤ :=
  combPolyAux d alt U V 0 0 a

private theorem aeval_combPolyAux (d : ℕ) (alt : Bool) (U V : Polynomial ℤ) (x : ℝ)
    (hV : Polynomial.aeval x V ≠ 0) :
    ∀ (k : ℕ) (acc : Polynomial ℤ) (cs : List Int),
      Polynomial.aeval x (combPolyAux d alt U V k acc cs) =
        (Polynomial.aeval x V) ^ cs.length * Polynomial.aeval x acc +
          (Polynomial.aeval x V) ^ (k + cs.length - 1) *
            ∑ i : Fin cs.length,
              (if alt then (-1 : ℝ) ^ (k + i.val) else 1) *
                ((cs[i.val] : ℤ) : ℝ) *
                (((2 ^ (k + i.val) * (k + i.val).factorial : ℕ) : ℝ) *
                  laguerrePoly ((d : ℝ) / 2 - 1) (k + i.val)
                    (Polynomial.aeval x U / Polynomial.aeval x V))
  | _, acc, [] => by simp [combPolyAux]
  | k, acc, c :: cs => by
      simp only [combPolyAux, List.length_cons]
      rw [aeval_combPolyAux d alt U V x hV (k + 1) _ cs]
      have hC_aeval : ∀ z : ℤ, Polynomial.aeval x (Polynomial.C z) = (z : ℝ) := fun z => by simp
      simp only [map_add, map_mul, hC_aeval, aeval_homLagPoly d U V x hV k,
        Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      set v := Polynomial.aeval x V
      have hsign :
          (((if alt && k % 2 == 1 then -c else c : ℤ) : ℝ)) =
            (if alt then (-1 : ℝ) ^ k else 1) * (c : ℝ) := by
        cases alt
        · simp
        · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · simp [pow_mul]
          · have hmod : (2 * m + 1) % 2 = 1 := by omega
            simp [hmod, pow_succ, pow_mul]
      have hpow_c : v ^ cs.length * v ^ k = v ^ (k + (cs.length + 1) - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpow_idx : k + 1 + cs.length - 1 = k + (cs.length + 1) - 1 := by omega
      have hsum :
          ∑ i : Fin cs.length,
            (if alt then (-1 : ℝ) ^ (k + 1 + i.val) else 1) * ((cs[i.val] : ℤ) : ℝ) *
              (((2 ^ (k + 1 + i.val) * (k + 1 + i.val).factorial : ℕ) : ℝ) *
                laguerrePoly ((d : ℝ) / 2 - 1) (k + 1 + i.val) (Polynomial.aeval x U / v)) =
          ∑ i : Fin cs.length,
            (if alt then (-1 : ℝ) ^ (k + (i.val + 1)) else 1) * ((cs[i.val] : ℤ) : ℝ) *
              (((2 ^ (k + (i.val + 1)) * (k + (i.val + 1)).factorial : ℕ) : ℝ) *
                laguerrePoly ((d : ℝ) / 2 - 1) (k + (i.val + 1)) (Polynomial.aeval x U / v)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hk : k + 1 + i.val = k + (i.val + 1) := by omega
        simp only [hk]
      rw [hsign, hpow_idx, hsum]
      calc
        v ^ cs.length *
              (v * Polynomial.aeval x acc +
                (if alt then (-1 : ℝ) ^ k else 1) * (c : ℝ) *
                  (v ^ k * (((2 ^ k * k.factorial : ℕ) : ℝ) *
                    laguerrePoly ((d : ℝ) / 2 - 1) k (Polynomial.aeval x U / v)))) +
            v ^ (k + (cs.length + 1) - 1) *
              ∑ i : Fin cs.length,
                (if alt then (-1 : ℝ) ^ (k + (i.val + 1)) else 1) * ((cs[i.val] : ℤ) : ℝ) *
                  (((2 ^ (k + (i.val + 1)) * (k + (i.val + 1)).factorial : ℕ) : ℝ) *
                    laguerrePoly ((d : ℝ) / 2 - 1) (k + (i.val + 1)) (Polynomial.aeval x U / v))
            = (v ^ cs.length * v) * Polynomial.aeval x acc +
                (v ^ cs.length * v ^ k) *
                  ((if alt then (-1 : ℝ) ^ k else 1) * (c : ℝ) *
                    (((2 ^ k * k.factorial : ℕ) : ℝ) *
                      laguerrePoly ((d : ℝ) / 2 - 1) k (Polynomial.aeval x U / v))) +
                v ^ (k + (cs.length + 1) - 1) *
                  ∑ i : Fin cs.length,
                    (if alt then (-1 : ℝ) ^ (k + (i.val + 1)) else 1) * ((cs[i.val] : ℤ) : ℝ) *
                      (((2 ^ (k + (i.val + 1)) * (k + (i.val + 1)).factorial : ℕ) : ℝ) *
                        laguerrePoly ((d : ℝ) / 2 - 1) (k + (i.val + 1)) (Polynomial.aeval x U / v)) := by
              ring
        _ = v ^ (cs.length + 1) * Polynomial.aeval x acc +
              v ^ (k + (cs.length + 1) - 1) *
                ((if alt then (-1 : ℝ) ^ k else 1) * (c : ℝ) *
                    (((2 ^ k * k.factorial : ℕ) : ℝ) *
                      laguerrePoly ((d : ℝ) / 2 - 1) k (Polynomial.aeval x U / v)) +
                  ∑ i : Fin cs.length,
                    (if alt then (-1 : ℝ) ^ (k + (i.val + 1)) else 1) * ((cs[i.val] : ℤ) : ℝ) *
                      (((2 ^ (k + (i.val + 1)) * (k + (i.val + 1)).factorial : ℕ) : ℝ) *
                        laguerrePoly ((d : ℝ) / 2 - 1) (k + (i.val + 1)) (Polynomial.aeval x U / v))) := by
              rw [hpow_c, pow_succ]; ring

private theorem aeval_combPoly (d : ℕ) (alt : Bool) (U V : Polynomial ℤ) (a : List Int)
    (x : ℝ) (hV : Polynomial.aeval x V ≠ 0) :
    Polynomial.aeval x (combPoly d alt U V a) =
      (Polynomial.aeval x V) ^ (a.length - 1) *
        ∑ i : Fin a.length,
          (if alt then (-1 : ℝ) ^ i.val else 1) *
            (((a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
            laguerrePoly ((d : ℝ) / 2 - 1) i.val (Polynomial.aeval x U / Polynomial.aeval x V) := by
  unfold combPoly
  rw [aeval_combPolyAux d alt U V x hV 0 0 a]
  simp only [map_zero, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Executable pure-`Nat` upper bound on `polyL1 (combPoly d alt U V a)`. -/
def boundCombLoop (u1_2 v1 v1Sq : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → List SInt → Nat
  | _, _, _, _, _, acc, [] => acc
  | d4k, k2, d2k2, bPrev, bCur, acc, c :: cs =>
      let bNext := Nat.add
        (Nat.mul (Nat.add (Nat.mul d4k v1) u1_2) bCur)
        (Nat.mul (Nat.mul (Nat.mul k2 d2k2) v1Sq) bPrev)
      let acc' := Nat.add (Nat.mul v1 acc) (Nat.mul c.abs bNext)
      boundCombLoop u1_2 v1 v1Sq
        (Nat.add d4k 4) (Nat.add k2 2) (Nat.add d2k2 2) bCur bNext acc' cs

def boundComb (d u1 v1 : Nat) : List SInt → Nat
  | [] => 0
  | [c0] => c0.abs
  | c0 :: c1 :: rest =>
      let u1_2 := Nat.mul 2 u1
      let v1Sq := Nat.mul v1 v1
      let b1 := Nat.add (Nat.mul d v1) u1_2
      let acc1 := Nat.add (Nat.mul v1 c0.abs) (Nat.mul c1.abs b1)
      boundCombLoop u1_2 v1 v1Sq (Nat.add d 4) 2 d 1 b1 acc1 rest

private theorem boundCombLoop_ge (d u1 v1 : ℕ) (alt : Bool) (U V : Polynomial ℤ)
    (hU : polyL1 U ≤ u1) (hV : polyL1 V ≤ v1) :
    ∀ (k : ℕ) (bPrev bCur accB : ℕ) (acc : Polynomial ℤ) (cs : List Int),
      polyL1 (homLagPoly d U V k) ≤ bPrev →
      polyL1 (homLagPoly d U V (k + 1)) ≤ bCur →
      polyL1 acc ≤ accB →
      polyL1 (combPolyAux d alt U V (k + 2) acc cs) ≤
        boundCombLoop (Nat.mul 2 u1) v1 (Nat.mul v1 v1)
          (4 * (k + 1) + d) (2 * (k + 1)) (2 * k + d) bPrev bCur accB (toSIntList cs)
  | _, _, _, accB, acc, [], _, _, hacc => by
      simpa [combPolyAux, boundCombLoop, toSIntList] using hacc
  | k, bPrev, bCur, accB, acc, c :: cs, hPrev, hCur, hacc => by
      simp only [combPolyAux, toSIntList, boundCombLoop]
      set lin := Polynomial.C ((4 * (k + 1) + d : ℕ) : ℤ) * V - Polynomial.C 2 * U
      set fac := Polynomial.C ((2 * (k + 1) * (2 * k + d) : ℕ) : ℤ) * (V * V)
      have hlin : polyL1 lin ≤ Nat.add (Nat.mul (4 * (k + 1) + d) v1) (Nat.mul 2 u1) := by
        simp only [Nat.add_eq, Nat.mul_eq]
        calc
          polyL1 lin
              ≤ polyL1 (Polynomial.C ((4 * (k + 1) + d : ℕ) : ℤ) * V) +
                  polyL1 (Polynomial.C 2 * U) := polyL1_sub_le _ _
          _ = (4 * (k + 1) + d) * polyL1 V + 2 * polyL1 U := by
                rw [polyL1_C_mul, polyL1_C_mul, Int.natAbs_natCast]; rfl
          _ ≤ (4 * (k + 1) + d) * v1 + 2 * u1 :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hU)
      have hfac : polyL1 fac ≤ Nat.mul (Nat.mul (2 * (k + 1)) (2 * k + d)) (Nat.mul v1 v1) := by
        simp only [Nat.mul_eq]
        have hvv : polyL1 (V * V) ≤ v1 * v1 :=
          (polyL1_mul_le V V).trans (Nat.mul_le_mul hV hV)
        calc
          polyL1 fac = (2 * (k + 1) * (2 * k + d)) * polyL1 (V * V) := by
            rw [polyL1_C_mul, Int.natAbs_natCast]
          _ ≤ (2 * (k + 1) * (2 * k + d)) * (v1 * v1) := Nat.mul_le_mul_left _ hvv
      set bNext := Nat.add
        (Nat.mul (Nat.add (Nat.mul (4 * (k + 1) + d) v1) (Nat.mul 2 u1)) bCur)
        (Nat.mul (Nat.mul (Nat.mul (2 * (k + 1)) (2 * k + d)) (Nat.mul v1 v1)) bPrev)
      have hbNext : polyL1 (homLagPoly d U V (k + 2)) ≤ bNext := by
        change polyL1 (lin * homLagPoly d U V (k + 1) - fac * homLagPoly d U V k) ≤ _
        calc
          polyL1 (lin * homLagPoly d U V (k + 1) - fac * homLagPoly d U V k)
              ≤ polyL1 (lin * homLagPoly d U V (k + 1)) + polyL1 (fac * homLagPoly d U V k) :=
                polyL1_sub_le _ _
          _ ≤ polyL1 lin * polyL1 (homLagPoly d U V (k + 1)) +
                polyL1 fac * polyL1 (homLagPoly d U V k) :=
                Nat.add_le_add (polyL1_mul_le _ _) (polyL1_mul_le _ _)
          _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul hlin hCur) (Nat.mul_le_mul hfac hPrev)
      have hc_abs : (if alt && (k + 2) % 2 == 1 then -c else c).natAbs = (SInt.ofInt c).abs := by
        rw [SInt.abs_eq_natAbs, SInt.toInt_ofInt]
        split_ifs <;> simp
      set accB' := Nat.add (Nat.mul v1 accB) (Nat.mul (SInt.ofInt c).abs bNext)
      set accP' := V * acc + Polynomial.C (if alt && (k + 2) % 2 == 1 then -c else c) *
        homLagPoly d U V (k + 2)
      have hacc' : polyL1 accP' ≤ accB' := by
        calc
          polyL1 accP'
              ≤ polyL1 (V * acc) +
                  polyL1 (Polynomial.C (if alt && (k + 2) % 2 == 1 then -c else c) *
                    homLagPoly d U V (k + 2)) := polyL1_add_le _ _
          _ ≤ polyL1 V * polyL1 acc +
                (if alt && (k + 2) % 2 == 1 then -c else c).natAbs *
                  polyL1 (homLagPoly d U V (k + 2)) := by
                rw [polyL1_C_mul]; exact Nat.add_le_add_right (polyL1_mul_le V acc) _
          _ ≤ v1 * accB + (SInt.ofInt c).abs * bNext := by
                rw [hc_abs]
                exact Nat.add_le_add (Nat.mul_le_mul hV hacc) (Nat.mul_le_mul_left _ hbNext)
      have hrec := boundCombLoop_ge d u1 v1 alt U V hU hV (k + 1) bCur bNext accB' accP' cs hCur hbNext hacc'
      have h1 : 4 * (k + 1 + 1) + d = Nat.add (4 * (k + 1) + d) 4 := by simp only [Nat.add_eq]; omega
      have h2 : 2 * (k + 1 + 1) = Nat.add (2 * (k + 1)) 2 := by simp only [Nat.add_eq]; omega
      have h3 : 2 * (k + 1) + d = Nat.add (2 * k + d) 2 := by simp only [Nat.add_eq]; omega
      simpa only [h1, h2, h3] using hrec

private theorem boundComb_ge (d u1 v1 : ℕ) (alt : Bool) (U V : Polynomial ℤ)
    (hU : polyL1 U ≤ u1) (hV : polyL1 V ≤ v1) (a : List Int) :
    polyL1 (combPoly d alt U V a) ≤ boundComb d u1 v1 (toSIntList a) := by
  unfold combPoly
  match a with
  | [] => simp [combPolyAux, toSIntList, boundComb, polyL1_zero]
  | [c0] =>
      simp only [combPolyAux, toSIntList, boundComb, homLagPoly, mul_zero, zero_add, mul_one]
      rw [polyL1_C, SInt.abs_eq_natAbs, SInt.toInt_ofInt]
      split_ifs <;> simp
  | c0 :: c1 :: rest =>
      simp only [combPolyAux, toSIntList, boundComb]
      have h0 : polyL1 (homLagPoly d U V 0) ≤ 1 := by
        change polyL1 (Polynomial.C 1) ≤ 1
        rw [polyL1_C]; simp
      have h1 : polyL1 (homLagPoly d U V 1) ≤ Nat.add (Nat.mul d v1) (Nat.mul 2 u1) := by
        change polyL1 (Polynomial.C (d : ℤ) * V - Polynomial.C 2 * U) ≤ _
        simp only [Nat.add_eq, Nat.mul_eq]
        calc
          polyL1 (Polynomial.C (d : ℤ) * V - Polynomial.C 2 * U)
              ≤ polyL1 (Polynomial.C (d : ℤ) * V) + polyL1 (Polynomial.C 2 * U) := polyL1_sub_le _ _
          _ = d * polyL1 V + 2 * polyL1 U := by
                rw [polyL1_C_mul, polyL1_C_mul, Int.natAbs_natCast]; rfl
          _ ≤ d * v1 + 2 * u1 :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hU)
      have hc0 : (if alt && 0 % 2 == 1 then -c0 else c0).natAbs = (SInt.ofInt c0).abs := by
        rw [SInt.abs_eq_natAbs, SInt.toInt_ofInt]; split_ifs <;> simp
      have hc1 : (if alt && 1 % 2 == 1 then -c1 else c1).natAbs = (SInt.ofInt c1).abs := by
        rw [SInt.abs_eq_natAbs, SInt.toInt_ofInt]; split_ifs <;> simp
      have hacc1 :
          polyL1 (V * (V * 0 + Polynomial.C (if alt && 0 % 2 == 1 then -c0 else c0) * homLagPoly d U V 0) +
              Polynomial.C (if alt && 1 % 2 == 1 then -c1 else c1) * homLagPoly d U V 1) ≤
            Nat.add (Nat.mul v1 (SInt.ofInt c0).abs)
              (Nat.mul (SInt.ofInt c1).abs (Nat.add (Nat.mul d v1) (Nat.mul 2 u1))) := by
        simp only [mul_zero, zero_add]
        have hH0 : homLagPoly d U V 0 = 1 := rfl
        rw [hH0, mul_one]
        calc
          polyL1 (V * Polynomial.C (if alt && 0 % 2 == 1 then -c0 else c0) +
              Polynomial.C (if alt && 1 % 2 == 1 then -c1 else c1) * homLagPoly d U V 1)
              ≤ polyL1 (Polynomial.C (if alt && 0 % 2 == 1 then -c0 else c0) * V) +
                  polyL1 (Polynomial.C (if alt && 1 % 2 == 1 then -c1 else c1) * homLagPoly d U V 1) := by
                rw [mul_comm V]; exact polyL1_add_le _ _
          _ = (if alt && 0 % 2 == 1 then -c0 else c0).natAbs * polyL1 V +
                (if alt && 1 % 2 == 1 then -c1 else c1).natAbs * polyL1 (homLagPoly d U V 1) := by
                rw [polyL1_C_mul, polyL1_C_mul]
          _ ≤ v1 * (SInt.ofInt c0).abs +
                (SInt.ofInt c1).abs * Nat.add (Nat.mul d v1) (Nat.mul 2 u1) := by
                rw [hc0, hc1, mul_comm (SInt.ofInt c0).abs (polyL1 V)]
                exact Nat.add_le_add (Nat.mul_le_mul_right _ hV) (Nat.mul_le_mul_left _ h1)
      have hrec := boundCombLoop_ge d u1 v1 alt U V hU hV 0 1
        (Nat.add (Nat.mul d v1) (Nat.mul 2 u1)) _ _ rest h0 h1 hacc1
      have hd4 : 4 * (0 + 1) + d = Nat.add d 4 := by simp only [Nat.add_eq]; omega
      have hk2 : 2 * (0 + 1) = 2 := rfl
      have hd0 : 2 * 0 + d = d := by omega
      simpa only [hd4, hk2, hd0] using hrec

/-- Executable pure-`Nat` evaluation of `combPoly d alt U V a` at a point `B` with `U(B)=u, V(B)=v`. -/
def evalCombLoop (u2 v vSq : Nat) (alt : Bool) :
    Nat → Nat → Nat → Bool → SInt → SInt → SInt → List SInt → SInt
  | _, _, _, _, _, _, acc, [] => acc
  | d4k, k2, d2k2, odd, hPrev, hCur, acc, c :: cs =>
      let dv := Nat.mul d4k v
      let lin := match Nat.ble u2 dv with
        | true => SInt.pos (Nat.sub dv u2)
        | false => SInt.neg (Nat.sub u2 dv)
      let fac := Nat.mul (Nat.mul k2 d2k2) vSq
      let hNext := SInt.sub (SInt.mul lin hCur) (SInt.mulNat fac hPrev)
      let ck := match alt with
        | true => match odd with | true => c.negate | false => c
        | false => c
      let acc' := SInt.add (SInt.mulNat v acc) (SInt.mul ck hNext)
      evalCombLoop u2 v vSq alt
        (Nat.add d4k 4) (Nat.add k2 2) (Nat.add d2k2 2) (!odd) hCur hNext acc' cs

def evalCombAt (d : Nat) (alt : Bool) (u v : Nat) : List SInt → SInt
  | [] => .pos 0
  | [c0] => c0
  | c0 :: c1 :: rest =>
      let u2 := Nat.mul 2 u
      let vSq := Nat.mul v v
      let dv0 := Nat.mul d v
      let h1 := match Nat.ble u2 dv0 with
        | true => SInt.pos (Nat.sub dv0 u2)
        | false => SInt.neg (Nat.sub u2 dv0)
      let c1' := match alt with | true => c1.negate | false => c1
      let acc1 := SInt.add (SInt.mulNat v c0) (SInt.mul c1' h1)
      evalCombLoop u2 v vSq alt (Nat.add d 4) 2 d false (.pos 1) h1 acc1 rest

private theorem evalCombLoop_eq (d u v B : ℕ) (alt : Bool) (U V : Polynomial ℤ)
    (hU : U.eval (B : ℤ) = (u : ℤ)) (hV : V.eval (B : ℤ) = (v : ℤ)) :
    ∀ (k : ℕ) (odd : Bool) (hPrev hCur accS : SInt) (acc : Polynomial ℤ) (cs : List Int),
      odd = ((k + 2) % 2 == 1) →
      hPrev.toInt = (homLagPoly d U V k).eval (B : ℤ) →
      hCur.toInt = (homLagPoly d U V (k + 1)).eval (B : ℤ) →
      accS.toInt = acc.eval (B : ℤ) →
      (evalCombLoop (Nat.mul 2 u) v (Nat.mul v v) alt
          (4 * (k + 1) + d) (2 * (k + 1)) (2 * k + d) odd hPrev hCur accS (toSIntList cs)).toInt =
        (combPolyAux d alt U V (k + 2) acc cs).eval (B : ℤ)
  | _, _, _, _, accS, acc, [], _, _, _, hacc => by
      simpa [evalCombLoop, combPolyAux, toSIntList] using hacc
  | k, odd, hPrev, hCur, accS, acc, c :: cs, hodd, hP, hC, hacc => by
      simp only [evalCombLoop, toSIntList, combPolyAux]
      set linS := match Nat.ble (Nat.mul 2 u) (Nat.mul (4 * (k + 1) + d) v) with
        | true => SInt.pos (Nat.sub (Nat.mul (4 * (k + 1) + d) v) (Nat.mul 2 u))
        | false => SInt.neg (Nat.sub (Nat.mul 2 u) (Nat.mul (4 * (k + 1) + d) v))
      have hlin : linS.toInt = (((4 * (k + 1) + d : ℕ) : ℤ) * (v : ℤ) - 2 * (u : ℤ)) := by
        dsimp only [linS]
        cases h : Nat.ble (Nat.mul 2 u) (Nat.mul (4 * (k + 1) + d) v)
        · have hlt : (4 * (k + 1) + d) * v < 2 * u := by
            simpa [Nat.mul_eq] using nat_ble_false h
          simp only [SInt.toInt, Nat.sub_eq, Nat.mul_eq]; omega
        · have hle : 2 * u ≤ (4 * (k + 1) + d) * v := by
            simpa [Nat.mul_eq] using Nat.ble_eq.mp h
          simp only [SInt.toInt, Nat.sub_eq, Nat.mul_eq]; omega
      set hNextS := SInt.sub (SInt.mul linS hCur)
        (SInt.mulNat (Nat.mul (Nat.mul (2 * (k + 1)) (2 * k + d)) (Nat.mul v v)) hPrev)
      have hNext : hNextS.toInt = (homLagPoly d U V (k + 2)).eval (B : ℤ) := by
        dsimp only [hNextS]
        rw [SInt.toInt_sub, SInt.toInt_mul, SInt.toInt_mulNat, hlin, hC, hP]
        simp only [homLagPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hU, hV,
          Nat.mul_eq]
        push_cast; ring
      set ckS := match alt with
        | true => match odd with | true => (SInt.ofInt c).negate | false => SInt.ofInt c
        | false => SInt.ofInt c
      have hck : ckS.toInt = (if alt && (k + 2) % 2 == 1 then -c else c) := by
        dsimp only [ckS]
        subst hodd
        cases alt <;> cases hmod : ((k + 2) % 2 == 1) <;>
          simp [SInt.toInt_negate, SInt.toInt_ofInt]
      set accS' := SInt.add (SInt.mulNat v accS) (SInt.mul ckS hNextS)
      set accP' := V * acc + Polynomial.C (if alt && (k + 2) % 2 == 1 then -c else c) *
        homLagPoly d U V (k + 2)
      have hacc' : accS'.toInt = accP'.eval (B : ℤ) := by
        dsimp only [accS', accP']
        rw [SInt.toInt_add, SInt.toInt_mulNat, SInt.toInt_mul, hacc, hck, hNext]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hV]
      have hodd' : (!odd) = ((k + 1 + 2) % 2 == 1) := by
        rw [hodd]
        rcases Nat.even_or_odd' (k + 2) with ⟨m, hm | hm⟩
        · have h1 : (k + 2) % 2 = 0 := by omega
          have h2 : (k + 1 + 2) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1 : (k + 2) % 2 = 1 := by omega
          have h2 : (k + 1 + 2) % 2 = 0 := by omega
          simp [h1, h2]
      have hrec := evalCombLoop_eq d u v B alt U V hU hV (k + 1) (!odd) hCur hNextS accS' accP' cs hodd' hC hNext hacc'
      have h1 : 4 * (k + 1 + 1) + d = Nat.add (4 * (k + 1) + d) 4 := by simp only [Nat.add_eq]; omega
      have h2 : 2 * (k + 1 + 1) = Nat.add (2 * (k + 1)) 2 := by simp only [Nat.add_eq]; omega
      have h3 : 2 * (k + 1) + d = Nat.add (2 * k + d) 2 := by simp only [Nat.add_eq]; omega
      simpa only [h1, h2, h3] using hrec

private theorem evalCombAt_eq (d u v B : ℕ) (alt : Bool) (U V : Polynomial ℤ)
    (hU : U.eval (B : ℤ) = (u : ℤ)) (hV : V.eval (B : ℤ) = (v : ℤ)) (a : List Int) :
    (evalCombAt d alt u v (toSIntList a)).toInt = (combPoly d alt U V a).eval (B : ℤ) := by
  unfold combPoly
  match a with
  | [] => simp [evalCombAt, toSIntList, combPolyAux, SInt.toInt]
  | [c0] =>
      have h0 : (0 % 2 == 1) = false := rfl
      simp only [evalCombAt, toSIntList, combPolyAux, homLagPoly, mul_zero, zero_add, mul_one,
        h0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Polynomial.eval_C, SInt.toInt_ofInt]
  | c0 :: c1 :: rest =>
      simp only [evalCombAt, toSIntList, combPolyAux]
      have h0 : (SInt.pos 1).toInt = (homLagPoly d U V 0).eval (B : ℤ) := by
        simp [SInt.toInt, homLagPoly]
      set h1S := match Nat.ble (Nat.mul 2 u) (Nat.mul d v) with
        | true => SInt.pos (Nat.sub (Nat.mul d v) (Nat.mul 2 u))
        | false => SInt.neg (Nat.sub (Nat.mul 2 u) (Nat.mul d v))
      have h1 : h1S.toInt = (homLagPoly d U V 1).eval (B : ℤ) := by
        dsimp only [h1S]
        simp only [homLagPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hU, hV]
        cases h : Nat.ble (Nat.mul 2 u) (Nat.mul d v)
        · have hlt : d * v < 2 * u := by simpa [Nat.mul_eq] using nat_ble_false h
          simp only [SInt.toInt, Nat.sub_eq, Nat.mul_eq]; omega
        · have hle : 2 * u ≤ d * v := by simpa [Nat.mul_eq] using Nat.ble_eq.mp h
          simp only [SInt.toInt, Nat.sub_eq, Nat.mul_eq]; omega
      set c1S := match alt with | true => (SInt.ofInt c1).negate | false => SInt.ofInt c1
      have hc1 : c1S.toInt = (if alt && 1 % 2 == 1 then -c1 else c1) := by
        dsimp only [c1S]
        cases alt <;> simp [SInt.toInt_negate, SInt.toInt_ofInt]
      set acc1S := SInt.add (SInt.mulNat v (SInt.ofInt c0)) (SInt.mul c1S h1S)
      set acc1P := V * (V * 0 + Polynomial.C (if alt && 0 % 2 == 1 then -c0 else c0) * homLagPoly d U V 0) +
        Polynomial.C (if alt && 1 % 2 == 1 then -c1 else c1) * homLagPoly d U V 1
      have hacc1 : acc1S.toInt = acc1P.eval (B : ℤ) := by
        dsimp only [acc1S, acc1P]
        rw [SInt.toInt_add, SInt.toInt_mulNat, SInt.toInt_mul, SInt.toInt_ofInt, hc1, h1]
        have hz : (0 % 2 == 1) = false := rfl
        simp only [homLagPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          mul_zero, zero_add, mul_one,
          hz, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hV]
      have hrec := evalCombLoop_eq d u v B alt U V hU hV 0 false (.pos 1) h1S acc1S acc1P rest rfl h0 h1 hacc1
      have hd4 : 4 * (0 + 1) + d = Nat.add d 4 := by simp only [Nat.add_eq]; omega
      have hk2 : 2 * (0 + 1) = 2 := rfl
      have hd0 : 2 * 0 + d = d := by omega
      simpa only [hd4, hk2, hd0] using hrec

/-! ## Section 5: Evaluation at `u = 0` (`P(0)` and `Q(0)`) -/

def evalP0Q0Loop : Nat → Nat → Bool → SInt → SInt → List SInt → SInt × SInt
  | _, _, _, p0, q0, [] => (p0, q0)
  | d2k, s0, odd, p0, q0, c :: cs =>
      let term := SInt.mulNat s0 c
      let p0' := SInt.add p0 term
      let q0' := match odd with | true => SInt.sub q0 term | false => SInt.add q0 term
      evalP0Q0Loop (Nat.add d2k 2) (Nat.mul d2k s0) (!odd) p0' q0' cs

private def s0Seq (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (d + 2 * k) * s0Seq d k

private theorem s0Seq_eq_real (d : ℕ) :
    ∀ k : ℕ,
      ((s0Seq d k : ℕ) : ℝ) =
        ((2 ^ k * k.factorial : ℕ) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) k 0
  | 0 => by simp [s0Seq, laguerrePoly_zero_arg]
  | k + 1 => by
      have ih := s0Seq_eq_real d k
      rw [laguerrePoly_zero_arg] at ih ⊢
      have habs := ringChoose_absorb_both ((d : ℝ) / 2 - 1 + (k : ℝ)) k
      have hcast : (d : ℝ) / 2 - 1 + (k : ℝ) + 1 = (d : ℝ) / 2 - 1 + ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at habs
      simp only [s0Seq, Nat.cast_mul, ih, pow_succ, Nat.factorial_succ]
      push_cast at habs ⊢
      calc
        ((d : ℝ) + 2 * (k : ℝ)) *
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) k)
            = (2 : ℝ) ^ k * 2 * (k.factorial : ℝ) *
                (((d : ℝ) / 2 - 1 + ((k : ℝ) + 1)) * Ring.choose ((d : ℝ) / 2 - 1 + (k : ℝ)) k) := by
              ring
        _ = (2 : ℝ) ^ k * 2 * (k.factorial : ℝ) *
              (((k : ℝ) + 1) * Ring.choose ((d : ℝ) / 2 - 1 + ((k : ℝ) + 1)) (k + 1)) := by
              rw [← habs]
        _ = (2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k.factorial : ℝ)) *
              Ring.choose ((d : ℝ) / 2 - 1 + ((k : ℝ) + 1)) (k + 1) := by ring

private theorem evalP0Q0Loop_eq (d : ℕ) :
    ∀ (k : ℕ) (odd : Bool) (p0 q0 : SInt) (cs : List Int),
      odd = (k % 2 == 1) →
      let res := evalP0Q0Loop (d + 2 * k) (s0Seq d k) odd p0 q0 (toSIntList cs)
      ((res.1.toInt : ℝ) = (p0.toInt : ℝ) +
          ∑ i : Fin cs.length,
            ((cs[i.val] : ℤ) : ℝ) * ((2 ^ (k + i.val) * (k + i.val).factorial : ℕ) : ℝ) *
              laguerrePoly ((d : ℝ) / 2 - 1) (k + i.val) 0) ∧
      ((res.2.toInt : ℝ) = (q0.toInt : ℝ) +
          ∑ i : Fin cs.length,
            (-1 : ℝ) ^ (k + i.val) *
              (((cs[i.val] : ℤ) : ℝ) * ((2 ^ (k + i.val) * (k + i.val).factorial : ℕ) : ℝ)) *
              laguerrePoly ((d : ℝ) / 2 - 1) (k + i.val) 0)
  | _, _, p0, q0, [], _ => by simp [evalP0Q0Loop, toSIntList]
  | k, odd, p0, q0, c :: cs, hodd => by
      simp only [evalP0Q0Loop, toSIntList]
      have hodd' : (!odd) = ((k + 1) % 2 == 1) := by
        rw [hodd]
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m + 1) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1 : (2 * m + 1) % 2 = 1 := by omega
          have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
          simp [h1, h2]
      have hd2k : Nat.add (d + 2 * k) 2 = d + 2 * (k + 1) := by simp only [Nat.add_eq]; omega
      have hs0' : Nat.mul (d + 2 * k) (s0Seq d k) = s0Seq d (k + 1) := rfl
      rw [hd2k, hs0']
      set p0' := SInt.add p0 (SInt.mulNat (s0Seq d k) (SInt.ofInt c))
      set q0' := match odd with
        | true => SInt.sub q0 (SInt.mulNat (s0Seq d k) (SInt.ofInt c))
        | false => SInt.add q0 (SInt.mulNat (s0Seq d k) (SInt.ofInt c))
      have ih := evalP0Q0Loop_eq d (k + 1) (!odd) p0' q0' cs hodd'
      rcases ih with ⟨ihP, ihQ⟩
      have hterm : ((SInt.mulNat (s0Seq d k) (SInt.ofInt c)).toInt : ℝ) =
          (c : ℝ) * ((2 ^ k * k.factorial : ℕ) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) k 0 := by
        rw [SInt.toInt_mulNat, SInt.toInt_ofInt, Int.cast_mul, Int.cast_natCast, s0Seq_eq_real d k]
        ring
      have hqStep :
          (((match odd with
             | true => SInt.sub q0 (SInt.mulNat (s0Seq d k) (SInt.ofInt c))
             | false => SInt.add q0 (SInt.mulNat (s0Seq d k) (SInt.ofInt c))).toInt : ℤ) : ℝ) =
          (q0.toInt : ℝ) +
            (-1 : ℝ) ^ k * ((c : ℝ) * ((2 ^ k * k.factorial : ℕ) : ℝ)) *
              laguerrePoly ((d : ℝ) / 2 - 1) k 0 := by
        rw [hodd]
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have h1 : ((2 * m) % 2 == 1) = false := by
            have : (2 * m) % 2 = 0 := by omega
            simp [this]
          simp only [h1, SInt.toInt_add, Int.cast_add, hterm, pow_mul]
          norm_num
        · have h1 : ((2 * m + 1) % 2 == 1) = true := by
            have : (2 * m + 1) % 2 = 1 := by omega
            simp [this]
          simp only [h1, SInt.toInt_sub, Int.cast_sub, hterm, pow_succ, pow_mul]
          norm_num; ring
      constructor
      · rw [ihP, SInt.toInt_add, Int.cast_add, hterm]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero,
          List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        rw [add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hk : k + 1 + i.val = k + (i.val + 1) := by omega
        simp only [hk]
      · rw [ihQ, hqStep]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero,
          List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        rw [add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hk : k + 1 + i.val = k + (i.val + 1) := by omega
        simp only [hk]

/-! ## Section 6: Pure-`Nat` SOS Witness Checker & Master Soundness Theorem -/

structure SosWitnessI where
  M : Nat
  A : List Int
  B : List Int
  N : List Nat
  R : List Nat

def intNatAbs : Int → Nat
  | .ofNat n => n
  | .negSucc n => Nat.add n 1

def sumAbsInt : List Int → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => sumAbsInt cs (Nat.add acc (intNatAbs c))

def sumNat : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => sumNat cs (Nat.add acc c)

def boundWitness (w : SosWitnessI) : Nat :=
  let aB := sumAbsInt w.A 0
  let bB := sumAbsInt w.B 0
  let nB := sumNat w.N 0
  let rB := sumNat w.R 0
  Nat.add (Nat.mul (Nat.add (Nat.mul aB aB) (Nat.mul bB bB)) nB) rB

def evalIntPolyAt (B : Nat) : List Int → SInt
  | [] => .pos 0
  | [c] => SInt.ofInt c
  | c :: cs => SInt.add (SInt.ofInt c) (SInt.mulNat B (evalIntPolyAt B cs))

def evalNatPolyAt (B : Nat) : List Nat → Nat
  | [] => 0
  | [c] => c
  | c :: cs => Nat.add c (Nat.mul B (evalNatPolyAt B cs))

def evalWitnessAt (B : Nat) (w : SosWitnessI) : Nat :=
  let aVal := evalIntPolyAt B w.A
  let bVal := evalIntPolyAt B w.B
  let sqSum := Nat.add aVal.sqNat bVal.sqNat
  let nVal := evalNatPolyAt B w.N
  let rVal := evalNatPolyAt B w.R
  Nat.add (Nat.mul sqSum nVal) rVal

private noncomputable def listIntPoly : List Int → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * listIntPoly cs

private noncomputable def listNatPoly : List Nat → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℤ) + Polynomial.X * listNatPoly cs

private noncomputable def witnessPoly (w : SosWitnessI) : Polynomial ℤ :=
  (listIntPoly w.A ^ 2 + listIntPoly w.B ^ 2) * listNatPoly w.N + listNatPoly w.R

private theorem intNatAbs_eq (c : Int) : intNatAbs c = c.natAbs := by
  cases c with
  | ofNat n => rfl
  | negSucc n => rfl

private theorem sumAbsInt_eq (cs : List Int) (acc : ℕ) :
    sumAbsInt cs acc = acc + sumAbsInt cs 0 := by
  induction cs generalizing acc with
  | nil => simp [sumAbsInt]
  | cons c rest ih =>
      simp only [sumAbsInt]
      rw [ih (Nat.add acc (intNatAbs c)), ih (Nat.add 0 (intNatAbs c))]
      simp only [Nat.add_eq]
      omega

private theorem sumNat_eq (cs : List Nat) (acc : ℕ) :
    sumNat cs acc = acc + sumNat cs 0 := by
  induction cs generalizing acc with
  | nil => simp [sumNat]
  | cons c rest ih =>
      simp only [sumNat]
      rw [ih (Nat.add acc c), ih (Nat.add 0 c)]
      simp only [Nat.add_eq]
      omega

private theorem polyL1_listIntPoly_le (cs : List Int) :
    polyL1 (listIntPoly cs) ≤ sumAbsInt cs 0 := by
  induction cs with
  | nil => simp [listIntPoly, sumAbsInt, polyL1_zero]
  | cons c rest ih =>
      simp only [listIntPoly, sumAbsInt, Nat.add_eq, Nat.zero_add]
      rw [sumAbsInt_eq rest (intNatAbs c), intNatAbs_eq]
      calc
        polyL1 (Polynomial.C c + Polynomial.X * listIntPoly rest)
            ≤ polyL1 (Polynomial.C c) + polyL1 (Polynomial.X * listIntPoly rest) :=
              polyL1_add_le _ _
        _ = c.natAbs + polyL1 (listIntPoly rest) := by rw [polyL1_C, polyL1_X_mul]
        _ ≤ c.natAbs + sumAbsInt rest 0 := Nat.add_le_add_left ih _

private theorem polyL1_listNatPoly_le (cs : List Nat) :
    polyL1 (listNatPoly cs) ≤ sumNat cs 0 := by
  induction cs with
  | nil => simp [listNatPoly, sumNat, polyL1_zero]
  | cons c rest ih =>
      simp only [listNatPoly, sumNat, Nat.add_eq, Nat.zero_add]
      rw [sumNat_eq rest c]
      calc
        polyL1 (Polynomial.C (c : ℤ) + Polynomial.X * listNatPoly rest)
            ≤ polyL1 (Polynomial.C (c : ℤ)) + polyL1 (Polynomial.X * listNatPoly rest) :=
              polyL1_add_le _ _
        _ = c + polyL1 (listNatPoly rest) := by rw [polyL1_C, polyL1_X_mul]; simp
        _ ≤ c + sumNat rest 0 := Nat.add_le_add_left ih _

private theorem polyL1_witnessPoly_le (w : SosWitnessI) :
    polyL1 (witnessPoly w) ≤ boundWitness w := by
  unfold witnessPoly boundWitness
  have hA := polyL1_listIntPoly_le w.A
  have hB := polyL1_listIntPoly_le w.B
  have hN := polyL1_listNatPoly_le w.N
  have hR := polyL1_listNatPoly_le w.R
  have hA2 : polyL1 (listIntPoly w.A ^ 2) ≤ sumAbsInt w.A 0 * sumAbsInt w.A 0 := by
    rw [sq]; exact (polyL1_mul_le _ _).trans (Nat.mul_le_mul hA hA)
  have hB2 : polyL1 (listIntPoly w.B ^ 2) ≤ sumAbsInt w.B 0 * sumAbsInt w.B 0 := by
    rw [sq]; exact (polyL1_mul_le _ _).trans (Nat.mul_le_mul hB hB)
  have hAB : polyL1 (listIntPoly w.A ^ 2 + listIntPoly w.B ^ 2) ≤
      sumAbsInt w.A 0 * sumAbsInt w.A 0 + sumAbsInt w.B 0 * sumAbsInt w.B 0 :=
    (polyL1_add_le _ _).trans (Nat.add_le_add hA2 hB2)
  have hABN : polyL1 ((listIntPoly w.A ^ 2 + listIntPoly w.B ^ 2) * listNatPoly w.N) ≤
      (sumAbsInt w.A 0 * sumAbsInt w.A 0 + sumAbsInt w.B 0 * sumAbsInt w.B 0) * sumNat w.N 0 :=
    (polyL1_mul_le _ _).trans (Nat.mul_le_mul hAB hN)
  exact (polyL1_add_le _ _).trans (Nat.add_le_add hABN hR)

private theorem evalIntPolyAt_eq (B : ℕ) (cs : List Int) :
    (evalIntPolyAt B cs).toInt = (listIntPoly cs).eval (B : ℤ) := by
  induction cs with
  | nil => simp [evalIntPolyAt, listIntPoly, SInt.toInt]
  | cons c rest ih =>
      cases rest with
      | nil => simp [evalIntPolyAt, listIntPoly, SInt.toInt_ofInt]
      | cons c2 rest2 =>
          simp only [evalIntPolyAt, listIntPoly, SInt.toInt_add, SInt.toInt_ofInt,
            SInt.toInt_mulNat, ih, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X]

private theorem evalNatPolyAt_eq (B : ℕ) (cs : List Nat) :
    ((evalNatPolyAt B cs : ℕ) : ℤ) = (listNatPoly cs).eval (B : ℤ) := by
  induction cs with
  | nil => simp [evalNatPolyAt, listNatPoly]
  | cons c rest ih =>
      cases rest with
      | nil => simp [evalNatPolyAt, listNatPoly]
      | cons c2 rest2 =>
          simp only [evalNatPolyAt, listNatPoly, Nat.add_eq, Nat.mul_eq, Nat.cast_add,
            Nat.cast_mul, ih, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X]

private theorem evalWitnessAt_eq (B : ℕ) (w : SosWitnessI) :
    ((evalWitnessAt B w : ℕ) : ℤ) = (witnessPoly w).eval (B : ℤ) := by
  unfold evalWitnessAt witnessPoly
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, SInt.sqNat_cast,
    evalIntPolyAt_eq, evalNatPolyAt_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]

private theorem aeval_listNatPoly_nonneg (cs : List Nat) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Polynomial.aeval y (listNatPoly cs) := by
  induction cs with
  | nil => simp [listNatPoly]
  | cons c rest ih =>
      simp only [listNatPoly, map_add, map_mul, Polynomial.aeval_X, map_natCast]
      exact add_nonneg (Nat.cast_nonneg c) (mul_nonneg hy ih)

private theorem aeval_witnessPoly_nonneg (w : SosWitnessI) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Polynomial.aeval y (witnessPoly w) := by
  unfold witnessPoly
  simp only [map_add, map_mul, map_pow]
  exact add_nonneg
    (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (aeval_listNatPoly_nonneg w.N hy))
    (aeval_listNatPoly_nonneg w.R hy)

/-- Single-point base-`B` SOS witness checker for `±combPoly d alt (u0 + u1*X) (v0 + v1*X) a`. -/
def checkSosAt (d : Nat) (alt negF : Bool) (u0 u1 v0 v1 : Nat)
    (aS : List SInt) (w : SosWitnessI) : Bool :=
  match Nat.ble 1 w.M with
  | false => false
  | true =>
      let uL1 := Nat.add u0 u1
      let vL1 := Nat.add v0 v1
      let fBound := boundComb d uL1 vL1 aS
      let wBound := boundWitness w
      let B := Nat.add (Nat.add (Nat.mul w.M fBound) wBound) 1
      let uVal := Nat.add u0 (Nat.mul u1 B)
      let vVal := Nat.add v0 (Nat.mul v1 B)
      let fVal0 := evalCombAt d alt uVal vVal aS
      let fVal := match negF with | true => fVal0.negate | false => fVal0
      let lhs := SInt.mulNat w.M fVal
      let rhs := evalWitnessAt B w
      SInt.eqNat lhs rhs

private theorem checkSosAt_sound (d : ℕ) (alt negF : Bool) (u0 u1 v0 v1 : ℕ)
    (a : List Int) (w : SosWitnessI)
    (hchk : checkSosAt d alt negF u0 u1 v0 v1 (toSIntList a) w = true) :
    ∀ y : ℝ, 0 ≤ y →
      let U : Polynomial ℤ := Polynomial.C (u0 : ℤ) + Polynomial.C (u1 : ℤ) * Polynomial.X
      let V : Polynomial ℤ := Polynomial.C (v0 : ℤ) + Polynomial.C (v1 : ℤ) * Polynomial.X
      let F := combPoly d alt U V a
      0 ≤ if negF then -(Polynomial.aeval y F) else Polynomial.aeval y F := by
  unfold checkSosAt at hchk
  cases hMble : Nat.ble 1 w.M <;> rw [hMble] at hchk
  · simp at hchk
  · have hM : 1 ≤ w.M := by simpa [Nat.ble_eq] using hMble
    dsimp only at hchk
    set U : Polynomial ℤ := Polynomial.C (u0 : ℤ) + Polynomial.C (u1 : ℤ) * Polynomial.X
    set V : Polynomial ℤ := Polynomial.C (v0 : ℤ) + Polynomial.C (v1 : ℤ) * Polynomial.X
    set F := combPoly d alt U V a
    set Fsigned : Polynomial ℤ := if negF then -F else F
    set lhsPoly : Polynomial ℤ := Polynomial.C (w.M : ℤ) * Fsigned
    set rhsPoly : Polynomial ℤ := witnessPoly w
    set B := Nat.add (Nat.add (Nat.mul w.M (boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a)))
      (boundWitness w)) 1
    have hU_L1 : polyL1 U ≤ Nat.add u0 u1 := polyL1_C_add_C_mul_X_le u0 u1
    have hV_L1 : polyL1 V ≤ Nat.add v0 v1 := polyL1_C_add_C_mul_X_le v0 v1
    have hF_L1 : polyL1 F ≤ boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a) :=
      boundComb_ge d (Nat.add u0 u1) (Nat.add v0 v1) alt U V hU_L1 hV_L1 a
    have hFs_L1 : polyL1 Fsigned ≤ boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a) := by
      dsimp only [Fsigned]; split_ifs
      · simpa [polyL1_neg] using hF_L1
      · exact hF_L1
    have hlhs_L1 : polyL1 lhsPoly ≤
        Nat.mul w.M (boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a)) := by
      dsimp only [lhsPoly]
      rw [polyL1_C_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left w.M hFs_L1
    have hrhs_L1 : polyL1 rhsPoly ≤ boundWitness w := polyL1_witnessPoly_le w
    have hB_gt : polyL1 lhsPoly + polyL1 rhsPoly < B := by
      dsimp only [B]
      simp only [Nat.add_eq, Nat.mul_eq] at hlhs_L1 ⊢
      omega
    have hU_eval : U.eval (B : ℤ) = ((Nat.add u0 (Nat.mul u1 B) : ℕ) : ℤ) := by
      simp [U, Nat.add_eq, Nat.mul_eq]
    have hV_eval : V.eval (B : ℤ) = ((Nat.add v0 (Nat.mul v1 B) : ℕ) : ℤ) := by
      simp [V, Nat.add_eq, Nat.mul_eq]
    have heq_int := SInt.toInt_eq_of_eqNat hchk
    have hlhs_eval : lhsPoly.eval (B : ℤ) = rhsPoly.eval (B : ℤ) := by
      have hf := evalCombAt_eq d (Nat.add u0 (Nat.mul u1 B)) (Nat.add v0 (Nat.mul v1 B)) B alt U V
        hU_eval hV_eval a
      have hr := evalWitnessAt_eq B w
      rw [SInt.toInt_mulNat] at heq_int
      have hneg_eval :
          (match negF with
           | true => (evalCombAt d alt (Nat.add u0 (Nat.mul u1 B)) (Nat.add v0 (Nat.mul v1 B))
               (toSIntList a)).negate
           | false => evalCombAt d alt (Nat.add u0 (Nat.mul u1 B)) (Nat.add v0 (Nat.mul v1 B))
               (toSIntList a)).toInt = Fsigned.eval (B : ℤ) := by
        cases negF
        · simp only [Fsigned, Bool.false_eq_true, ↓reduceIte]; exact hf
        · simp only [Fsigned, ↓reduceIte, SInt.toInt_negate, Polynomial.eval_neg]; rw [hf]
      rw [hneg_eval, hr] at heq_int
      simpa [lhsPoly, Polynomial.eval_mul, Polynomial.eval_C] using heq_int
    have hpoly_eq : lhsPoly = rhsPoly := poly_eq_of_eval_eq hB_gt hlhs_eval
    intro y hy
    have haeval_eq := congrArg (Polynomial.aeval y) hpoly_eq
    have hnn : 0 ≤ Polynomial.aeval y rhsPoly := aeval_witnessPoly_nonneg w hy
    rw [← haeval_eq] at hnn
    have hMpos : (0 : ℝ) < (w.M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hprod_nn : 0 ≤ (w.M : ℝ) * Polynomial.aeval y Fsigned := by
      simpa [lhsPoly, map_mul, Polynomial.aeval_C] using hnn
    have hFs_nn : 0 ≤ Polynomial.aeval y Fsigned := nonneg_of_mul_nonneg_right hprod_nn hMpos
    cases negF <;> simpa [Fsigned] using hFs_nn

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
  match Nat.ble 1 c.d with
  | false => false
  | true =>
  match Nat.ble 1 c.u0Num with
  | false => false
  | true =>
  match Nat.ble 1 c.u0Den with
  | false => false
  | true =>
  match Nat.ble 1 c.scP with
  | false => false
  | true =>
  match Nat.ble 1 c.scQ with
  | false => false
  | true =>
  match Nat.ble 1 gDen with
  | false => false
  | true =>
      let aS := toSIntList c.a
      let pq := evalP0Q0Loop c.d 1 false (.pos 0) (.pos 0) aS
      match pq.1 with
      | .neg _ => false
      | .pos p0n =>
      match pq.2 with
      | .neg _ => false
      | .pos q0n =>
      match Nat.ble 1 p0n with
      | false => false
      | true =>
      match Nat.ble 1 q0n with
      | false => false
      | true =>
          let lhsB := Nat.mul
            (Nat.pow (Nat.mul 5000000 (Nat.mul c.u0Num gDen)) c.d)
            (Nat.mul p0n p0n)
          let rhsB := Nat.mul
            (Nat.pow (Nat.mul 31415926 (Nat.mul c.u0Den gNum)) c.d)
            (Nat.mul q0n q0n)
          match Nat.ble lhsB rhsB with
          | false => false
          | true =>
          match checkSosAt c.d false true c.u0Num (Nat.mul c.u0Den c.scP) c.u0Den 0 aS c.wP with
          | false => false
          | true =>
          match checkSosAt c.d true false c.u0Num (Nat.mul c.u0Den c.scQ) c.u0Den 0 aS c.wQR with
          | false => false
          | true =>
              checkSosAt c.d true false 0 c.u0Num c.u0Den c.u0Den aS c.wQL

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
  cases hdB : Nat.ble 1 c.d <;> rw [hdB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hu0NB : Nat.ble 1 c.u0Num <;> rw [hu0NB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hu0DB : Nat.ble 1 c.u0Den <;> rw [hu0DB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hscPB : Nat.ble 1 c.scP <;> rw [hscPB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hscQB : Nat.ble 1 c.scQ <;> rw [hscQB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hgDB : Nat.ble 1 gDen <;> rw [hgDB] at hchk
  · simp at hchk
  dsimp only at hchk
  have hd : 1 ≤ c.d := Nat.ble_eq.mp hdB
  have hu0N : 1 ≤ c.u0Num := Nat.ble_eq.mp hu0NB
  have hu0D : 1 ≤ c.u0Den := Nat.ble_eq.mp hu0DB
  have hscP : 1 ≤ c.scP := Nat.ble_eq.mp hscPB
  have hscQ : 1 ≤ c.scQ := Nat.ble_eq.mp hscQB
  have hgD : 1 ≤ gDen := Nat.ble_eq.mp hgDB
  set aS := toSIntList c.a
  set pq := evalP0Q0Loop c.d 1 false (.pos 0) (.pos 0) aS
  cases hp0 : pq.1 with
  | neg _ => rw [hp0] at hchk; simp at hchk
  | pos p0n =>
      rw [hp0] at hchk
      dsimp only at hchk
      cases hq0 : pq.2 with
      | neg _ => rw [hq0] at hchk; simp at hchk
      | pos q0n =>
          rw [hq0] at hchk
          dsimp only at hchk
          cases hp0B : Nat.ble 1 p0n <;> rw [hp0B] at hchk
          · simp at hchk
          dsimp only at hchk
          cases hq0B : Nat.ble 1 q0n <;> rw [hq0B] at hchk
          · simp at hchk
          dsimp only at hchk
          have hp0_pos : 1 ≤ p0n := Nat.ble_eq.mp hp0B
          have hq0_pos : 1 ≤ q0n := Nat.ble_eq.mp hq0B
          cases hBnd : Nat.ble
              (Nat.mul (Nat.pow (Nat.mul 5000000 (Nat.mul c.u0Num gDen)) c.d) (Nat.mul p0n p0n))
              (Nat.mul (Nat.pow (Nat.mul 31415926 (Nat.mul c.u0Den gNum)) c.d) (Nat.mul q0n q0n))
          · rw [hBnd] at hchk; simp at hchk
          rw [hBnd] at hchk
          dsimp only at hchk
          have hboundNat :
              (5000000 * (c.u0Num * gDen)) ^ c.d * (p0n * p0n) ≤
              (31415926 * (c.u0Den * gNum)) ^ c.d * (q0n * q0n) := by
            simpa [Nat.ble_eq, Nat.mul_eq, Nat.pow_eq] using hBnd
          cases hchkP : checkSosAt c.d false true c.u0Num (Nat.mul c.u0Den c.scP) c.u0Den 0 aS c.wP
          · rw [hchkP] at hchk; simp at hchk
          rw [hchkP] at hchk
          dsimp only at hchk
          cases hchkQR : checkSosAt c.d true false c.u0Num (Nat.mul c.u0Den c.scQ) c.u0Den 0 aS c.wQR
          · rw [hchkQR] at hchk; simp at hchk
          rw [hchkQR] at hchk
          dsimp only at hchk
          have hchkQL : checkSosAt c.d true false 0 c.u0Num c.u0Den c.u0Den aS c.wQL = true := hchk
          -- Evaluate `P(0)` and `Q(0)` from `evalP0Q0Loop_eq`.
          have hPQ0 := evalP0Q0Loop_eq c.d 0 false (.pos 0) (.pos 0) c.a rfl
          simp only [Nat.mul_zero, Nat.add_zero, s0Seq, SInt.toInt, Int.ofNat_zero,
            Int.cast_zero, zero_add] at hPQ0
          rcases hPQ0 with ⟨hP0_eq, hQ0_eq⟩
          change ((pq.1.toInt : ℤ) : ℝ) = _ at hP0_eq
          change ((pq.2.toInt : ℤ) : ℝ) = _ at hQ0_eq
          rw [hp0] at hP0_eq
          rw [hq0] at hQ0_eq
          simp only [SInt.toInt, Int.cast_natCast] at hP0_eq hQ0_eq
          let coeffs : Fin c.a.length → ℝ := fun i =>
            ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
          let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
          have hu0_pos : 0 < u0 :=
            div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
          have hP0_val :
              ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val 0 = (p0n : ℝ) := by
            rw [hP0_eq]
          have hQ0_val :
              ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                laguerrePoly ((c.d : ℝ) / 2 - 1) k.val 0 = (q0n : ℝ) := by
            rw [hQ0_eq]
          have hP0R : (0 : ℝ) < (p0n : ℝ) := by exact_mod_cast hp0_pos
          have hQ0R : (0 : ℝ) < (q0n : ℝ) := by exact_mod_cast hq0_pos
          have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
          -- Certify `P(u) ≤ 0` for `u ≥ u0`.
          have hP_le : ∀ u : ℝ, u0 ≤ u →
              ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
            intro u hu
            let y : ℝ := (u - u0) / (c.scP : ℝ)
            have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
            have hsos := checkSosAt_sound c.d false true c.u0Num (Nat.mul c.u0Den c.scP)
              c.u0Den 0 c.a c.wP hchkP y hy_nn
            dsimp only at hsos
            simp only [↓reduceIte] at hsos
            set UP : Polynomial ℤ :=
              Polynomial.C (c.u0Num : ℤ) + Polynomial.C ((Nat.mul c.u0Den c.scP : ℕ) : ℤ) * Polynomial.X
            set VP : Polynomial ℤ :=
              Polynomial.C (c.u0Den : ℤ) + Polynomial.C ((0 : ℕ) : ℤ) * Polynomial.X
            have hVP : Polynomial.aeval y VP = (c.u0Den : ℝ) := by simp [VP]
            have hVP_ne : Polynomial.aeval y VP ≠ 0 := by rw [hVP]; exact hdenR
            have hUP : Polynomial.aeval y UP = (c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y := by
              simp [UP, Nat.mul_eq]
            have hu_eq : Polynomial.aeval y UP / Polynomial.aeval y VP = u := by
              rw [hUP, hVP]
              dsimp only [y, u0]
              field_simp [hdenR, hscPR.ne']
              ring
            rw [aeval_combPoly c.d false UP VP c.a y hVP_ne, hu_eq, hVP] at hsos
            have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (c.a.length - 1) :=
              pow_pos (by exact_mod_cast hu0D) _
            have hsum_eq :
                ∑ i : Fin c.a.length,
                  (if false = true then (-1 : ℝ) ^ i.val else 1) *
                    (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
              refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
            rw [hsum_eq] at hsos
            have hneg : 0 ≤ (c.u0Den : ℝ) ^ (c.a.length - 1) *
                (-(∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u)) := by
              linarith
            have hneg' := nonneg_of_mul_nonneg_right hneg hdenPow
            linarith
          -- Certify `Q(u) ≥ 0` for `u ≥ 0`.
          have hQ_ge : ∀ u : ℝ, 0 ≤ u →
              0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
            intro u hu
            by_cases hu_ge : u0 ≤ u
            · let y : ℝ := (u - u0) / (c.scQ : ℝ)
              have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
              have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
              have hsos := checkSosAt_sound c.d true false c.u0Num (Nat.mul c.u0Den c.scQ)
                c.u0Den 0 c.a c.wQR hchkQR y hy_nn
              dsimp only at hsos
              simp only [Bool.false_eq_true, ↓reduceIte] at hsos
              set UQ : Polynomial ℤ :=
                Polynomial.C (c.u0Num : ℤ) + Polynomial.C ((Nat.mul c.u0Den c.scQ : ℕ) : ℤ) * Polynomial.X
              set VQ : Polynomial ℤ :=
                Polynomial.C (c.u0Den : ℤ) + Polynomial.C ((0 : ℕ) : ℤ) * Polynomial.X
              have hVQ : Polynomial.aeval y VQ = (c.u0Den : ℝ) := by simp [VQ]
              have hVQ_ne : Polynomial.aeval y VQ ≠ 0 := by rw [hVQ]; exact hdenR
              have hUQ : Polynomial.aeval y UQ = (c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scQ : ℝ) * y := by
                simp [UQ, Nat.mul_eq]
              have hu_eq : Polynomial.aeval y UQ / Polynomial.aeval y VQ = u := by
                rw [hUQ, hVQ]
                dsimp only [y, u0]
                field_simp [hdenR, hscQR.ne']
                ring
              rw [aeval_combPoly c.d true UQ VQ c.a y hVQ_ne, hu_eq, hVQ] at hsos
              have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (c.a.length - 1) :=
                pow_pos (by exact_mod_cast hu0D) _
              have hsum_eq :
                  ∑ i : Fin c.a.length,
                    (if true = true then (-1 : ℝ) ^ i.val else 1) *
                      (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                      laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                  ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
                refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
              rw [hsum_eq] at hsos
              exact nonneg_of_mul_nonneg_right hsos hdenPow
            · have hu_lt : u < u0 := not_le.mp hu_ge
              let t : ℝ := u / (u0 - u)
              have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
              have hsos := checkSosAt_sound c.d true false 0 c.u0Num c.u0Den c.u0Den
                c.a c.wQL hchkQL t ht_nn
              dsimp only at hsos
              simp only [Bool.false_eq_true, ↓reduceIte] at hsos
              set UL : Polynomial ℤ :=
                Polynomial.C ((0 : ℕ) : ℤ) + Polynomial.C (c.u0Num : ℤ) * Polynomial.X
              set VL : Polynomial ℤ :=
                Polynomial.C (c.u0Den : ℤ) + Polynomial.C (c.u0Den : ℤ) * Polynomial.X
              have hVL : Polynomial.aeval t VL = (c.u0Den : ℝ) * (1 + t) := by
                simp [VL]; ring
              have hVL_pos : (0 : ℝ) < Polynomial.aeval t VL := by
                rw [hVL]; exact mul_pos (by exact_mod_cast hu0D) (by linarith)
              have hUL : Polynomial.aeval t UL = (c.u0Num : ℝ) * t := by simp [UL]
              have hu_eq : Polynomial.aeval t UL / Polynomial.aeval t VL = u := by
                rw [hUL, hVL]
                have h1t : 1 + t ≠ 0 := by linarith
                have h1 : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u0 * t / (1 + t) := by
                  dsimp only [u0]; field_simp [hdenR, h1t]
                rw [h1]
                have hsub : u0 - u ≠ 0 := by linarith
                rw [div_eq_iff h1t]
                dsimp only [t]
                field_simp [hsub]
                ring
              rw [aeval_combPoly c.d true UL VL c.a t hVL_pos.ne', hu_eq] at hsos
              have hfac_pos : (0 : ℝ) < (Polynomial.aeval t VL) ^ (c.a.length - 1) :=
                pow_pos hVL_pos _
              have hsum_eq :
                  ∑ i : Fin c.a.length,
                    (if true = true then (-1 : ℝ) ^ i.val else 1) *
                      (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                      laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                  ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
                refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
              rw [hsum_eq] at hsos
              exact nonneg_of_mul_nonneg_right hsos hfac_pos
          have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
          obtain ⟨v, hv_ne, hv_le⟩ := cohn_elkies_upperTriangular hd R hR_upper' hdiag coeffs hu0_pos
            (by rw [hP0_val]; exact hP0R)
            (by rw [hQ0_val]; exact hQ0R)
            hP_le hQ_ge
          rw [hP0_val, hQ0_val] at hv_le
          have hprimal_eq : primalSq R v 0 =
              ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
            unfold primalSq
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            simp only [Pi.zero_apply, add_zero]
            exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
              have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
              rw [hR_upper' i j hij, zero_mul]).symm
          have hconst_le : (u0 / (2 * Real.pi)) * ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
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
              field_simp [hdenR]
            have hnatR :
                ((5000000 : ℝ) * ((c.u0Num : ℝ) * (gDen : ℝ))) ^ c.d * ((p0n : ℝ) * (p0n : ℝ)) ≤
                ((31415926 : ℝ) * ((c.u0Den : ℝ) * (gNum : ℝ))) ^ c.d * ((q0n : ℝ) * (q0n : ℝ)) := by
              have hcast :
                  (((5000000 * (c.u0Num * gDen)) ^ c.d * (p0n * p0n) : ℕ) : ℝ) ≤
                  (((31415926 * (c.u0Den * gNum)) ^ c.d * (q0n * q0n) : ℕ) : ℝ) := by
                exact_mod_cast hboundNat
              push_cast at hcast
              exact hcast
            have hpow_le :
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
                ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
              have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
              have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
              rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
              have hden1 : (0 : ℝ) < (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
              have hden2 : (0 : ℝ) < (q0n : ℝ) ^ 2 := by positivity
              have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
              rw [mul_pow, mul_pow, mul_pow, mul_pow] at hnatR
              have hl : (c.u0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (p0n : ℝ) ^ 2 * (gDen : ℝ) ^ c.d =
                  (5000000 : ℝ) ^ c.d * ((c.u0Num : ℝ) ^ c.d * (gDen : ℝ) ^ c.d) * ((p0n : ℝ) * (p0n : ℝ)) := by ring
              have hr : (gNum : ℝ) ^ c.d * ((c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (q0n : ℝ) ^ 2) =
                  (31415926 : ℝ) ^ c.d * ((c.u0Den : ℝ) ^ c.d * (gNum : ℝ) ^ c.d) * ((q0n : ℝ) * (q0n : ℝ)) := by ring
              linarith
            have hstep1 :
                (u0 / (2 * Real.pi)) * ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
              mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
            have hstep2 :
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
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

#print axioms checkCeCertI_sound


/-! ## Zero-Remainder Compact SOS Witness (`SosWitnessINoR` / `CeCertINoR`)

Omits the nonnegative remainder polynomial `R` from the source file and reconstructs
its base-`B` digits on the fly inside Kronecker evaluation (`B = 2 * L + 1`). -/

structure SosWitnessINoR where
  M : Nat
  A : List Int
  B : List Int
  N : List Nat

def boundCoreNoR (w : SosWitnessINoR) : Nat :=
  let aB := sumAbsInt w.A 0
  let bB := sumAbsInt w.B 0
  let nB := sumNat w.N 0
  Nat.mul (Nat.add (Nat.mul aB aB) (Nat.mul bB bB)) nB

def evalCoreNoR (B : Nat) (w : SosWitnessINoR) : Nat :=
  let aVal := evalIntPolyAt B w.A
  let bVal := evalIntPolyAt B w.B
  let sqSum := Nat.add aVal.sqNat bVal.sqNat
  let nVal := evalNatPolyAt B w.N
  Nat.mul sqSum nVal

def toBaseBFuel (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, x =>
      match Nat.beq x 0 with
      | true => []
      | false => Nat.mod x B :: toBaseBFuel B fuel (Nat.div x B)

def checkDigitsBaseFuel (B : Nat) : Nat → Nat → Nat → Option Nat
  | 0, x, acc =>
      match Nat.beq x 0 with
      | true => some acc
      | false => none
  | fuel + 1, x, acc =>
      match Nat.beq x 0 with
      | true => some acc
      | false => checkDigitsBaseFuel B fuel (Nat.div x B) (Nat.add acc (Nat.mod x B))

private theorem checkDigitsBaseFuel_spec (B fuel : ℕ) :
    ∀ x acc tot : ℕ, checkDigitsBaseFuel B fuel x acc = some tot →
      (listNatPoly (toBaseBFuel B fuel x)).eval (B : ℤ) = (x : ℤ) ∧
      sumNat (toBaseBFuel B fuel x) acc = tot := by
  induction fuel with
  | zero =>
      intro x acc tot h
      unfold checkDigitsBaseFuel at h
      cases hx : Nat.beq x 0 <;> rw [hx] at h
      · simp at h
      · have hx0 : x = 0 := Nat.eq_of_beq_eq_true hx
        subst hx0
        simp only [Option.some.injEq] at h
        subst h
        simp [toBaseBFuel, listNatPoly, sumNat]
  | succ fuel ih =>
      intro x acc tot h
      unfold checkDigitsBaseFuel at h
      cases hx : Nat.beq x 0 <;> rw [hx] at h
      · obtain ⟨heval, hsum⟩ := ih (Nat.div x B) (Nat.add acc (Nat.mod x B)) tot h
        have htb : toBaseBFuel B (fuel + 1) x = Nat.mod x B :: toBaseBFuel B fuel (Nat.div x B) := by
          simp [toBaseBFuel, hx]
        rw [htb]
        constructor
        · simp only [listNatPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, heval]
          have hmd : Nat.mod x B + B * Nat.div x B = x := Nat.mod_add_div x B
          exact_mod_cast hmd
        · simpa [sumNat] using hsum
      · have hx0 : x = 0 := Nat.eq_of_beq_eq_true hx
        subst hx0
        simp only [Option.some.injEq] at h
        subst h
        simp [toBaseBFuel, listNatPoly, sumNat]

def checkSosAtNoR (d : Nat) (alt negF : Bool) (u0 u1 v0 v1 : Nat)
    (aS : List SInt) (w : SosWitnessINoR) : Bool :=
  match Nat.ble 1 w.M with
  | false => false
  | true =>
      let uL1 := Nat.add u0 u1
      let vL1 := Nat.add v0 v1
      let fBound := boundComb d uL1 vL1 aS
      let cBound := boundCoreNoR w
      let L := Nat.add (Nat.mul w.M fBound) cBound
      let B := Nat.add (Nat.mul 2 L) 1
      let uVal := Nat.add u0 (Nat.mul u1 B)
      let vVal := Nat.add v0 (Nat.mul v1 B)
      let fVal0 := evalCombAt d alt uVal vVal aS
      let fVal := match negF with | true => fVal0.negate | false => fVal0
      let lhs := SInt.mulNat w.M fVal
      let core := evalCoreNoR B w
      match SInt.sub lhs (.pos core) with
      | .neg _ => false
      | .pos diffNat =>
          match checkDigitsBaseFuel B 512 diffNat 0 with
          | none => false
          | some rSum => Nat.ble (Nat.add L rSum) (Nat.mul 2 L)

private theorem checkSosAtNoR_sound (d : ℕ) (alt negF : Bool) (u0 u1 v0 v1 : ℕ)
    (a : List Int) (w : SosWitnessINoR)
    (hchk : checkSosAtNoR d alt negF u0 u1 v0 v1 (toSIntList a) w = true) :
    ∀ y : ℝ, 0 ≤ y →
      let U : Polynomial ℤ := Polynomial.C (u0 : ℤ) + Polynomial.C (u1 : ℤ) * Polynomial.X
      let V : Polynomial ℤ := Polynomial.C (v0 : ℤ) + Polynomial.C (v1 : ℤ) * Polynomial.X
      let F := combPoly d alt U V a
      0 ≤ if negF then -(Polynomial.aeval y F) else Polynomial.aeval y F := by
  unfold checkSosAtNoR at hchk
  cases hMble : Nat.ble 1 w.M <;> rw [hMble] at hchk
  · simp at hchk
  have hM : 1 ≤ w.M := by simpa [Nat.ble_eq] using hMble
  dsimp only at hchk
  set U : Polynomial ℤ := Polynomial.C (u0 : ℤ) + Polynomial.C (u1 : ℤ) * Polynomial.X
  set V : Polynomial ℤ := Polynomial.C (v0 : ℤ) + Polynomial.C (v1 : ℤ) * Polynomial.X
  set F := combPoly d alt U V a
  set Fsigned : Polynomial ℤ := if negF then -F else F
  set lhsPoly : Polynomial ℤ := Polynomial.C (w.M : ℤ) * Fsigned
  set L := Nat.add (Nat.mul w.M (boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a)))
    (boundCoreNoR w)
  set B := Nat.add (Nat.mul 2 L) 1
  set fVal0 := evalCombAt d alt (Nat.add u0 (Nat.mul u1 B)) (Nat.add v0 (Nat.mul v1 B)) (toSIntList a)
  set fVal := match negF with | true => fVal0.negate | false => fVal0
  set lhs := SInt.mulNat w.M fVal
  set core := evalCoreNoR B w
  cases hsub : SInt.sub lhs (.pos core) with
  | neg _ => rw [hsub] at hchk; simp at hchk
  | pos diffNat =>
      rw [hsub] at hchk
      dsimp only at hchk
      cases hdig : checkDigitsBaseFuel B 512 diffNat 0 with
      | none => rw [hdig] at hchk; simp at hchk
      | some rSum =>
          rw [hdig] at hchk
          have hrSum_le : L + rSum ≤ 2 * L := by
            simpa [Nat.ble_eq, Nat.add_eq, Nat.mul_eq] using hchk
          obtain ⟨hR_eval, hR_sum⟩ := checkDigitsBaseFuel_spec B 512 diffNat 0 rSum hdig
          let wFull : SosWitnessI := ⟨w.M, w.A, w.B, w.N, toBaseBFuel B 512 diffNat⟩
          set rhsPoly : Polynomial ℤ := witnessPoly wFull
          have hU_L1 : polyL1 U ≤ Nat.add u0 u1 := polyL1_C_add_C_mul_X_le u0 u1
          have hV_L1 : polyL1 V ≤ Nat.add v0 v1 := polyL1_C_add_C_mul_X_le v0 v1
          have hF_L1 : polyL1 F ≤ boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a) :=
            boundComb_ge d (Nat.add u0 u1) (Nat.add v0 v1) alt U V hU_L1 hV_L1 a
          have hFs_L1 : polyL1 Fsigned ≤ boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a) := by
            dsimp only [Fsigned]; split_ifs
            · simpa [polyL1_neg] using hF_L1
            · exact hF_L1
          have hlhs_L1 : polyL1 lhsPoly ≤
              Nat.mul w.M (boundComb d (Nat.add u0 u1) (Nat.add v0 v1) (toSIntList a)) := by
            dsimp only [lhsPoly]
            rw [polyL1_C_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left w.M hFs_L1
          have hrhs_L1 : polyL1 rhsPoly ≤ boundWitness wFull := polyL1_witnessPoly_le wFull
          have hbw_eq : boundWitness wFull = Nat.add (boundCoreNoR w) rSum := by
            unfold boundWitness boundCoreNoR
            dsimp only [wFull]
            rw [hR_sum]
          have hB_gt : polyL1 lhsPoly + polyL1 rhsPoly < B := by
            rw [hbw_eq] at hrhs_L1
            dsimp only [B, L] at hrSum_le ⊢
            simp only [Nat.add_eq, Nat.mul_eq] at hlhs_L1 hrhs_L1 hrSum_le ⊢
            omega
          have hU_eval : U.eval (B : ℤ) = ((Nat.add u0 (Nat.mul u1 B) : ℕ) : ℤ) := by
            simp [U, Nat.add_eq, Nat.mul_eq]
          have hV_eval : V.eval (B : ℤ) = ((Nat.add v0 (Nat.mul v1 B) : ℕ) : ℤ) := by
            simp [V, Nat.add_eq, Nat.mul_eq]
          have hsub_int : lhs.toInt - (core : ℤ) = (diffNat : ℤ) := by
            have h1 := SInt.toInt_sub lhs (.pos core)
            rw [hsub] at h1
            simpa [SInt.toInt] using h1.symm
          have hlhs_toInt : lhs.toInt = lhsPoly.eval (B : ℤ) := by
            have hf := evalCombAt_eq d (Nat.add u0 (Nat.mul u1 B)) (Nat.add v0 (Nat.mul v1 B)) B alt U V
              hU_eval hV_eval a
            dsimp only [lhs]
            rw [SInt.toInt_mulNat]
            have hneg_eval : fVal.toInt = Fsigned.eval (B : ℤ) := by
              dsimp only [fVal, fVal0]
              cases negF
              · simp only [Fsigned, Bool.false_eq_true, ↓reduceIte]; exact hf
              · simp only [Fsigned, ↓reduceIte, SInt.toInt_negate, Polynomial.eval_neg]; rw [hf]
            rw [hneg_eval]
            simp [lhsPoly, Polynomial.eval_mul]
          have hcore_eval : (core : ℤ) =
              ((listIntPoly w.A ^ 2 + listIntPoly w.B ^ 2) * listNatPoly w.N).eval (B : ℤ) := by
            dsimp only [core]
            unfold evalCoreNoR
            simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, SInt.sqNat_cast,
              evalIntPolyAt_eq, evalNatPolyAt_eq, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow]
          have hlhs_eval : lhsPoly.eval (B : ℤ) = rhsPoly.eval (B : ℤ) := by
            dsimp only [rhsPoly, witnessPoly, wFull]
            rw [Polynomial.eval_add, ← hcore_eval, hR_eval, ← hsub_int, hlhs_toInt]
            ring
          have hpoly_eq : lhsPoly = rhsPoly := poly_eq_of_eval_eq hB_gt hlhs_eval
          intro y hy
          have haeval_eq := congrArg (Polynomial.aeval y) hpoly_eq
          have hnn : 0 ≤ Polynomial.aeval y rhsPoly := aeval_witnessPoly_nonneg wFull hy
          rw [← haeval_eq] at hnn
          have hMpos : (0 : ℝ) < (w.M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
          have hprod_nn : 0 ≤ (w.M : ℝ) * Polynomial.aeval y Fsigned := by
            simpa [lhsPoly, map_mul, Polynomial.aeval_C] using hnn
          have hFs_nn : 0 ≤ Polynomial.aeval y Fsigned := nonneg_of_mul_nonneg_right hprod_nn hMpos
          cases negF <;> simpa [Fsigned] using hFs_nn

structure CeCertINoR where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int
  wP : SosWitnessINoR
  wQR : SosWitnessINoR
  wQL : SosWitnessINoR

def checkCeCertINoR (c : CeCertINoR) (gNum gDen : Nat) : Bool :=
  match Nat.ble 1 c.d with
  | false => false
  | true =>
  match Nat.ble 1 c.u0Num with
  | false => false
  | true =>
  match Nat.ble 1 c.u0Den with
  | false => false
  | true =>
  match Nat.ble 1 c.scP with
  | false => false
  | true =>
  match Nat.ble 1 c.scQ with
  | false => false
  | true =>
  match Nat.ble 1 gDen with
  | false => false
  | true =>
      let aS := toSIntList c.a
      let pq := evalP0Q0Loop c.d 1 false (.pos 0) (.pos 0) aS
      match pq.1 with
      | .neg _ => false
      | .pos p0n =>
      match pq.2 with
      | .neg _ => false
      | .pos q0n =>
      match Nat.ble 1 p0n with
      | false => false
      | true =>
      match Nat.ble 1 q0n with
      | false => false
      | true =>
          let lhsB := Nat.mul
            (Nat.pow (Nat.mul 5000000 (Nat.mul c.u0Num gDen)) c.d)
            (Nat.mul p0n p0n)
          let rhsB := Nat.mul
            (Nat.pow (Nat.mul 31415926 (Nat.mul c.u0Den gNum)) c.d)
            (Nat.mul q0n q0n)
          match Nat.ble lhsB rhsB with
          | false => false
          | true =>
          match checkSosAtNoR c.d false true c.u0Num (Nat.mul c.u0Den c.scP) c.u0Den 0 aS c.wP with
          | false => false
          | true =>
          match checkSosAtNoR c.d true false c.u0Num (Nat.mul c.u0Den c.scQ) c.u0Den 0 aS c.wQR with
          | false => false
          | true =>
              checkSosAtNoR c.d true false 0 c.u0Num c.u0Den c.u0Den aS c.wQL

theorem checkCeCertINoR_sound (c : CeCertINoR) (gNum gDen : Nat)
    (hchk : checkCeCertINoR c gNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkCeCertINoR at hchk
  cases hdB : Nat.ble 1 c.d <;> rw [hdB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hu0NB : Nat.ble 1 c.u0Num <;> rw [hu0NB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hu0DB : Nat.ble 1 c.u0Den <;> rw [hu0DB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hscPB : Nat.ble 1 c.scP <;> rw [hscPB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hscQB : Nat.ble 1 c.scQ <;> rw [hscQB] at hchk
  · simp at hchk
  dsimp only at hchk
  cases hgDB : Nat.ble 1 gDen <;> rw [hgDB] at hchk
  · simp at hchk
  dsimp only at hchk
  have hd : 1 ≤ c.d := Nat.ble_eq.mp hdB
  have hu0N : 1 ≤ c.u0Num := Nat.ble_eq.mp hu0NB
  have hu0D : 1 ≤ c.u0Den := Nat.ble_eq.mp hu0DB
  have hscP : 1 ≤ c.scP := Nat.ble_eq.mp hscPB
  have hscQ : 1 ≤ c.scQ := Nat.ble_eq.mp hscQB
  have hgD : 1 ≤ gDen := Nat.ble_eq.mp hgDB
  set aS := toSIntList c.a
  set pq := evalP0Q0Loop c.d 1 false (.pos 0) (.pos 0) aS
  cases hp0 : pq.1 with
  | neg _ => rw [hp0] at hchk; simp at hchk
  | pos p0n =>
      rw [hp0] at hchk
      dsimp only at hchk
      cases hq0 : pq.2 with
      | neg _ => rw [hq0] at hchk; simp at hchk
      | pos q0n =>
          rw [hq0] at hchk
          dsimp only at hchk
          cases hp0B : Nat.ble 1 p0n <;> rw [hp0B] at hchk
          · simp at hchk
          dsimp only at hchk
          cases hq0B : Nat.ble 1 q0n <;> rw [hq0B] at hchk
          · simp at hchk
          dsimp only at hchk
          have hp0_pos : 1 ≤ p0n := Nat.ble_eq.mp hp0B
          have hq0_pos : 1 ≤ q0n := Nat.ble_eq.mp hq0B
          cases hBnd : Nat.ble
              (Nat.mul (Nat.pow (Nat.mul 5000000 (Nat.mul c.u0Num gDen)) c.d) (Nat.mul p0n p0n))
              (Nat.mul (Nat.pow (Nat.mul 31415926 (Nat.mul c.u0Den gNum)) c.d) (Nat.mul q0n q0n))
          · rw [hBnd] at hchk; simp at hchk
          rw [hBnd] at hchk
          dsimp only at hchk
          have hboundNat :
              (5000000 * (c.u0Num * gDen)) ^ c.d * (p0n * p0n) ≤
              (31415926 * (c.u0Den * gNum)) ^ c.d * (q0n * q0n) := by
            simpa [Nat.ble_eq, Nat.mul_eq, Nat.pow_eq] using hBnd
          cases hchkP : checkSosAtNoR c.d false true c.u0Num (Nat.mul c.u0Den c.scP) c.u0Den 0 aS c.wP
          · rw [hchkP] at hchk; simp at hchk
          rw [hchkP] at hchk
          dsimp only at hchk
          cases hchkQR : checkSosAtNoR c.d true false c.u0Num (Nat.mul c.u0Den c.scQ) c.u0Den 0 aS c.wQR
          · rw [hchkQR] at hchk; simp at hchk
          rw [hchkQR] at hchk
          dsimp only at hchk
          have hchkQL : checkSosAtNoR c.d true false 0 c.u0Num c.u0Den c.u0Den aS c.wQL = true := hchk
          -- Evaluate `P(0)` and `Q(0)` from `evalP0Q0Loop_eq`.
          have hPQ0 := evalP0Q0Loop_eq c.d 0 false (.pos 0) (.pos 0) c.a rfl
          simp only [Nat.mul_zero, Nat.add_zero, s0Seq, SInt.toInt, Int.ofNat_zero,
            Int.cast_zero, zero_add] at hPQ0
          rcases hPQ0 with ⟨hP0_eq, hQ0_eq⟩
          change ((pq.1.toInt : ℤ) : ℝ) = _ at hP0_eq
          change ((pq.2.toInt : ℤ) : ℝ) = _ at hQ0_eq
          rw [hp0] at hP0_eq
          rw [hq0] at hQ0_eq
          simp only [SInt.toInt, Int.cast_natCast] at hP0_eq hQ0_eq
          let coeffs : Fin c.a.length → ℝ := fun i =>
            ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
          let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
          have hu0_pos : 0 < u0 :=
            div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
          have hP0_val :
              ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val 0 = (p0n : ℝ) := by
            rw [hP0_eq]
          have hQ0_val :
              ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                laguerrePoly ((c.d : ℝ) / 2 - 1) k.val 0 = (q0n : ℝ) := by
            rw [hQ0_eq]
          have hP0R : (0 : ℝ) < (p0n : ℝ) := by exact_mod_cast hp0_pos
          have hQ0R : (0 : ℝ) < (q0n : ℝ) := by exact_mod_cast hq0_pos
          have hdenR : (c.u0Den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu0D)
          -- Certify `P(u) ≤ 0` for `u ≥ u0`.
          have hP_le : ∀ u : ℝ, u0 ≤ u →
              ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
            intro u hu
            let y : ℝ := (u - u0) / (c.scP : ℝ)
            have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
            have hsos := checkSosAtNoR_sound c.d false true c.u0Num (Nat.mul c.u0Den c.scP)
              c.u0Den 0 c.a c.wP hchkP y hy_nn
            dsimp only at hsos
            simp only [↓reduceIte] at hsos
            set UP : Polynomial ℤ :=
              Polynomial.C (c.u0Num : ℤ) + Polynomial.C ((Nat.mul c.u0Den c.scP : ℕ) : ℤ) * Polynomial.X
            set VP : Polynomial ℤ :=
              Polynomial.C (c.u0Den : ℤ) + Polynomial.C ((0 : ℕ) : ℤ) * Polynomial.X
            have hVP : Polynomial.aeval y VP = (c.u0Den : ℝ) := by simp [VP]
            have hVP_ne : Polynomial.aeval y VP ≠ 0 := by rw [hVP]; exact hdenR
            have hUP : Polynomial.aeval y UP = (c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y := by
              simp [UP, Nat.mul_eq]
            have hu_eq : Polynomial.aeval y UP / Polynomial.aeval y VP = u := by
              rw [hUP, hVP]
              dsimp only [y, u0]
              field_simp [hdenR, hscPR.ne']
              ring
            rw [aeval_combPoly c.d false UP VP c.a y hVP_ne, hu_eq, hVP] at hsos
            have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (c.a.length - 1) :=
              pow_pos (by exact_mod_cast hu0D) _
            have hsum_eq :
                ∑ i : Fin c.a.length,
                  (if false = true then (-1 : ℝ) ^ i.val else 1) *
                    (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
              refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
            rw [hsum_eq] at hsos
            have hneg : 0 ≤ (c.u0Den : ℝ) ^ (c.a.length - 1) *
                (-(∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u)) := by
              linarith
            have hneg' := nonneg_of_mul_nonneg_right hneg hdenPow
            linarith
          -- Certify `Q(u) ≥ 0` for `u ≥ 0`.
          have hQ_ge : ∀ u : ℝ, 0 ≤ u →
              0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
            intro u hu
            by_cases hu_ge : u0 ≤ u
            · let y : ℝ := (u - u0) / (c.scQ : ℝ)
              have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
              have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
              have hsos := checkSosAtNoR_sound c.d true false c.u0Num (Nat.mul c.u0Den c.scQ)
                c.u0Den 0 c.a c.wQR hchkQR y hy_nn
              dsimp only at hsos
              simp only [Bool.false_eq_true, ↓reduceIte] at hsos
              set UQ : Polynomial ℤ :=
                Polynomial.C (c.u0Num : ℤ) + Polynomial.C ((Nat.mul c.u0Den c.scQ : ℕ) : ℤ) * Polynomial.X
              set VQ : Polynomial ℤ :=
                Polynomial.C (c.u0Den : ℤ) + Polynomial.C ((0 : ℕ) : ℤ) * Polynomial.X
              have hVQ : Polynomial.aeval y VQ = (c.u0Den : ℝ) := by simp [VQ]
              have hVQ_ne : Polynomial.aeval y VQ ≠ 0 := by rw [hVQ]; exact hdenR
              have hUQ : Polynomial.aeval y UQ = (c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scQ : ℝ) * y := by
                simp [UQ, Nat.mul_eq]
              have hu_eq : Polynomial.aeval y UQ / Polynomial.aeval y VQ = u := by
                rw [hUQ, hVQ]
                dsimp only [y, u0]
                field_simp [hdenR, hscQR.ne']
                ring
              rw [aeval_combPoly c.d true UQ VQ c.a y hVQ_ne, hu_eq, hVQ] at hsos
              have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ (c.a.length - 1) :=
                pow_pos (by exact_mod_cast hu0D) _
              have hsum_eq :
                  ∑ i : Fin c.a.length,
                    (if true = true then (-1 : ℝ) ^ i.val else 1) *
                      (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                      laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                  ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
                refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
              rw [hsum_eq] at hsos
              exact nonneg_of_mul_nonneg_right hsos hdenPow
            · have hu_lt : u < u0 := not_le.mp hu_ge
              let t : ℝ := u / (u0 - u)
              have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
              have hsos := checkSosAtNoR_sound c.d true false 0 c.u0Num c.u0Den c.u0Den
                c.a c.wQL hchkQL t ht_nn
              dsimp only at hsos
              simp only [Bool.false_eq_true, ↓reduceIte] at hsos
              set UL : Polynomial ℤ :=
                Polynomial.C ((0 : ℕ) : ℤ) + Polynomial.C (c.u0Num : ℤ) * Polynomial.X
              set VL : Polynomial ℤ :=
                Polynomial.C (c.u0Den : ℤ) + Polynomial.C (c.u0Den : ℤ) * Polynomial.X
              have hVL : Polynomial.aeval t VL = (c.u0Den : ℝ) * (1 + t) := by
                simp [VL]; ring
              have hVL_pos : (0 : ℝ) < Polynomial.aeval t VL := by
                rw [hVL]; exact mul_pos (by exact_mod_cast hu0D) (by linarith)
              have hUL : Polynomial.aeval t UL = (c.u0Num : ℝ) * t := by simp [UL]
              have hu_eq : Polynomial.aeval t UL / Polynomial.aeval t VL = u := by
                rw [hUL, hVL]
                have h1t : 1 + t ≠ 0 := by linarith
                have h1 : ((c.u0Num : ℝ) * t) / ((c.u0Den : ℝ) * (1 + t)) = u0 * t / (1 + t) := by
                  dsimp only [u0]; field_simp [hdenR, h1t]
                rw [h1]
                have hsub : u0 - u ≠ 0 := by linarith
                rw [div_eq_iff h1t]
                dsimp only [t]
                field_simp [hsub]
                ring
              rw [aeval_combPoly c.d true UL VL c.a t hVL_pos.ne', hu_eq] at hsos
              have hfac_pos : (0 : ℝ) < (Polynomial.aeval t VL) ^ (c.a.length - 1) :=
                pow_pos hVL_pos _
              have hsum_eq :
                  ∑ i : Fin c.a.length,
                    (if true = true then (-1 : ℝ) ^ i.val else 1) *
                      (((c.a[i.val] : ℤ) : ℝ) * ((2 ^ i.val * i.val.factorial : ℕ) : ℝ)) *
                      laguerrePoly ((c.d : ℝ) / 2 - 1) i.val u =
                  ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
                    laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
                refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
              rw [hsum_eq] at hsos
              exact nonneg_of_mul_nonneg_right hsos hfac_pos
          have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
          obtain ⟨v, hv_ne, hv_le⟩ := cohn_elkies_upperTriangular hd R hR_upper' hdiag coeffs hu0_pos
            (by rw [hP0_val]; exact hP0R)
            (by rw [hQ0_val]; exact hQ0R)
            hP_le hQ_ge
          rw [hP0_val, hQ0_val] at hv_le
          have hprimal_eq : primalSq R v 0 =
              ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
            unfold primalSq
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            simp only [Pi.zero_apply, add_zero]
            exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
              have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
              rw [hR_upper' i j hij, zero_mul]).symm
          have hconst_le : (u0 / (2 * Real.pi)) * ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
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
              field_simp [hdenR]
            have hnatR :
                ((5000000 : ℝ) * ((c.u0Num : ℝ) * (gDen : ℝ))) ^ c.d * ((p0n : ℝ) * (p0n : ℝ)) ≤
                ((31415926 : ℝ) * ((c.u0Den : ℝ) * (gNum : ℝ))) ^ c.d * ((q0n : ℝ) * (q0n : ℝ)) := by
              have hcast :
                  (((5000000 * (c.u0Num * gDen)) ^ c.d * (p0n * p0n) : ℕ) : ℝ) ≤
                  (((31415926 * (c.u0Den * gNum)) ^ c.d * (q0n * q0n) : ℕ) : ℝ) := by
                exact_mod_cast hboundNat
              push_cast at hcast
              exact hcast
            have hpow_le :
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
                ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
              have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
              have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
              rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
              have hden1 : (0 : ℝ) < (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
              have hden2 : (0 : ℝ) < (q0n : ℝ) ^ 2 := by positivity
              have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
              rw [mul_pow, mul_pow, mul_pow, mul_pow] at hnatR
              have hl : (c.u0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (p0n : ℝ) ^ 2 * (gDen : ℝ) ^ c.d =
                  (5000000 : ℝ) ^ c.d * ((c.u0Num : ℝ) ^ c.d * (gDen : ℝ) ^ c.d) * ((p0n : ℝ) * (p0n : ℝ)) := by ring
              have hr : (gNum : ℝ) ^ c.d * ((c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (q0n : ℝ) ^ 2) =
                  (31415926 : ℝ) ^ c.d * ((c.u0Den : ℝ) ^ c.d * (gNum : ℝ) ^ c.d) * ((q0n : ℝ) * (q0n : ℝ)) := by ring
              linarith
            have hstep1 :
                (u0 / (2 * Real.pi)) * ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
              mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
            have hstep2 :
                (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                  ((p0n : ℝ) / (q0n : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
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

#print axioms checkCeCertINoR_sound

end HermiteSVP.Bkz.CohnElkiesCert160
