import Submission.BkzMath.ThreePoint
import Submission.BkzMath.CohnElkiesCert

/-!
# Pure-Integer Sum-of-Squares & Diagonally-Dominant Congruence Verifier for Three-Point Lattice-Packing Bounds

This module defines a pure-`Int`/`Nat` executable certificate checker `checkThreePtCertI`
(zero `Rat`, zero `native_decide`, strictly kernel `decide`) and proves its master soundness
theorem `checkThreePtCertI_sound` against `ThreePoint.threePoint_upperTriangular`.

Key algebraic architecture:
1. Canonical sparse trivariate polynomials `Poly3I` in `(S₁, S₂, T) = (u + v, u v, d²)`.
2. Fast angle-grouped Newton `(E₁, E₂)` expansion of rotated-Laguerre eigenfunctions
   `B_{a,b,p,q}(u, v, t)` in pure `ℤ[S₁, S₂, T]`, connected identically to
   `ThreePoint.evalRotLagTerms`.
3. Auxiliary SOS blocks certified directly as `∑_r h_r(S₁, S₂, T)²` (`sumSqPoly3`).
4. Four exact residual Gram matrices `(M_{s1}, M_{s3}, M_{s8}, M_{s9})` certified positive
   semidefinite via lower-triangular congruence `B = V M Vᵀ` with `V_ii > 0` and strict
   diagonal dominance `B_ii ≥ ∑_{j ≠ i} |B_ij|` (`checkDiagDomI_sound`).
5. Univariate diagonal `-P(u, u, u²)` and axis `-P(u, 0, 0)` on `u ≥ u₀` certified via
   `CohnElkiesCert.checkSosI`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.ThreePointCert

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.ThreePoint

/-! ## Section 1: Canonical Sparse Trivariate Polynomials in `ℤ[S₁, S₂, T]` -/

structure Exp3 where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def exp3Add (e₁ e₂ : Exp3) : Exp3 :=
  ⟨e₁.a + e₂.a, e₁.b + e₂.b, e₁.c + e₂.c⟩

def exp3Eq (e₁ e₂ : Exp3) : Bool :=
  Nat.beq e₁.a e₂.a && Nat.beq e₁.b e₂.b && Nat.beq e₁.c e₂.c

theorem exp3Eq_iff (e₁ e₂ : Exp3) : exp3Eq e₁ e₂ = true ↔ e₁ = e₂ := by
  cases e₁; cases e₂
  simp [exp3Eq, Nat.beq_eq, and_assoc]

def exp3Lt (e₁ e₂ : Exp3) : Bool :=
  if !Nat.beq e₁.a e₂.a then Nat.blt e₁.a e₂.a
  else if !Nat.beq e₁.b e₂.b then Nat.blt e₁.b e₂.b
  else Nat.blt e₁.c e₂.c

def intIsZero : Int → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

theorem intIsZero_iff (x : Int) : intIsZero x = true ↔ x = 0 := by
  cases x with
  | ofNat n => simp [intIsZero, Nat.beq_eq]
  | negSucc n => simp [intIsZero]

def intEq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem intEq_iff (x y : Int) : intEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [intEq, Nat.beq_eq]

def intBle (x y : Int) : Bool :=
  match y - x with
  | .ofNat _ => true
  | .negSucc _ => false

theorem intBle_iff (x y : Int) : intBle x y = true ↔ x ≤ y := by
  unfold intBle
  cases h : y - x with
  | ofNat n =>
    simp only [true_iff]
    have hnn : (0 : Int) ≤ Int.ofNat n := Int.ofNat_nonneg n
    omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    omega

def intBlt (x y : Int) : Bool := intBle (x + 1) y

theorem intBlt_iff (x y : Int) : intBlt x y = true ↔ x < y := by
  rw [intBlt, intBle_iff]; omega

def evalExp3 (e : Exp3) (s1 s2 t : ℝ) : ℝ :=
  s1 ^ e.a * s2 ^ e.b * t ^ e.c

theorem evalExp3_add (e₁ e₂ : Exp3) (s1 s2 t : ℝ) :
    evalExp3 (exp3Add e₁ e₂) s1 s2 t = evalExp3 e₁ s1 s2 t * evalExp3 e₂ s1 s2 t := by
  simp only [evalExp3, exp3Add, pow_add]; ring

abbrev Poly3I := List (Exp3 × Int)

def poly3EvalR : Poly3I → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (e, c) :: rest, s1, s2, t => (c : ℝ) * evalExp3 e s1 s2 t + poly3EvalR rest s1 s2 t

def poly3Eq : Poly3I → Poly3I → Bool
  | [], [] => true
  | (e₁, c₁) :: p', (e₂, c₂) :: q' => exp3Eq e₁ e₂ && intEq c₁ c₂ && poly3Eq p' q'
  | _, _ => false

theorem poly3Eq_iff : ∀ (p q : Poly3I), poly3Eq p q = true ↔ p = q
  | [], [] => by simp [poly3Eq]
  | [], _ :: _ => by simp [poly3Eq]
  | _ :: _, [] => by simp [poly3Eq]
  | (e₁, c₁) :: p', (e₂, c₂) :: q' => by
    simp only [poly3Eq, Bool.and_eq_true, exp3Eq_iff, intEq_iff, poly3Eq_iff p' q',
      List.cons.injEq, Prod.mk.injEq, and_assoc]

/-- Structurally recursive inner merge for `poly3Add` (zero `Acc.rec`, kernel-reducible). -/
def poly3AddAux (e₁ : Exp3) (c₁ : Int) (p' : Poly3I) (recP : Poly3I → Poly3I) : Poly3I → Poly3I
  | [] => (e₁, c₁) :: p'
  | (e₂, c₂) :: q' =>
    if exp3Eq e₁ e₂ then
      let s := c₁ + c₂
      if intIsZero s then recP q' else (e₁, s) :: recP q'
    else if exp3Lt e₁ e₂ then
      (e₁, c₁) :: recP ((e₂, c₂) :: q')
    else
      (e₂, c₂) :: poly3AddAux e₁ c₁ p' recP q'

/-- Sorted merge addition of two canonical `Poly3I` lists (drops zero entries). -/
def poly3Add : Poly3I → Poly3I → Poly3I
  | [], q => q
  | (e₁, c₁) :: p', q => poly3AddAux e₁ c₁ p' (poly3Add p') q

def poly3Scale (k : Int) (p : Poly3I) : Poly3I :=
  if intIsZero k then [] else p.map (fun ec => (ec.1, k * ec.2))

def poly3MulTerm (e : Exp3) (c : Int) (q : Poly3I) : Poly3I :=
  if intIsZero c then [] else q.map (fun ec => (exp3Add e ec.1, c * ec.2))

def poly3Mul (p q : Poly3I) : Poly3I :=
  p.foldl (fun acc ec => poly3Add acc (poly3MulTerm ec.1 ec.2 q)) []

def poly3Pow (p : Poly3I) : Nat → Poly3I
  | 0 => [(⟨0, 0, 0⟩, 1)]
  | n + 1 => poly3Mul (poly3Pow p n) p

/-- Insert an arbitrary list of `(Exp3 × Int)` terms into canonical sorted `Poly3I`. -/
def poly3FromTerms (ts : List (Exp3 × Int)) : Poly3I :=
  ts.foldl (fun acc ec => if intIsZero ec.2 then acc else poly3Add acc [ec]) []

def poly3ConstCoeff (p : Poly3I) : Int :=
  match p with
  | (⟨0, 0, 0⟩, c) :: _ => c
  | _ => 0

theorem poly3EvalR_add (p q : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (poly3Add p q) s1 s2 t = poly3EvalR p s1 s2 t + poly3EvalR q s1 s2 t := by
  induction p generalizing q with
  | nil => simp [poly3Add, poly3EvalR]
  | cons a p' ihp =>
    rcases a with ⟨e₁, c₁⟩
    induction q with
    | nil => simp [poly3Add, poly3AddAux, poly3EvalR]
    | cons b q' ihq =>
      rcases b with ⟨e₂, c₂⟩
      change poly3EvalR (poly3AddAux e₁ c₁ p' (poly3Add p') ((e₂, c₂) :: q')) s1 s2 t = _
      unfold poly3AddAux
      by_cases heq : exp3Eq e₁ e₂ = true
      · have he : e₁ = e₂ := (exp3Eq_iff e₁ e₂).mp heq
        subst he
        have hrefl : exp3Eq e₁ e₁ = true := (exp3Eq_iff e₁ e₁).mpr rfl
        simp only [hrefl, ↓reduceIte]
        by_cases hzero : intIsZero (c₁ + c₂) = true
        · have hz : c₁ + c₂ = 0 := (intIsZero_iff _).mp hzero
          simp only [hzero, ↓reduceIte, ihp q', poly3EvalR]
          have hcast : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast hz
          linear_combination -evalExp3 e₁ s1 s2 t * hcast
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte, poly3EvalR, Int.cast_add, ihp q']
          ring
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : exp3Lt e₁ e₂ = true
        · simp only [hlt, ↓reduceIte, poly3EvalR, ihp ((e₂, c₂) :: q')]
          ring
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, poly3EvalR]
          change _ + poly3EvalR (poly3Add ((e₁, c₁) :: p') q') s1 s2 t = _
          rw [ihq]; simp only [poly3EvalR]; ring

theorem poly3EvalR_scale (k : Int) (p : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (poly3Scale k p) s1 s2 t = (k : ℝ) * poly3EvalR p s1 s2 t := by
  unfold poly3Scale
  split_ifs with hk
  · have hk0 : k = 0 := (intIsZero_iff k).mp hk
    subst hk0; simp [poly3EvalR]
  · induction p with
    | nil => simp [poly3EvalR]
    | cons a p' ih =>
      rcases a with ⟨e, c⟩
      simp only [List.map_cons, poly3EvalR, Int.cast_mul, ih]
      ring

theorem poly3EvalR_mulTerm (e : Exp3) (c : Int) (q : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (poly3MulTerm e c q) s1 s2 t = (c : ℝ) * evalExp3 e s1 s2 t * poly3EvalR q s1 s2 t := by
  unfold poly3MulTerm
  split_ifs with hc
  · have hc0 : c = 0 := (intIsZero_iff c).mp hc
    subst hc0; simp [poly3EvalR]
  · induction q with
    | nil => simp [poly3EvalR]
    | cons b q' ih =>
      rcases b with ⟨e₂, c₂⟩
      simp only [List.map_cons, poly3EvalR, evalExp3_add, Int.cast_mul, ih]
      ring

private theorem poly3EvalR_mul_foldl (p q acc : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (p.foldl (fun a ec => poly3Add a (poly3MulTerm ec.1 ec.2 q)) acc) s1 s2 t =
      poly3EvalR acc s1 s2 t + poly3EvalR p s1 s2 t * poly3EvalR q s1 s2 t := by
  induction p generalizing acc with
  | nil => simp [poly3EvalR]
  | cons x p' ih =>
    rcases x with ⟨e, c⟩
    simp only [List.foldl_cons, ih, poly3EvalR_add, poly3EvalR_mulTerm, poly3EvalR]
    ring

theorem poly3EvalR_mul (p q : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (poly3Mul p q) s1 s2 t = poly3EvalR p s1 s2 t * poly3EvalR q s1 s2 t := by
  unfold poly3Mul
  rw [poly3EvalR_mul_foldl]
  simp [poly3EvalR]

theorem poly3EvalR_pow (p : Poly3I) (n : Nat) (s1 s2 t : ℝ) :
    poly3EvalR (poly3Pow p n) s1 s2 t = (poly3EvalR p s1 s2 t) ^ n := by
  induction n with
  | zero => simp [poly3Pow, poly3EvalR, evalExp3]
  | succ n ih => simp [poly3Pow, poly3EvalR_mul, ih, pow_succ]

private theorem poly3EvalR_fromTerms_foldl (ts : List (Exp3 × Int)) (acc : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (ts.foldl (fun a ec => if intIsZero ec.2 then a else poly3Add a [ec]) acc) s1 s2 t =
      poly3EvalR acc s1 s2 t + poly3EvalR ts s1 s2 t := by
  induction ts generalizing acc with
  | nil => simp [poly3EvalR]
  | cons x rest ih =>
    rcases x with ⟨e, c⟩
    simp only [List.foldl_cons]
    split_ifs with hc
    · have hc0 : c = 0 := (intIsZero_iff c).mp hc
      subst hc0; rw [ih, poly3EvalR]; simp
    · rw [ih, poly3EvalR_add, poly3EvalR, poly3EvalR, poly3EvalR]; ring

theorem poly3EvalR_fromTerms (ts : List (Exp3 × Int)) (s1 s2 t : ℝ) :
    poly3EvalR (poly3FromTerms ts) s1 s2 t = poly3EvalR ts s1 s2 t := by
  unfold poly3FromTerms
  rw [poly3EvalR_fromTerms_foldl]
  simp [poly3EvalR]

/-- Zero-argument evaluation of canonical `Poly3I`: if sorted and non-zero, `poly3EvalR p 0 0 0 = poly3ConstCoeff p`. -/
def poly3EvalZeroI (p : Poly3I) : Int :=
  p.foldl (fun acc ec => if exp3Eq ec.1 ⟨0, 0, 0⟩ then acc + ec.2 else acc) 0

private theorem poly3EvalZeroI_foldl (p : Poly3I) (acc : Int) :
    ((p.foldl (fun a ec => if exp3Eq ec.1 ⟨0, 0, 0⟩ then a + ec.2 else a) acc : Int) : ℝ) =
      (acc : ℝ) + poly3EvalR p 0 0 0 := by
  induction p generalizing acc with
  | nil => simp [poly3EvalR]
  | cons x rest ih =>
    rcases x with ⟨⟨a, b, c⟩, v⟩
    simp only [List.foldl_cons]
    split_ifs with h0
    · have he : (⟨a, b, c⟩ : Exp3) = ⟨0, 0, 0⟩ := (exp3Eq_iff _ _).mp h0
      cases he
      rw [ih, poly3EvalR, evalExp3]; push_cast; ring
    · have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        by_contra hall; push Not at hall
        rcases hall with ⟨rfl, rfl, rfl⟩
        exact h0 (by decide)
      have hz : evalExp3 ⟨a, b, c⟩ 0 0 0 = 0 := by
        unfold evalExp3
        rcases hne with ha | hb | hc
        · simp [zero_pow ha]
        · simp [zero_pow hb]
        · simp [zero_pow hc]
      rw [ih, poly3EvalR, hz]; ring

theorem poly3EvalR_zero (p : Poly3I) :
    poly3EvalR p 0 0 0 = (poly3EvalZeroI p : ℝ) := by
  unfold poly3EvalZeroI
  have h := poly3EvalZeroI_foldl p 0
  simp only [Int.cast_zero, zero_add] at h
  exact h.symm

/-! ## Section 2: Bivariate Newton `(E₁, E₂)` Expansion of Rotated-Laguerre Basis -/

abbrev Poly2I := List ((Nat × Nat) × Int)

def poly2EvalR : Poly2I → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | ((r, s), c) :: rest, e1, e2 => (c : ℝ) * e1 ^ r * e2 ^ s + poly2EvalR rest e1 e2

def poly2Eq (k₁ k₂ : Nat × Nat) : Bool :=
  Nat.beq k₁.1 k₂.1 && Nat.beq k₁.2 k₂.2

theorem poly2Eq_iff (k₁ k₂ : Nat × Nat) : poly2Eq k₁ k₂ = true ↔ k₁ = k₂ := by
  cases k₁; cases k₂; simp [poly2Eq, Nat.beq_eq]

def poly2Lt (k₁ k₂ : Nat × Nat) : Bool :=
  if !Nat.beq k₁.1 k₂.1 then Nat.blt k₁.1 k₂.1 else Nat.blt k₁.2 k₂.2

/-- Structurally recursive inner merge for `poly2Add` (zero `Acc.rec`, kernel-reducible). -/
def poly2AddAux (k₁ : Nat × Nat) (c₁ : Int) (p' : Poly2I) (recP : Poly2I → Poly2I) : Poly2I → Poly2I
  | [] => (k₁, c₁) :: p'
  | (k₂, c₂) :: q' =>
    if poly2Eq k₁ k₂ then
      let s := c₁ + c₂
      if intIsZero s then recP q' else (k₁, s) :: recP q'
    else if poly2Lt k₁ k₂ then
      (k₁, c₁) :: recP ((k₂, c₂) :: q')
    else
      (k₂, c₂) :: poly2AddAux k₁ c₁ p' recP q'

def poly2Add : Poly2I → Poly2I → Poly2I
  | [], q => q
  | (k₁, c₁) :: p', q => poly2AddAux k₁ c₁ p' (poly2Add p') q

def poly2MulTerm (r s : Nat) (c : Int) (q : Poly2I) : Poly2I :=
  if intIsZero c then [] else q.map (fun kc => ((r + kc.1.1, s + kc.1.2), c * kc.2))

theorem poly2EvalR_add (p q : Poly2I) (e1 e2 : ℝ) :
    poly2EvalR (poly2Add p q) e1 e2 = poly2EvalR p e1 e2 + poly2EvalR q e1 e2 := by
  induction p generalizing q with
  | nil => simp [poly2Add, poly2EvalR]
  | cons a p' ihp =>
    rcases a with ⟨⟨r₁, s₁⟩, c₁⟩
    induction q with
    | nil => simp [poly2Add, poly2AddAux, poly2EvalR]
    | cons b q' ihq =>
      rcases b with ⟨⟨r₂, s₂⟩, c₂⟩
      change poly2EvalR (poly2AddAux (r₁, s₁) c₁ p' (poly2Add p') (((r₂, s₂), c₂) :: q')) e1 e2 = _
      unfold poly2AddAux
      by_cases heq : poly2Eq (r₁, s₁) (r₂, s₂) = true
      · have hk : (r₁, s₁) = (r₂, s₂) := (poly2Eq_iff _ _).mp heq
        rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
        have hrefl : poly2Eq (r₁, s₁) (r₁, s₁) = true := (poly2Eq_iff _ _).mpr rfl
        simp only [hrefl, ↓reduceIte]
        by_cases hzero : intIsZero (c₁ + c₂) = true
        · have hz : c₁ + c₂ = 0 := (intIsZero_iff _).mp hzero
          simp only [hzero, ↓reduceIte, ihp q', poly2EvalR]
          have hcast : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast hz
          linear_combination -(e1 ^ r₁ * e2 ^ s₁) * hcast
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte, poly2EvalR, Int.cast_add, ihp q']; ring
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : poly2Lt (r₁, s₁) (r₂, s₂) = true
        · simp only [hlt, ↓reduceIte, poly2EvalR, ihp (((r₂, s₂), c₂) :: q')]; ring
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, poly2EvalR]
          change _ + poly2EvalR (poly2Add (((r₁, s₁), c₁) :: p') q') e1 e2 = _
          rw [ihq]; simp only [poly2EvalR]; ring

theorem poly2EvalR_mulTerm (r s : Nat) (c : Int) (q : Poly2I) (e1 e2 : ℝ) :
    poly2EvalR (poly2MulTerm r s c q) e1 e2 = (c : ℝ) * e1 ^ r * e2 ^ s * poly2EvalR q e1 e2 := by
  unfold poly2MulTerm
  split_ifs with hc
  · have hc0 : c = 0 := (intIsZero_iff c).mp hc; subst hc0; simp [poly2EvalR]
  · induction q with
    | nil => simp [poly2EvalR]
    | cons b q' ih =>
      rcases b with ⟨⟨r₂, s₂⟩, c₂⟩
      simp only [List.map_cons, poly2EvalR, pow_add, Int.cast_mul, ih]; ring

/-- Linear-time structurally recursive pair `(p_m, p_{m+1})` of Newton power sums. -/
def powSum2Pair : Nat → Poly2I × Poly2I
  | 0 => ([((0, 0), 2)], [((1, 0), 1)])
  | m + 1 =>
    let ab := powSum2Pair m
    (ab.2, poly2Add (poly2MulTerm 1 0 1 ab.2) (poly2MulTerm 0 1 (-1) ab.1))

/-- Newton power-sum polynomial `p_m(E₁, E₂)` satisfying `p_m(x + y, x * y) = x^m + y^m`. -/
def powSum2 (m : Nat) : Poly2I := (powSum2Pair m).1

private theorem poly2EvalR_powSum2Pair (m : Nat) (x y : ℝ) :
    poly2EvalR (powSum2Pair m).1 (x + y) (x * y) = x ^ m + y ^ m ∧
    poly2EvalR (powSum2Pair m).2 (x + y) (x * y) = x ^ (m + 1) + y ^ (m + 1) := by
  induction m with
  | zero =>
    constructor <;> simp [powSum2Pair, poly2EvalR] <;> ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [powSum2Pair, poly2EvalR_add, poly2EvalR_mulTerm, ih.1, ih.2]
    push_cast; ring

theorem poly2EvalR_powSum2 (m : Nat) (x y : ℝ) :
    poly2EvalR (powSum2 m) (x + y) (x * y) = x ^ m + y ^ m :=
  (poly2EvalR_powSum2Pair m x y).1

/-- Exact symmetric Laguerre product in `(E₁, E₂)` for `a ≤ b`:
- If `a = b`, evaluates to `q^(2a) * S_a(x/q) * S_a(y/q)` at `(E₁, E₂) = (x+y, x*y)`.
- If `a ≠ b`, evaluates to `q^(a+b) * (S_a(x/q) * S_b(y/q) + S_b(x/q) * S_a(y/q))`. -/
def symScaledLag2I (d a b q : Nat) : Poly2I :=
  let sa := scaledLaguerreI d a
  let sb := scaledLaguerreI d b
  if a == b then
    (List.range (a + 1)).foldl (fun acc i =>
      let ci := sa.getD i 0
      let diagTerm := poly2MulTerm 0 i (ci * ci * ((q ^ (2 * a - 2 * i) : Nat) : Int)) [((0, 0), 1)]
      let acc1 := poly2Add acc diagTerm
      (List.range (a - i)).foldl (fun acc2 off =>
        let j := i + 1 + off
        let cj := sa.getD j 0
        let term := poly2MulTerm 0 i (ci * cj * ((q ^ (2 * a - i - j) : Nat) : Int)) (powSum2 (j - i))
        poly2Add acc2 term) acc1) []
  else
    (List.range (a + 1)).foldl (fun acc i =>
      let ci := sa.getD i 0
      (List.range (b + 1)).foldl (fun acc2 j =>
        let cj := sb.getD j 0
        let mn := min i j
        let df := max i j - mn
        let term := poly2MulTerm 0 mn (ci * cj * ((q ^ (a + b - i - j) : Nat) : Int)) (powSum2 df)
        poly2Add acc2 term) acc) []

private theorem foldl_poly2Add_eval {α : Type*} (l : List α) (f : α → Poly2I) (acc : Poly2I) (e1 e2 : ℝ) :
    poly2EvalR (l.foldl (fun a x => poly2Add a (f x)) acc) e1 e2 =
      poly2EvalR acc e1 e2 + (l.map (fun x => poly2EvalR (f x) e1 e2)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, poly2EvalR_add]
    ring

private theorem sum_list_range_eq_finset {n : Nat} (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

private theorem scaledLaguerreI_len (d k : Nat) : (scaledLaguerreI d k).length = k + 1 := by
  simp [scaledLaguerreI]

theorem poly2EvalR_symScaledLag2I {d a b q : Nat} (hd : 1 ≤ d) (hq : 0 < q) (x y : ℝ) :
    poly2EvalR (symScaledLag2I d a b q) (x + y) (x * y) =
      let Sa := ((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (x / (q : ℝ))
      let Sb := ((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (y / (q : ℝ))
      let Sa' := ((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (y / (q : ℝ))
      let Sb' := ((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (x / (q : ℝ))
      if a = b then ((q : ℝ) ^ (a + b)) * (Sa * Sb)
      else ((q : ℝ) ^ (a + b)) * (Sa * Sb + Sa' * Sb') := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqS : ∀ (k : Nat) (z : ℝ),
      (q : ℝ) ^ k * (((2 ^ k * k.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) k (z / (q : ℝ))) =
        ∑ i ∈ Finset.range (k + 1),
          ((scaledLaguerreI d k).getD i 0 : ℝ) * (q : ℝ) ^ (k - i) * z ^ i := by
    intro k z
    rw [← polyEvalR_scaledLaguerreI hd k (z / (q : ℝ)), polyEvalR_eq_sum, scaledLaguerreI_len,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow]
    have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - i) * (q : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik]
    rw [hpow]; field_simp [pow_ne_zero i hqR]
  unfold symScaledLag2I
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte]
    have hRHS : (q : ℝ) ^ (a + a) *
        ((((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (x / (q : ℝ))) *
         (((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (y / (q : ℝ)))) =
        (∑ i ∈ Finset.range (a + 1),
          ((scaledLaguerreI d a).getD i 0 : ℝ) * (q : ℝ) ^ (a - i) * x ^ i) *
        (∑ j ∈ Finset.range (a + 1),
          ((scaledLaguerreI d a).getD j 0 : ℝ) * (q : ℝ) ^ (a - j) * y ^ j) := by
      rw [← hqS a x, ← hqS a y, pow_add]; ring
    rw [hRHS]
    -- Expand foldl to double sum over i and j > i
    have hfold : ∀ (l : List Nat) (acc : Poly2I),
        poly2EvalR (l.foldl (fun acc i =>
          let ci := (scaledLaguerreI d a).getD i 0
          let diagTerm := poly2MulTerm 0 i (ci * ci * ((q ^ (2 * a - 2 * i) : Nat) : Int)) [((0, 0), 1)]
          let acc1 := poly2Add acc diagTerm
          (List.range (a - i)).foldl (fun acc2 off =>
            let j := i + 1 + off
            let cj := (scaledLaguerreI d a).getD j 0
            let term := poly2MulTerm 0 i (ci * cj * ((q ^ (2 * a - i - j) : Nat) : Int)) (powSum2 (j - i))
            poly2Add acc2 term) acc1) acc) (x + y) (x * y) =
        poly2EvalR acc (x + y) (x * y) +
        (l.map fun i =>
          let ci := ((scaledLaguerreI d a).getD i 0 : ℝ)
          ci * ci * (q : ℝ) ^ (2 * a - 2 * i) * (x * y) ^ i +
          ∑ off ∈ Finset.range (a - i),
            ci * ((scaledLaguerreI d a).getD (i + 1 + off) 0 : ℝ) *
              (q : ℝ) ^ (2 * a - i - (i + 1 + off)) * (x * y) ^ i *
              (x ^ (i + 1 + off - i) + y ^ (i + 1 + off - i))).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons i rest ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [foldl_poly2Add_eval, poly2EvalR_add, poly2EvalR_mulTerm, sum_list_range_eq_finset]
        simp only [poly2EvalR, pow_zero, mul_one, add_zero, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          Nat.cast_pow, poly2EvalR_mulTerm, poly2EvalR_powSum2]
        ring
    rw [hfold, poly2EvalR, zero_add, sum_list_range_eq_finset]
    -- Match upper-triangle sum to full product of sums!
    let f : Nat → ℝ := fun i => ((scaledLaguerreI d a).getD i 0 : ℝ) * (q : ℝ) ^ (a - i)
    have hprod : (∑ i ∈ Finset.range (a + 1), f i * x ^ i) * (∑ j ∈ Finset.range (a + 1), f j * y ^ j) =
        ∑ i ∈ Finset.range (a + 1), (f i * f i * (x * y) ^ i +
          ∑ off ∈ Finset.range (a - i), f i * f (i + 1 + off) * (x ^ i * y ^ (i + 1 + off) + y ^ i * x ^ (i + 1 + off))) := by
      rw [Finset.sum_mul_sum]
      have hsplit : ∀ i ∈ Finset.range (a + 1),
          (∑ j ∈ Finset.range (a + 1), f i * x ^ i * (f j * y ^ j)) =
            (∑ j ∈ Finset.range i, f i * x ^ i * (f j * y ^ j)) +
            f i * f i * (x * y) ^ i +
            ∑ off ∈ Finset.range (a - i), f i * f (i + 1 + off) * (x ^ i * y ^ (i + 1 + off)) := by
        intro i hi
        have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlen : a + 1 = (i + 1) + (a - i) := by omega
        rw [hlen, Finset.sum_range_add, Finset.sum_range_succ]
        have hdiag : f i * x ^ i * (f i * y ^ i) = f i * f i * (x * y) ^ i := by rw [mul_pow]; ring
        rw [hdiag]
        congr 1
        refine Finset.sum_congr rfl fun off _ => by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Swap double sum ∑_{i} ∑_{j < i} to ∑_{j} ∑_{off < a - j}
      have hswap : ∀ (n : Nat) (g : Nat → ℝ),
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, g i * x ^ i * (g j * y ^ j)) =
          ∑ j ∈ Finset.range (n + 1), ∑ off ∈ Finset.range (n - j),
            g j * g (j + 1 + off) * (y ^ j * x ^ (j + 1 + off)) := by
        intro n g
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          conv_rhs => rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
          have hrew : ∀ j ∈ Finset.range (m + 1),
              (∑ off ∈ Finset.range (m + 1 - j), g j * g (j + 1 + off) * (y ^ j * x ^ (j + 1 + off))) =
              (∑ off ∈ Finset.range (m - j), g j * g (j + 1 + off) * (y ^ j * x ^ (j + 1 + off))) +
              g j * g (m + 1) * (y ^ j * x ^ (m + 1)) := by
            intro j hj
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hsub : m + 1 - j = (m - j) + 1 := by omega
            rw [hsub, Finset.sum_range_succ]
            have heq : j + 1 + (m - j) = m + 1 := by omega
            rw [heq]
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hswap a f]
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [add_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hreord : ∀ A B C : ℝ, A + (B + C) = C + (A + B) := fun _ _ _ => by ring
      rw [hreord, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun off _ => by ring
    rw [hprod]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only
    congr 1
    · dsimp only [f]
      have hpow : (q : ℝ) ^ (a - i) * (q : ℝ) ^ (a - i) = (q : ℝ) ^ (2 * a - 2 * i) := by
        rw [← pow_add]; congr 1; omega
      calc ((scaledLaguerreI d a).getD i 0 : ℝ) * ((scaledLaguerreI d a).getD i 0 : ℝ) *
            (q : ℝ) ^ (2 * a - 2 * i) * (x * y) ^ i
          = ((scaledLaguerreI d a).getD i 0 : ℝ) * ((scaledLaguerreI d a).getD i 0 : ℝ) *
            ((q : ℝ) ^ (a - i) * (q : ℝ) ^ (a - i)) * (x * y) ^ i := by rw [hpow]
        _ = _ := by ring
    · refine Finset.sum_congr rfl fun off hoff => ?_
      have hoff' : off < a - i := Finset.mem_range.mp hoff
      have hja : i + 1 + off ≤ a := by omega
      dsimp only [f]
      have hpow : (q : ℝ) ^ (a - i) * (q : ℝ) ^ (a - (i + 1 + off)) = (q : ℝ) ^ (2 * a - i - (i + 1 + off)) := by
        rw [← pow_add]; congr 1; omega
      have hsub : i + 1 + off - i = 1 + off := by omega
      have hxy1 : (x * y) ^ i * x ^ (1 + off) = y ^ i * x ^ (i + 1 + off) := by
        rw [mul_pow, show i + 1 + off = i + (1 + off) by omega, pow_add]; ring
      have hxy2 : (x * y) ^ i * y ^ (1 + off) = x ^ i * y ^ (i + 1 + off) := by
        rw [mul_pow, show i + 1 + off = i + (1 + off) by omega, pow_add]; ring
      rw [hsub, ← hpow, mul_add]
      rw [mul_assoc _ ((x * y) ^ i), mul_assoc _ ((x * y) ^ i), hxy1, hxy2]
      ring
  · have hbeq : (a == b) = false := beq_false_of_ne hab
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hab]
    have hRHS : (q : ℝ) ^ (a + b) *
        ((((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (x / (q : ℝ))) *
         (((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (y / (q : ℝ))) +
         (((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (y / (q : ℝ))) *
         (((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (x / (q : ℝ)))) =
        ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          ((scaledLaguerreI d a).getD i 0 : ℝ) * ((scaledLaguerreI d b).getD j 0 : ℝ) *
            (q : ℝ) ^ (a + b - i - j) * (x ^ i * y ^ j + y ^ i * x ^ j) := by
      have h1 : (q : ℝ) ^ (a + b) *
          ((((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (x / (q : ℝ))) *
           (((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (y / (q : ℝ)))) =
          (∑ i ∈ Finset.range (a + 1), ((scaledLaguerreI d a).getD i 0 : ℝ) * (q : ℝ) ^ (a - i) * x ^ i) *
          (∑ j ∈ Finset.range (b + 1), ((scaledLaguerreI d b).getD j 0 : ℝ) * (q : ℝ) ^ (b - j) * y ^ j) := by
        rw [← hqS a x, ← hqS b y, pow_add]; ring
      have h2 : (q : ℝ) ^ (a + b) *
          ((((2 ^ a * a.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) a (y / (q : ℝ))) *
           (((2 ^ b * b.factorial : Nat) : ℝ) * laguerrePoly ((d : ℝ) / 2 - 1) b (x / (q : ℝ)))) =
          (∑ i ∈ Finset.range (a + 1), ((scaledLaguerreI d a).getD i 0 : ℝ) * (q : ℝ) ^ (a - i) * y ^ i) *
          (∑ j ∈ Finset.range (b + 1), ((scaledLaguerreI d b).getD j 0 : ℝ) * (q : ℝ) ^ (b - j) * x ^ j) := by
        rw [← hqS a y, ← hqS b x, pow_add]; ring
      rw [mul_add, h1, h2, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (q : ℝ) ^ (a - i) * (q : ℝ) ^ (b - j) = (q : ℝ) ^ (a + b - i - j) := by
        rw [← pow_add]; congr 1; omega
      calc _ = ((scaledLaguerreI d a).getD i 0 : ℝ) * ((scaledLaguerreI d b).getD j 0 : ℝ) *
                ((q : ℝ) ^ (a - i) * (q : ℝ) ^ (b - j)) * (x ^ i * y ^ j + y ^ i * x ^ j) := by ring
        _ = _ := by rw [hpow]
    rw [hRHS]
    have hfold : ∀ (l : List Nat) (acc : Poly2I),
        poly2EvalR (l.foldl (fun acc i =>
          let ci := (scaledLaguerreI d a).getD i 0
          (List.range (b + 1)).foldl (fun acc2 j =>
            let cj := (scaledLaguerreI d b).getD j 0
            let mn := min i j
            let df := max i j - mn
            let term := poly2MulTerm 0 mn (ci * cj * ((q ^ (a + b - i - j) : Nat) : Int)) (powSum2 df)
            poly2Add acc2 term) acc) acc) (x + y) (x * y) =
        poly2EvalR acc (x + y) (x * y) +
        (l.map fun i =>
          ∑ j ∈ Finset.range (b + 1),
            ((scaledLaguerreI d a).getD i 0 : ℝ) * ((scaledLaguerreI d b).getD j 0 : ℝ) *
              (q : ℝ) ^ (a + b - i - j) * (x * y) ^ (min i j) *
              (x ^ (max i j - min i j) + y ^ (max i j - min i j))).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons i rest ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [foldl_poly2Add_eval, sum_list_range_eq_finset]
        simp only [poly2EvalR_mulTerm, pow_zero, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          Nat.cast_pow, poly2EvalR_powSum2]
        ring
    rw [hfold, poly2EvalR, zero_add, sum_list_range_eq_finset]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hxy : (x * y) ^ (min i j) * (x ^ (max i j - min i j) + y ^ (max i j - min i j)) =
        x ^ i * y ^ j + y ^ i * x ^ j := by
      rw [mul_pow, mul_add]
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
        have h1 : x ^ i * y ^ i * x ^ (j - i) = y ^ i * x ^ j := by
          rw [mul_comm (x ^ i), mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
        have h2 : x ^ i * y ^ i * y ^ (j - i) = x ^ i * y ^ j := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
        rw [h1, h2, add_comm]
      · rw [min_eq_right hji, max_eq_left hji]
        have h1 : x ^ j * y ^ j * x ^ (i - j) = x ^ i * y ^ j := by
          rw [mul_comm (x ^ j), mul_assoc, ← pow_add, Nat.add_sub_cancel' hji, mul_comm]
        have h2 : x ^ j * y ^ j * y ^ (i - j) = y ^ i * x ^ j := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hji, mul_comm]
        rw [h1, h2]
    rw [mul_assoc _ ((x * y) ^ _), hxy]

/-! ## Section 3: Angle Substitution `(E₁, E₂) ↦ (S₁, S₂, T)` with Exact `±η` Averaging -/

private theorem binomial_even_avg (X Y : ℝ) (s : Nat) :
    ((X + Y) ^ s + (X - Y) ^ s) / 2 =
      ∑ k ∈ Finset.range (s / 2 + 1), (Nat.choose s (2 * k) : ℝ) * X ^ (s - 2 * k) * (Y ^ 2) ^ k := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib, Finset.sum_div]
  -- Split Finset.range (s + 1) into even and odd indices
  have hterm : ∀ m ∈ Finset.range (s + 1),
      (X ^ m * Y ^ (s - m) * (s.choose m : ℝ) + X ^ m * (-Y) ^ (s - m) * (s.choose m : ℝ)) / 2 =
        if (s - m) % 2 = 0 then (s.choose m : ℝ) * X ^ m * Y ^ (s - m) else 0 := by
    intro m _
    rcases Nat.even_or_odd' (s - m) with ⟨k, hk | hk⟩
    · have hne : (-Y) ^ (2 * k) = Y ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
      rw [hk, hne]; simp only [Nat.mul_mod_right, ↓reduceIte]; ring
    · have hno : (-Y) ^ (2 * k + 1) = -(Y ^ (2 * k + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; rw [pow_succ]; ring
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [hk, hno, ite_eq_right (fun hc => absurd hc hmod)]; ring
  rw [Finset.sum_congr rfl hterm]
  -- Reindex by j = s - m
  have hrev : (∑ m ∈ Finset.range (s + 1),
      if (s - m) % 2 = 0 then (s.choose m : ℝ) * X ^ m * Y ^ (s - m) else 0) =
      ∑ j ∈ Finset.range (s + 1),
      if j % 2 = 0 then (s.choose j : ℝ) * X ^ (s - j) * Y ^ j else 0 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : s + 1 - 1 - j = s - j := by omega
    have h2 : s - (s - j) = j := Nat.sub_sub_self hjs
    rw [h1, h2, Nat.choose_symm hjs]
  rw [hrev]
  -- Filter to even j = 2*k, k ∈ range (s/2 + 1)
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hk' : k < s / 2 + 1 := Finset.mem_range.mp hk
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mul_mod_right, and_true]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [← pow_mul, mul_comm 2 k]

/-- Exact integer polynomial `E2_avg_pow p q s` in `ℤ[S₁, S₂, T]` representing
`((E₂₀ + η)^s + (E₂₀ - η)^s) / 2`. -/
def evalE2AvgPow (p_ang q_ang s : Nat) : Poly3I :=
  let pq : Int := ((p_ang * (q_ang - p_ang) : Nat) : Int)
  let q2 : Int := ((q_ang * q_ang : Nat) : Int)
  let q2p : Int := (q_ang : Int) - 2 * (p_ang : Int)
  let e20 : Poly3I := poly3FromTerms [
    (⟨2, 0, 0⟩, pq),
    (⟨0, 1, 0⟩, q2 - 4 * pq),
    (⟨0, 0, 1⟩, -4 * pq)
  ]
  let ceta : Int := 4 * pq * q2p * q2p
  let etaSq : Poly3I := poly3FromTerms [
    (⟨2, 0, 1⟩, ceta),
    (⟨0, 1, 1⟩, -4 * ceta)
  ]
  (List.range (s / 2 + 1)).foldl (fun acc k =>
    let coeff : Int := (Nat.choose s (2 * k) : Nat)
    let term := poly3Scale coeff (poly3Mul (poly3Pow e20 (s - 2 * k)) (poly3Pow etaSq k))
    poly3Add acc term) []

/-- Substitute `(E₁, E₂)` into `F : Poly2I` with exact `±η` averaging for angle `(p_ang, q_ang)`. -/
def substAnglePoly2 (p_ang q_ang : Nat) (F : Poly2I) : Poly3I :=
  let maxS := F.foldl (fun m kc => max m kc.1.2) 0
  let e2Pows := (List.range (maxS + 1)).map (fun s => evalE2AvgPow p_ang q_ang s)
  F.foldl (fun acc kc =>
    let r := kc.1.1
    let s := kc.1.2
    let c := kc.2
    let e2p := e2Pows.getD s []
    let term := poly3MulTerm ⟨r, 0, 0⟩ (c * ((q_ang ^ r : Nat) : Int)) e2p
    poly3Add acc term) []

theorem poly3EvalR_evalE2AvgPow {p_ang q_ang s : Nat} (hpq : p_ang ≤ q_ang) (hq : 0 < q_ang)
    (u v d_dot : ℝ) :
    let c : ℝ := Real.sqrt ((p_ang : ℝ) / (q_ang : ℝ))
    let sn : ℝ := Real.sqrt (((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ))
    let xP := (q_ang : ℝ) * rotU c sn u v d_dot
    let yP := (q_ang : ℝ) * rotV c sn u v d_dot
    let xM := (q_ang : ℝ) * rotU c (-sn) u v d_dot
    let yM := (q_ang : ℝ) * rotV c (-sn) u v d_dot
    poly3EvalR (evalE2AvgPow p_ang q_ang s) (u + v) (u * v) (d_dot ^ 2) =
      ((xP * yP) ^ s + (xM * yM) ^ s) / 2 := by
  intro c sn xP yP xM yM
  have hqR : (0 : ℝ) < (q_ang : ℝ) := by exact_mod_cast hq
  have hc2 : c ^ 2 = (p_ang : ℝ) / (q_ang : ℝ) := Real.sq_sqrt (by positivity)
  have hs2 : sn ^ 2 = ((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) := Real.sq_sqrt (by positivity)
  have hsubR : ((q_ang - p_ang : Nat) : ℝ) = (q_ang : ℝ) - (p_ang : ℝ) := Nat.cast_sub hpq
  have hcs2 : (c * sn) ^ 2 = (p_ang : ℝ) * ((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) ^ 2 := by
    rw [mul_pow, hc2, hs2]; ring
  let E20 : ℝ := ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * (u + v) ^ 2 +
    (((q_ang * q_ang : Nat) : ℝ) - 4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ)) * (u * v) -
    4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * d_dot ^ 2
  let eta : ℝ := ((q_ang : ℝ) - 2 * (p_ang : ℝ)) * (u - v) * (2 * (q_ang : ℝ) * c * sn * d_dot)
  have hprodP : xP * yP = E20 + eta := by
    dsimp only [xP, yP, rotU, rotV, E20, eta]
    rw [hc2, hs2]
    have hmul : (c * sn) ^ 2 = (p_ang : ℝ) * ((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) ^ 2 := hcs2
    have h1 : ((q_ang : ℝ) * ((p_ang : ℝ) / (q_ang : ℝ) * u + ((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) * v + 2 * c * sn * d_dot)) *
        ((q_ang : ℝ) * (((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) * u + (p_ang : ℝ) / (q_ang : ℝ) * v - 2 * c * sn * d_dot)) =
        ((p_ang : ℝ) * u + ((q_ang - p_ang : Nat) : ℝ) * v + 2 * (q_ang : ℝ) * c * sn * d_dot) *
        (((q_ang - p_ang : Nat) : ℝ) * u + (p_ang : ℝ) * v - 2 * (q_ang : ℝ) * c * sn * d_dot) := by
      field_simp [hqR.ne']
    rw [h1]
    have hcs_sq : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 =
        4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * d_dot ^ 2 := by
      have : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 = 4 * (q_ang : ℝ) ^ 2 * (c * sn) ^ 2 * d_dot ^ 2 := by ring
      rw [this, hmul]; push_cast; field_simp [hqR.ne']
    push_cast at hcs_sq ⊢
    rw [hsubR] at hcs_sq ⊢
    linear_combination -hcs_sq
  have hprodM : xM * yM = E20 - eta := by
    dsimp only [xM, yM, rotU, rotV, E20, eta]
    rw [neg_sq, hc2, hs2]
    have h1 : ((q_ang : ℝ) * ((p_ang : ℝ) / (q_ang : ℝ) * u + ((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) * v + 2 * c * -sn * d_dot)) *
        ((q_ang : ℝ) * (((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ) * u + (p_ang : ℝ) / (q_ang : ℝ) * v - 2 * c * -sn * d_dot)) =
        ((p_ang : ℝ) * u + ((q_ang - p_ang : Nat) : ℝ) * v - 2 * (q_ang : ℝ) * c * sn * d_dot) *
        (((q_ang - p_ang : Nat) : ℝ) * u + (p_ang : ℝ) * v + 2 * (q_ang : ℝ) * c * sn * d_dot) := by
      field_simp [hqR.ne']; ring
    rw [h1]
    have hcs_sq : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 =
        4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * d_dot ^ 2 := by
      have : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 = 4 * (q_ang : ℝ) ^ 2 * (c * sn) ^ 2 * d_dot ^ 2 := by ring
      rw [this, hcs2]; push_cast; field_simp [hqR.ne']
    push_cast at hcs_sq ⊢
    rw [hsubR] at hcs_sq ⊢
    linear_combination -hcs_sq
  have heta_sq : eta ^ 2 =
      4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * ((q_ang : ℝ) - 2 * (p_ang : ℝ)) ^ 2 *
        ((u + v) ^ 2 - 4 * (u * v)) * d_dot ^ 2 := by
    dsimp only [eta]
    have hcs_sq : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 =
        4 * ((p_ang * (q_ang - p_ang) : Nat) : ℝ) * d_dot ^ 2 := by
      have : (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 = 4 * (q_ang : ℝ) ^ 2 * (c * sn) ^ 2 * d_dot ^ 2 := by ring
      rw [this, hcs2]; push_cast; field_simp [hqR.ne']
    have huv : (u - v) ^ 2 = (u + v) ^ 2 - 4 * (u * v) := by ring
    calc (((q_ang : ℝ) - 2 * (p_ang : ℝ)) * (u - v) * (2 * (q_ang : ℝ) * c * sn * d_dot)) ^ 2
        = ((q_ang : ℝ) - 2 * (p_ang : ℝ)) ^ 2 * (u - v) ^ 2 * (2 * (q_ang : ℝ) * c * sn * d_dot) ^ 2 := by ring
      _ = _ := by rw [huv, hcs_sq]; ring
  rw [hprodP, hprodM, binomial_even_avg]
  unfold evalE2AvgPow
  let pq : Int := ((p_ang * (q_ang - p_ang) : Nat) : Int)
  let q2 : Int := ((q_ang * q_ang : Nat) : Int)
  let q2p : Int := (q_ang : Int) - 2 * (p_ang : Int)
  let e20 : Poly3I := poly3FromTerms [(⟨2, 0, 0⟩, pq), (⟨0, 1, 0⟩, q2 - 4 * pq), (⟨0, 0, 1⟩, -4 * pq)]
  let ceta : Int := 4 * pq * q2p * q2p
  let etaSq : Poly3I := poly3FromTerms [(⟨2, 0, 1⟩, ceta), (⟨0, 1, 1⟩, -4 * ceta)]
  have he20 : poly3EvalR e20 (u + v) (u * v) (d_dot ^ 2) = E20 := by
    simp only [e20, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pq, q2, E20]
    push_cast; ring
  have hetaP : poly3EvalR etaSq (u + v) (u * v) (d_dot ^ 2) = eta ^ 2 := by
    rw [heta_sq]
    simp only [etaSq, poly3EvalR_fromTerms, poly3EvalR, evalExp3, ceta, pq, q2p]
    push_cast; ring
  have hfold : ∀ (l : List Nat) (acc : Poly3I),
      poly3EvalR (l.foldl (fun acc k =>
        let coeff : Int := (Nat.choose s (2 * k) : Nat)
        poly3Add acc (poly3Scale coeff (poly3Mul (poly3Pow e20 (s - 2 * k)) (poly3Pow etaSq k)))) acc)
        (u + v) (u * v) (d_dot ^ 2) =
      poly3EvalR acc (u + v) (u * v) (d_dot ^ 2) +
        (l.map fun k => (Nat.choose s (2 * k) : ℝ) * E20 ^ (s - 2 * k) * (eta ^ 2) ^ k).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, poly3EvalR_add, poly3EvalR_scale,
        poly3EvalR_mul, poly3EvalR_pow, he20, hetaP, Int.cast_natCast]
      ring
  rw [hfold, poly3EvalR, zero_add, sum_list_range_eq_finset]

theorem poly3EvalR_substAnglePoly2 {p_ang q_ang : Nat} (hpq : p_ang ≤ q_ang) (hq : 0 < q_ang)
    (F : Poly2I) (u v d_dot : ℝ) :
    let c : ℝ := Real.sqrt ((p_ang : ℝ) / (q_ang : ℝ))
    let sn : ℝ := Real.sqrt (((q_ang - p_ang : Nat) : ℝ) / (q_ang : ℝ))
    let xP := (q_ang : ℝ) * rotU c sn u v d_dot
    let yP := (q_ang : ℝ) * rotV c sn u v d_dot
    let xM := (q_ang : ℝ) * rotU c (-sn) u v d_dot
    let yM := (q_ang : ℝ) * rotV c (-sn) u v d_dot
    poly3EvalR (substAnglePoly2 p_ang q_ang F) (u + v) (u * v) (d_dot ^ 2) =
      (poly2EvalR F (xP + yP) (xP * yP) + poly2EvalR F (xM + yM) (xM * yM)) / 2 := by
  intro c sn xP yP xM yM
  have hqR : (0 : ℝ) < (q_ang : ℝ) := by exact_mod_cast hq
  have hcs : c ^ 2 + sn ^ 2 = 1 := by
    dsimp only [c, sn]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hpq]
    field_simp [hqR.ne']; ring
  have hsumP : xP + yP = (q_ang : ℝ) * (u + v) := by
    dsimp only [xP, yP]; rw [← mul_add, rotU_add_rotV hcs]
  have hsumM : xM + yM = (q_ang : ℝ) * (u + v) := by
    dsimp only [xM, yM]; rw [← mul_add, rotU_add_rotV (by simpa [neg_sq] using hcs)]
  unfold substAnglePoly2
  set maxS := F.foldl (fun m kc => max m kc.1.2) 0
  set e2Pows := (List.range (maxS + 1)).map (fun s => evalE2AvgPow p_ang q_ang s)
  have hmax_ge : ∀ (l : List ((Nat × Nat) × Int)) (m0 : Nat),
      ∀ kc ∈ l, kc.1.2 ≤ l.foldl (fun m x => max m x.1.2) m0 := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x rest ih =>
      intro m0 kc hkc
      simp only [List.foldl_cons]
      have hmono : ∀ (l' : List ((Nat × Nat) × Int)) (a b : Nat), a ≤ b →
          l'.foldl (fun m y => max m y.1.2) a ≤ l'.foldl (fun m y => max m y.1.2) b := by
        intro l'
        induction l' with
        | nil => intro _ _ h; exact h
        | cons y r' ihr => intro a b h; exact ihr _ _ (max_le_max h le_rfl)
      have hge0 : ∀ (l' : List ((Nat × Nat) × Int)) (a : Nat), a ≤ l'.foldl (fun m y => max m y.1.2) a := by
        intro l'
        induction l' with
        | nil => intro a; exact le_rfl
        | cons y r' ihr => intro a; exact (Nat.le_max_left a y.1.2).trans (ihr _)
      rcases List.mem_cons.mp hkc with rfl | hmem
      · exact (Nat.le_max_right m0 kc.1.2).trans (hge0 rest _)
      · exact ih (max m0 x.1.2) kc hmem
  have hget : ∀ s, s ≤ maxS → e2Pows.getD s [] = evalE2AvgPow p_ang q_ang s := by
    intro s hs
    simp [e2Pows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hs)]
  have hfold : ∀ (l : Poly2I) (acc : Poly3I), (∀ kc ∈ l, kc.1.2 ≤ maxS) →
      poly3EvalR (l.foldl (fun acc kc =>
        let term := poly3MulTerm ⟨kc.1.1, 0, 0⟩ (kc.2 * ((q_ang ^ kc.1.1 : Nat) : Int)) (e2Pows.getD kc.1.2 [])
        poly3Add acc term) acc) (u + v) (u * v) (d_dot ^ 2) =
      poly3EvalR acc (u + v) (u * v) (d_dot ^ 2) +
        (poly2EvalR l (xP + yP) (xP * yP) + poly2EvalR l (xM + yM) (xM * yM)) / 2 := by
    intro l
    induction l with
    | nil => intro acc _; simp [poly2EvalR]
    | cons kc rest ih =>
      intro acc hle
      rcases kc with ⟨⟨r, s⟩, coeff⟩
      have hs : s ≤ maxS := hle ((r, s), coeff) (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hle x (List.mem_cons_of_mem _ hx)), poly3EvalR_add, poly3EvalR_mulTerm,
          hget s hs, poly3EvalR_evalE2AvgPow hpq hq u v d_dot, poly2EvalR, poly2EvalR, hsumP, hsumM]
      dsimp only [xP, yP, xM, yM, c, sn]
      simp only [evalExp3, pow_zero, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, mul_pow]
      ring
  rw [hfold F [] (fun kc hkc => hmax_ge F 0 kc hkc), poly3EvalR, zero_add]

/-! ## Section 4: Diagonally-Dominant Congruence `V M Vᵀ` PSD Verifier (`checkDiagDomI`) -/

/-- Check symmetric `B` is diagonally dominant: `∀ i, ∑_{j ≠ i} |B i j| ≤ B i i` implies `zᵀ B z ≥ 0`. -/
theorem diagDom_quadForm_nonneg {m : Nat} (B : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, B i j = B j i)
    (hdom : ∀ i : Fin m, (∑ j : Fin m, if j = i then 0 else |B i j|) ≤ B i i)
    (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, B i j * z i * z j := by
  have h1 : ∀ i j : Fin m,
      -(|B i j| * (z i ^ 2 + z j ^ 2) / 2) ≤ B i j * z i * z j := by
    intro i j
    have habs : -( |B i j| * |z i * z j| ) ≤ B i j * (z i * z j) := by
      have := neg_abs_le (B i j * (z i * z j)); rwa [abs_mul] at this
    have ham : 2 * |z i * z j| ≤ z i ^ 2 + z j ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
    have hnn : 0 ≤ |B i j| := abs_nonneg _
    nlinarith
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, B i j * z i * z j) =
      (∑ i : Fin m, B i i * z i ^ 2) +
      ∑ i : Fin m, ∑ j : Fin m, if j = i then 0 else B i j * z i * z j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrew : (∑ j : Fin m, B i j * z i * z j) =
        B i i * z i * z i + ∑ j : Fin m, if j = i then 0 else B i j * z i * z j := by
      have hite : ∀ j : Fin m, B i j * z i * z j =
          (if j = i then B i j * z i * z j else 0) + (if j = i then 0 else B i j * z i * z j) := by
        intro j; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => hite j, Finset.sum_add_distrib]
      congr 1; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrew]; ring
  have hoff_ge :
      -(∑ i : Fin m, (∑ j : Fin m, if j = i then 0 else |B i j|) * z i ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, if j = i then 0 else B i j * z i * z j := by
    have hstep :
        (∑ i : Fin m, ∑ j : Fin m, if j = i then 0 else -(|B i j| * (z i ^ 2 + z j ^ 2) / 2)) ≤
          ∑ i : Fin m, ∑ j : Fin m, if j = i then 0 else B i j * z i * z j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact le_rfl
        · exact h1 i j
    have heq :
        (∑ i : Fin m, ∑ j : Fin m, if j = i then 0 else -(|B i j| * (z i ^ 2 + z j ^ 2) / 2)) =
          -(∑ i : Fin m, (∑ j : Fin m, if j = i then 0 else |B i j|) * z i ^ 2) := by
      have hterm : ∀ i j : Fin m,
          (if j = i then (0 : ℝ) else -(|B i j| * (z i ^ 2 + z j ^ 2) / 2)) =
            -(if j = i then 0 else |B i j| * z i ^ 2 / 2) +
            -(if j = i then 0 else |B i j| * z j ^ 2 / 2) := by
        intro i j; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hswap : (∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else |B i j| * z j ^ 2 / 2) =
          ∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else |B i j| * z i ^ 2 / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · simp [h]
        · have h' : j ≠ i := Ne.symm h
          simp [h, h', hsym j i]
      rw [hswap]
      have hcomb : ∀ i : Fin m,
          (∑ j : Fin m, if j = i then (0 : ℝ) else |B i j| * z i ^ 2 / 2) =
            (∑ j : Fin m, if j = i then (0 : ℝ) else |B i j|) * z i ^ 2 / 2 := by
        intro i; rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      simp_rw [hcomb]
      rw [← Finset.sum_div]
      ring
    linarith
  rw [hsplit]
  have hdiag_ge : 0 ≤ ∑ i : Fin m, (B i i - ∑ j : Fin m, if j = i then 0 else |B i j|) * z i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _)
  have hrew : (∑ i : Fin m, (B i i - ∑ j : Fin m, if j = i then 0 else |B i j|) * z i ^ 2) =
      (∑ i : Fin m, B i i * z i ^ 2) - ∑ i : Fin m, (∑ j : Fin m, if j = i then 0 else |B i j|) * z i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Surjectivity of `Vᵀ` for any lower-triangular `V` with nonzero diagonal (backward substitution). -/
theorem lowerTri_transpose_surj :
    ∀ (m : Nat) (V : Fin m → Fin m → ℝ),
      (∀ i j : Fin m, i < j → V i j = 0) → (∀ i : Fin m, V i i ≠ 0) →
      ∀ x : Fin m → ℝ, ∃ z : Fin m → ℝ, ∀ j : Fin m, (∑ i : Fin m, V i j * z i) = x j
  | 0, _, _, _, _ => ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | k + 1, V, hlow, hdiag, x => by
    obtain ⟨z', hz'⟩ := lowerTri_transpose_surj k (tailMat V)
      (fun i j hij => hlow i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      (fun i => hdiag i.succ) (fun j => x j.succ)
    let z0 : ℝ := (x 0 - ∑ i : Fin k, V i.succ 0 * z' i) / V 0 0
    refine ⟨Fin.cons z0 z', fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      dsimp only [z0]; field_simp [hdiag 0]; ring
    · intro j'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h0 : V 0 j'.succ = 0 := hlow 0 j'.succ (Fin.succ_pos j')
      rw [h0, zero_mul, zero_add]
      exact hz' j'

/-- Congruence PSD lemma: if `V` is lower-triangular with positive diagonal and `B = V M Vᵀ` is
diagonally dominant, then `xᵀ M x ≥ 0` for all `x`. -/
theorem quadForm_nonneg_of_diagDom {m : Nat} (M V : Fin m → Fin m → ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    (hVlow : ∀ i j, i < j → V i j = 0) (hVdiag : ∀ i, 0 < V i i)
    (hdom : ∀ i : Fin m,
      (∑ j : Fin m, if j = i then 0 else |∑ k : Fin m, ∑ l : Fin m, V i k * M k l * V j l|) ≤
        ∑ k : Fin m, ∑ l : Fin m, V i k * M k l * V i l)
    (x : Fin m → ℝ) :
    0 ≤ ∑ k : Fin m, ∑ l : Fin m, M k l * x k * x l := by
  let B : Fin m → Fin m → ℝ := fun i j => ∑ k : Fin m, ∑ l : Fin m, V i k * M k l * V j l
  have hBsym : ∀ i j, B i j = B j i := by
    intro i j; dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hMsym k l]; ring
  obtain ⟨z, hz⟩ := lowerTri_transpose_surj m V hVlow (fun i => (hVdiag i).ne') x
  have hquad : (∑ k : Fin m, ∑ l : Fin m, M k l * x k * x l) =
      ∑ i : Fin m, ∑ j : Fin m, B i j * z i * z j := by
    have h1 : ∀ k l : Fin m, M k l * x k * x l =
        ∑ i : Fin m, ∑ j : Fin m, V i k * M k l * V j l * z i * z j := by
      intro k l
      rw [← hz k, ← hz l]
      calc M k l * (∑ i : Fin m, V i k * z i) * (∑ j : Fin m, V j l * z j)
          = (∑ i : Fin m, M k l * (V i k * z i)) * (∑ j : Fin m, V j l * z j) := by
            congr 1; rw [Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ j : Fin m, (M k l * (V i k * z i)) * (V j l * z j) := by
            rw [Finset.sum_mul_sum]
        _ = ∑ i : Fin m, ∑ j : Fin m, V i k * M k l * V j l * z i * z j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    have h2 : (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, V i k * M k l * V j l * z i * z j) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, V i k * M k l * V j l * z i * z j := by
      calc _ = ∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, V i k * M k l * V j l * z i * z j :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, ∑ j : Fin m, V i k * M k l * V j l * z i * z j :=
            Finset.sum_comm
        _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m, V i k * M k l * V j l * z i * z j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, V i k * M k l * V j l * z i * z j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [B]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hquad]
  exact diagDom_quadForm_nonneg B hBsym hdom z

/-- Executable integer entry lookup for dense `List (List Int)` matrices. -/
def matGet (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Fast lower-triangular × full matrix multiplication `VM[i][l] = ∑_{k ≤ i} V[i][k] * M[k][l]`. -/
def matMulLowerI (m : Nat) (V M : List (List Int)) : List (List Int) :=
  (List.range m).map fun i =>
    let rowV := V.getD i []
    (List.range m).map fun l =>
      (List.range (i + 1)).foldl (fun acc k => acc + rowV.getD k 0 * matGet M k l) 0

/-- Executable pure-integer `DiagDom` checker verifying `V` lower-triangular (`V[i][i] > 0`),
`M` symmetric, and `B = V M Vᵀ` diagonally dominant (`B[i][i] ≥ ∑_{j ≠ i} |B[i][j]|`). -/
def checkDiagDomI (m : Nat) (M V : List (List Int)) : Bool :=
  let symOk := (List.range m).all fun i =>
    (List.range m).all fun j => intEq (matGet M i j) (matGet M j i)
  let lowOk := (List.range m).all fun i =>
    intBlt 0 (matGet V i i) &&
    ((List.range m).all fun j => if Nat.blt i j then intIsZero (matGet V i j) else true)
  if symOk && lowOk then
    let VM := matMulLowerI m V M
    (List.range m).all fun i =>
      let rowVM := VM.getD i []
      let rowVi := V.getD i []
      let bii := (List.range (i + 1)).foldl (fun acc l => acc + rowVM.getD l 0 * rowVi.getD l 0) 0
      let offSum := (List.range m).foldl (fun acc j =>
        if Nat.beq j i then acc
        else
          let rowVj := V.getD j []
          let bij := (List.range (j + 1)).foldl (fun a l => a + rowVM.getD l 0 * rowVj.getD l 0) 0
          acc + (Int.natAbs bij : Int)) 0
      intBle offSum bii
  else false

private theorem foldl_add_int {α : Type*} (l : List α) (f : α → Int) (acc : Int) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem cast_sum_list_range_int (n : Nat) (f : Nat → Int) :
    (((List.range n).map f).sum : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Int.cast_add, ih, Finset.sum_range_succ]

theorem checkDiagDomI_sound (m : Nat) (M V : List (List Int))
    (hchk : checkDiagDomI m M V = true) (x : Fin m → ℝ) :
    0 ≤ ∑ k : Fin m, ∑ l : Fin m, (matGet M k.val l.val : ℝ) * x k * x l := by
  unfold checkDiagDomI at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hpre
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, intEq_iff, intBlt_iff, intBle_iff] at hpre hchk
    rcases hpre with ⟨hMsymI, hVlowI⟩
    let Mr : Fin m → Fin m → ℝ := fun i j => (matGet M i.val j.val : ℝ)
    let Vr : Fin m → Fin m → ℝ := fun i j => (matGet V i.val j.val : ℝ)
    have hMsym : ∀ i j : Fin m, Mr i j = Mr j i := fun i j => by
      dsimp only [Mr]; exact_mod_cast hMsymI i.val i.isLt j.val j.isLt
    have hVlow : ∀ i j : Fin m, i < j → Vr i j = 0 := fun i j hij => by
      have h := (hVlowI i.val i.isLt).2 j.val j.isLt
      have hblt : Nat.blt i.val j.val = true := Nat.blt_eq.mpr (Fin.lt_def.mp hij)
      simp only [hblt, ↓reduceIte, intIsZero_iff] at h
      dsimp only [Vr]; exact_mod_cast h
    have hVdiag : ∀ i : Fin m, 0 < Vr i i := fun i => by
      dsimp only [Vr]; exact_mod_cast (hVlowI i.val i.isLt).1
    have hVM_get : ∀ (i l : Fin m),
        (((matMulLowerI m V M).getD i.val []).getD l.val 0 : ℝ) =
          ∑ k : Fin m, Vr i k * Mr k l := by
      intro i l
      have h1 : ((matMulLowerI m V M).getD i.val []).getD l.val 0 =
          (List.range (i.val + 1)).foldl (fun acc k => acc + matGet V i.val k * matGet M k l.val) 0 := by
        unfold matMulLowerI matGet
        simp [List.getD_eq_getElem?_getD, i.isLt, l.isLt]
      rw [h1, foldl_add_int, zero_add, cast_sum_list_range_int]
      symm
      -- Compare ∑ k : Fin m with ∑ k ∈ range (i.val + 1)
      have hrew_fin : (∑ k : Fin m, Vr i k * Mr k l) =
          ∑ k : Fin m, if hk : k.val < m then Vr i ⟨k.val, hk⟩ * Mr ⟨k.val, hk⟩ l else 0 :=
        Finset.sum_congr rfl fun k _ => by simp [k.isLt]
      rw [hrew_fin, Fin.sum_univ_eq_sum_range (fun k => if hk : k < m then Vr i ⟨k, hk⟩ * Mr ⟨k, hk⟩ l else 0)]
      have hsub : Finset.range (i.val + 1) ⊆ Finset.range m :=
        Finset.range_mono (Nat.succ_le_of_lt i.isLt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp (hsub hk)
        simp only [hkm, ↓reduceDIte, Int.cast_mul]; rfl
      · intro k hkm hnot
        have hkm' : k < m := Finset.mem_range.mp hkm
        have hik : i.val < k := by
          have := Finset.mem_range.not.mp hnot; omega
        simp only [hkm', ↓reduceDIte]
        rw [hVlow i ⟨k, hkm'⟩ (Fin.lt_def.mpr hik), zero_mul]
    have hB_eq : ∀ (i j : Fin m),
        (((List.range (j.val + 1)).foldl (fun a l =>
          a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j.val []).getD l 0) 0 : Int) : ℝ) =
          ∑ k : Fin m, ∑ l : Fin m, Vr i k * Mr k l * Vr j l := by
      intro i j
      rw [foldl_add_int, zero_add, cast_sum_list_range_int]
      have hsub : Finset.range (j.val + 1) ⊆ Finset.range m :=
        Finset.range_mono (Nat.succ_le_of_lt j.isLt)
      have hsum_m : (∑ l ∈ Finset.range (j.val + 1),
          ((((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j.val []).getD l 0 : Int) : ℝ)) =
          ∑ l : Fin m, (∑ k : Fin m, Vr i k * Mr k l) * Vr j l := by
        symm
        have hrew_fin : (∑ l : Fin m, (∑ k : Fin m, Vr i k * Mr k l) * Vr j l) =
            ∑ l : Fin m, if hl : l.val < m then (∑ k : Fin m, Vr i k * Mr k ⟨l.val, hl⟩) * Vr j ⟨l.val, hl⟩ else 0 :=
          Finset.sum_congr rfl fun l _ => by simp [l.isLt]
        rw [hrew_fin, Fin.sum_univ_eq_sum_range (fun l => if hl : l < m then (∑ k : Fin m, Vr i k * Mr k ⟨l, hl⟩) * Vr j ⟨l, hl⟩ else 0)]
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl => ?_
          have hlm : l < m := Finset.mem_range.mp (hsub hl)
          simp only [hlm, ↓reduceDIte, Int.cast_mul, hVM_get i ⟨l, hlm⟩]; rfl
        · intro l hlm hnot
          have hlm' : l < m := Finset.mem_range.mp hlm
          have hjl : j.val < l := by have := Finset.mem_range.not.mp hnot; omega
          simp only [hlm', ↓reduceDIte]
          rw [hVlow j ⟨l, hlm'⟩ (Fin.lt_def.mpr hjl), mul_zero]
      rw [hsum_m]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    refine quadForm_nonneg_of_diagDom Mr Vr hMsym hVlow hVdiag ?_ x
    intro i
    have hi := hchk i.val i.isLt
    have hiR : (((List.range m).foldl (fun acc j =>
        if Nat.beq j i.val then acc
        else acc + (Int.natAbs ((List.range (j + 1)).foldl (fun a l =>
          a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j []).getD l 0) 0) : Int)) 0 : Int) : ℝ) ≤
        (((List.range (i.val + 1)).foldl (fun acc l =>
          acc + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD i.val []).getD l 0) 0 : Int) : ℝ) := by
      exact_mod_cast hi
    rw [hB_eq i i] at hiR
    refine le_trans ?_ hiR
    have hfold_off :
        ((List.range m).foldl (fun acc j =>
          if Nat.beq j i.val then acc
          else acc + (Int.natAbs ((List.range (j + 1)).foldl (fun a l =>
            a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j []).getD l 0) 0) : Int)) 0) =
        ((List.range m).map fun j =>
          if j = i.val then (0 : Int)
          else (Int.natAbs ((List.range (j + 1)).foldl (fun a l =>
            a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j []).getD l 0) 0) : Int)).sum := by
      have hrew : ∀ (l : List Nat) (acc : Int),
          l.foldl (fun acc j => if Nat.beq j i.val then acc else acc + (Int.natAbs ((List.range (j + 1)).foldl (fun a l =>
            a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j []).getD l 0) 0) : Int)) acc =
          l.foldl (fun acc j => acc + (if j = i.val then (0 : Int) else (Int.natAbs ((List.range (j + 1)).foldl (fun a l =>
            a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j []).getD l 0) 0) : Int))) acc := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons j rest ih =>
          intro acc
          simp only [List.foldl_cons]
          by_cases hji : j = i.val
          · have hb : Nat.beq j i.val = true := Nat.beq_eq.mpr hji
            rw [hb]; simp only [hji, ↓reduceIte, add_zero]; exact ih acc
          · have hb : Nat.beq j i.val = false := by
              cases h : Nat.beq j i.val
              · rfl
              · exact absurd (Nat.beq_eq.mp h) hji
            rw [hb]; simp only [hji, Bool.false_eq_true, ↓reduceIte]; exact ih _
      rw [hrew, foldl_add_int, zero_add]
    rw [hfold_off, cast_sum_list_range_int, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp only [hji, hne, ↓reduceIte]
      rw [← hB_eq i j]
      have habs : ((Int.natAbs ((List.range (j.val + 1)).foldl (fun a l =>
          a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j.val []).getD l 0) 0) : Int) : ℝ) =
          |(((List.range (j.val + 1)).foldl (fun a l =>
          a + ((matMulLowerI m V M).getD i.val []).getD l 0 * (V.getD j.val []).getD l 0) 0 : Int) : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      exact habs.ge
  · simp at hchk

/-! ### Fast Structural `O(m³)` DiagDom Checker (Zero `List.getD` in Inner Loops) -/

/-- Exact structural dot product on equal-length integer rows (zero `List.getD` overhead). -/
def dotListI : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotListI xs ys
  | _, _ => 0

private theorem dotListI_eq_sum_range : ∀ (m : Nat) (xs ys : List Int),
    xs.length = m → ys.length = m →
    (dotListI xs ys : ℝ) = ∑ k ∈ Finset.range m, (xs.getD k 0 : ℝ) * (ys.getD k 0 : ℝ)
  | 0, [], [], _, _ => by simp [dotListI]
  | m + 1, x :: xs, y :: ys, hx, hy => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
      simp only [dotListI, Int.cast_add, Int.cast_mul, Finset.sum_range_succ']
      rw [dotListI_eq_sum_range m xs ys hx hy, add_comm]
      have h0 : ((x :: xs).getD 0 0 : ℝ) * ((y :: ys).getD 0 0 : ℝ) = (x : ℝ) * (y : ℝ) := by
        simp [List.getD_eq_getElem?_getD]
      rw [h0]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => rfl)
  | 0, _ :: _, _, hx, _ => by simp at hx
  | 0, [], _ :: _, _, hy => by simp at hy
  | _ + 1, [], _, hx, _ => by simp at hx
  | _ + 1, _ :: _, [], _, hy => by simp at hy

def checkDiagDomRowOff (rowVM : List Int) (i : Nat) : Nat → List (List Int) → Int → Int
  | _, [], acc => acc
  | j, rowVj :: restV, acc =>
      let acc' := if Nat.beq j i then acc else acc + (Int.natAbs (dotListI rowVM rowVj) : Int)
      checkDiagDomRowOff rowVM i (j + 1) restV acc'

private theorem checkDiagDomRowOff_eq (rowVM : List Int) (i : Nat) :
    ∀ (l : List (List Int)) (j0 : Nat) (acc : Int),
      (checkDiagDomRowOff rowVM i j0 l acc : ℝ) =
        (acc : ℝ) + ∑ off ∈ Finset.range l.length,
          if j0 + off = i then (0 : ℝ) else |(dotListI rowVM (l.getD off []) : ℝ)|
  | [], _, acc => by simp [checkDiagDomRowOff]
  | rowVj :: restV, j0, acc => by
      simp only [checkDiagDomRowOff, List.length_cons, Finset.sum_range_succ']
      rw [checkDiagDomRowOff_eq rowVM i restV (j0 + 1) _]
      have hsum : (∑ off ∈ Finset.range restV.length,
          if j0 + 1 + off = i then (0 : ℝ) else |(dotListI rowVM (restV.getD off []) : ℝ)|) =
          (∑ off ∈ Finset.range restV.length,
          if j0 + (off + 1) = i then (0 : ℝ) else |(dotListI rowVM ((rowVj :: restV).getD (off + 1) []) : ℝ)|) :=
        Finset.sum_congr rfl fun off _ => by
          have hidx : j0 + 1 + off = j0 + (off + 1) := by omega
          simp only [hidx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [hsum]
      by_cases hji : j0 = i
      · subst hji
        simp [Nat.beq_refl]
      · have hb : Nat.beq j0 i = false := by
          cases h : Nat.beq j0 i
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hji
        have habs : (((Int.natAbs (dotListI rowVM rowVj) : Int) : ℝ)) = |(dotListI rowVM rowVj : ℝ)| := by
          rw [Int.natCast_natAbs, Int.cast_abs]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hji, Int.cast_add, habs,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        ring

def checkDiagDomRows (M V : List (List Int)) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, rowVi :: restV =>
      let rowVM := M.map (fun rowM => dotListI rowVi rowM)
      let bii := dotListI rowVM rowVi
      let off := checkDiagDomRowOff rowVM i 0 V 0
      intBle off bii && checkDiagDomRows M V (i + 1) restV

private theorem checkDiagDomRows_sound (M V : List (List Int)) :
    ∀ (l : List (List Int)) (i0 : Nat),
      checkDiagDomRows M V i0 l = true →
      ∀ off < l.length,
        let rowVi := l.getD off []
        let rowVM := M.map (fun rowM => dotListI rowVi rowM)
        (checkDiagDomRowOff rowVM (i0 + off) 0 V 0 : ℝ) ≤ (dotListI rowVM rowVi : ℝ)
  | [], _, _, _, h => by simp at h
  | rowVi :: restV, i0, hchk, off, hoff => by
      simp only [checkDiagDomRows, Bool.and_eq_true] at hchk
      cases off with
      | zero =>
        simp only [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        exact_mod_cast (intBle_iff _ _).mp hchk.1
      | succ k =>
        have hk : k < restV.length := by simp at hoff; omega
        have hrec := checkDiagDomRows_sound M V restV (i0 + 1) hchk.2 k hk
        simp only [show i0 + 1 + k = i0 + (k + 1) by omega,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hrec ⊢
        exact hrec

/-- Fast `O(m³)` structural DiagDom checker exploiting `M = Mᵀ` (`(V M)[i][l] = dot(V[i], M[l])`). -/
def checkDiagDomFastI (m : Nat) (M V : List (List Int)) : Bool :=
  let dimsOk := Nat.beq M.length m && Nat.beq V.length m &&
    M.all (fun r => Nat.beq r.length m) && V.all (fun r => Nat.beq r.length m)
  let symOk := (List.range m).all fun i =>
    (List.range m).all fun j => intEq (matGet M i j) (matGet M j i)
  let lowOk := (List.range m).all fun i =>
    intBlt 0 (matGet V i i) &&
    ((List.range m).all fun j => if Nat.blt i j then intIsZero (matGet V i j) else true)
  if dimsOk && symOk && lowOk then
    checkDiagDomRows M V 0 V
  else false

theorem checkDiagDomFastI_sound (m : Nat) (M V : List (List Int))
    (hchk : checkDiagDomFastI m M V = true) (x : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, (matGet M i.val j.val : ℝ) * x i * x j := by
  unfold checkDiagDomFastI at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hpre
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, List.mem_range] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨hMlen, hVlen⟩, hMrows⟩, hVrows⟩, hsymB⟩, hlowB⟩
    let Mr : Fin m → Fin m → ℝ := fun i j => (matGet M i.val j.val : ℝ)
    let Vr : Fin m → Fin m → ℝ := fun i j => (matGet V i.val j.val : ℝ)
    have hMrow_len : ∀ l < m, (M.getD l []).length = m := fun l hl => by
      have hmem : M[l]'(by omega) ∈ M := List.getElem_mem _
      have hget : M.getD l [] = M[l]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l < M.length)]
      rw [hget]; exact hMrows _ hmem
    have hVrow_len : ∀ l < m, (V.getD l []).length = m := fun l hl => by
      have hmem : V[l]'(by omega) ∈ V := List.getElem_mem _
      have hget : V.getD l [] = V[l]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l < V.length)]
      rw [hget]; exact hVrows _ hmem
    have hMsym : ∀ i j : Fin m, Mr i j = Mr j i := fun i j => by
      dsimp only [Mr]
      exact_mod_cast (intEq_iff _ _).mp (hsymB i.val i.isLt j.val j.isLt)
    have hVdiag : ∀ i : Fin m, 0 < Vr i i := fun i => by
      dsimp only [Vr]
      exact_mod_cast (intBlt_iff _ _).mp (hlowB i.val i.isLt).1
    have hVlow : ∀ i j : Fin m, i < j → Vr i j = 0 := fun i j hij => by
      dsimp only [Vr]
      have h := (hlowB i.val i.isLt).2 j.val j.isLt
      have hlt : Nat.blt i.val j.val = true := Nat.blt_eq.mpr hij
      rw [hlt] at h
      exact_mod_cast (intIsZero_iff _).mp h
    have hB_dot : ∀ i j : Fin m,
        let rowVi := V.getD i.val []
        let rowVM := M.map (fun rowM => dotListI rowVi rowM)
        (dotListI rowVM (V.getD j.val []) : ℝ) =
          ∑ k : Fin m, ∑ l : Fin m, Vr i k * Mr k l * Vr j l := by
      intro i j rowVi rowVM
      have hVM_len : rowVM.length = m := by simp [rowVM, hMlen]
      rw [dotListI_eq_sum_range m rowVM (V.getD j.val []) hVM_len (hVrow_len j.val j.isLt)]
      rw [← Fin.sum_univ_eq_sum_range]
      have hVM_el : ∀ l : Fin m, (rowVM.getD l.val 0 : ℝ) = ∑ k : Fin m, Vr i k * Mr k l := by
        intro l
        have hget : rowVM.getD l.val 0 = dotListI rowVi (M.getD l.val []) := by
          simp [rowVM, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : l.val < M.length)]
        rw [hget, dotListI_eq_sum_range m rowVi (M.getD l.val []) (hVrow_len i.val i.isLt) (hMrow_len l.val l.isLt)]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsym_kl : (matGet M l.val k.val : ℝ) = Mr k l := (hMsym l k).symm ▸ rfl
        change Vr i k * (matGet M l.val k.val : ℝ) = Vr i k * Mr k l
        rw [hsym_kl]
      have hsum_l : (∑ l : Fin m, (rowVM.getD l.val 0 : ℝ) * ((V.getD j.val []).getD l.val 0 : ℝ)) =
          ∑ l : Fin m, (∑ k : Fin m, Vr i k * Mr k l) * Vr j l :=
        Finset.sum_congr rfl fun l _ => by rw [hVM_el l]; rfl
      rw [hsum_l]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    refine quadForm_nonneg_of_diagDom Mr Vr hMsym hVlow hVdiag ?_ x
    intro i
    have hrow := checkDiagDomRows_sound M V V 0 hchk i.val (by omega)
    simp only [Nat.zero_add] at hrow
    let rowVi := V.getD i.val []
    let rowVM := M.map (fun rowM => dotListI rowVi rowM)
    rw [checkDiagDomRowOff_eq rowVM i.val V 0 0, Int.cast_zero, zero_add, hVlen] at hrow
    rw [← Fin.sum_univ_eq_sum_range] at hrow
    rw [hB_dot i i] at hrow
    refine le_trans ?_ hrow
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Nat.zero_add]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp only [hji, hne, ↓reduceIte]
      exact congrArg abs (hB_dot i j).symm
  · simp at hchk

/-! ## Section 5: Gram-Matrix Expansion, Sum-of-Squares Blocks, and 1D Restrictions -/

/-- Exact degree-`≤ 6` monomial basis `S₁^a S₂^b T^c` (`a + 2b + 2c ≤ 6`, length `30`). -/
def bmons6 : List Exp3 :=
  (List.range 7).flatMap fun wt =>
    (List.range (wt / 2 + 1)).flatMap fun c =>
      (List.range ((wt - 2 * c) / 2 + 1)).map fun b =>
        ⟨wt - 2 * b - 2 * c, b, c⟩

/-- Expand a symmetric Gram matrix `M` over `bmons` into canonical `Poly3I`. -/
def gramToPoly3 (bmons : List Exp3) (M : List (List Int)) : Poly3I :=
  let m := bmons.length
  let terms := (List.range m).flatMap fun i =>
    let ei := bmons.getD i ⟨0, 0, 0⟩
    (List.range m).map fun j =>
      (exp3Add ei (bmons.getD j ⟨0, 0, 0⟩), matGet M i j)
  poly3FromTerms terms

private theorem poly3EvalR_append (p q : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (p ++ q) s1 s2 t = poly3EvalR p s1 s2 t + poly3EvalR q s1 s2 t := by
  induction p with
  | nil => simp [poly3EvalR]
  | cons a p' ih =>
    rcases a with ⟨e, c⟩
    simp only [List.cons_append, poly3EvalR, ih]; ring

private theorem poly3EvalR_flatMap {α : Type*} (l : List α) (f : α → Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (l.flatMap f) s1 s2 t = (l.map fun x => poly3EvalR (f x) s1 s2 t).sum := by
  induction l with
  | nil => simp [poly3EvalR]
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, poly3EvalR_append, ih]

theorem poly3EvalR_gramToPoly3 (bmons : List Exp3) (M : List (List Int)) (s1 s2 t : ℝ) :
    poly3EvalR (gramToPoly3 bmons M) s1 s2 t =
      ∑ i : Fin bmons.length, ∑ j : Fin bmons.length,
        (matGet M i.val j.val : ℝ) *
          evalExp3 (bmons.getD i.val ⟨0, 0, 0⟩) s1 s2 t *
          evalExp3 (bmons.getD j.val ⟨0, 0, 0⟩) s1 s2 t := by
  unfold gramToPoly3
  rw [poly3EvalR_fromTerms, poly3EvalR_flatMap, sum_list_range_eq_finset, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ (l : List Nat),
      poly3EvalR (l.map fun j => (exp3Add (bmons.getD i.val ⟨0, 0, 0⟩) (bmons.getD j ⟨0, 0, 0⟩), matGet M i.val j)) s1 s2 t =
        (l.map fun j => (matGet M i.val j : ℝ) *
          evalExp3 (bmons.getD i.val ⟨0, 0, 0⟩) s1 s2 t *
          evalExp3 (bmons.getD j ⟨0, 0, 0⟩) s1 s2 t).sum := by
    intro l
    induction l with
    | nil => simp [poly3EvalR]
    | cons j rest ih =>
      simp only [List.map_cons, List.sum_cons, poly3EvalR, evalExp3_add, ih]; ring
  rw [hinner, sum_list_range_eq_finset, ← Fin.sum_univ_eq_sum_range]

/-- Direct sum-of-squares polynomial `∑_{h ∈ hs} h²` (guaranteed `≥ 0` everywhere). -/
def sumSqPoly3 (hs : List Poly3I) : Poly3I :=
  hs.foldl (fun acc h => poly3Add acc (poly3Mul h h)) []

private theorem poly3EvalR_sumSqPoly3_foldl (hs : List Poly3I) (acc : Poly3I) (s1 s2 t : ℝ)
    (hacc : 0 ≤ poly3EvalR acc s1 s2 t) :
    0 ≤ poly3EvalR (hs.foldl (fun a h => poly3Add a (poly3Mul h h)) acc) s1 s2 t := by
  induction hs generalizing acc with
  | nil => exact hacc
  | cons h rest ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    rw [poly3EvalR_add, poly3EvalR_mul]
    exact add_nonneg hacc (mul_self_nonneg _)

theorem poly3EvalR_sumSqPoly3_nonneg (hs : List Poly3I) (s1 s2 t : ℝ) :
    0 ≤ poly3EvalR (sumSqPoly3 hs) s1 s2 t :=
  poly3EvalR_sumSqPoly3_foldl hs [] s1 s2 t (by simp [poly3EvalR])

/-! ### Section 5b: 12-Bit Sparse Binary Trie (`Poly3T`) for Fast Kernel SOS Verification -/

inductive IntTrie where
  | zero
  | leaf (v : Int)
  | node (l r : IntTrie)

def IntTrie.mkNode : IntTrie → IntTrie → IntTrie
  | .zero, .zero => .zero
  | l, r => .node l r

def IntTrie.wf : Nat → IntTrie → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => l.wf d ∧ r.wf d

def evalCode (code : Nat) (s1 s2 t : ℝ) : ℝ :=
  s1 ^ (code % 16) * s2 ^ ((code / 16) % 16) * t ^ (code / 256)

theorem evalCode_exp3 (e : Exp3) (ha : e.a < 16) (hb : e.b < 16) (s1 s2 t : ℝ) :
    evalCode (e.a + 16 * e.b + 256 * e.c) s1 s2 t = evalExp3 e s1 s2 t := by
  unfold evalCode evalExp3
  have h1 : (e.a + 16 * e.b + 256 * e.c) % 16 = e.a := by omega
  have h2 : ((e.a + 16 * e.b + 256 * e.c) / 16) % 16 = e.b := by omega
  have h3 : (e.a + 16 * e.b + 256 * e.c) / 256 = e.c := by omega
  rw [h1, h2, h3]

def IntTrie.evalR (s1 s2 t : ℝ) : Nat → Nat → IntTrie → ℝ
  | _, _, .zero => 0
  | _, code, .leaf v => (v : ℝ) * evalCode code s1 s2 t
  | step, code, .node l r =>
      l.evalR s1 s2 t (2 * step) code + r.evalR s1 s2 t (2 * step) (code + step)

theorem IntTrie.evalR_mkNode (s1 s2 t : ℝ) (step code : Nat) (l r : IntTrie) :
    (IntTrie.mkNode l r).evalR s1 s2 t step code =
      l.evalR s1 s2 t (2 * step) code + r.evalR s1 s2 t (2 * step) (code + step) := by
  cases l <;> cases r <;> simp [IntTrie.mkNode, IntTrie.evalR]

theorem IntTrie.wf_mkNode {d : Nat} {l r : IntTrie} (hl : l.wf d) (hr : r.wf d) :
    (IntTrie.mkNode l r).wf (d + 1) := by
  cases l <;> cases r <;> simp_all [IntTrie.mkNode, IntTrie.wf]

def IntTrie.addAt : Nat → Nat → Int → IntTrie → IntTrie
  | 0, _, v, .zero => if intIsZero v then .zero else .leaf v
  | 0, _, v, .leaf u => let s := u + v; if intIsZero s then .zero else .leaf s
  | 0, _, _, tr => tr
  | d + 1, k, v, .zero =>
      if intIsZero v then .zero
      else if Nat.beq (k % 2) 0 then .mkNode (IntTrie.addAt d (k / 2) v .zero) .zero
      else .mkNode .zero (IntTrie.addAt d (k / 2) v .zero)
  | d + 1, k, v, .node l r =>
      if Nat.beq (k % 2) 0 then .mkNode (IntTrie.addAt d (k / 2) v l) r
      else .mkNode l (IntTrie.addAt d (k / 2) v r)
  | _ + 1, _, _, tr => tr

theorem IntTrie.wf_zero : ∀ d, IntTrie.zero.wf d
  | 0 => trivial
  | _ + 1 => trivial

theorem IntTrie.wf_addAt : ∀ (d k : Nat) (v : Int) (tr : IntTrie), tr.wf d → (IntTrie.addAt d k v tr).wf d
  | 0, _, v, .zero, _ => by unfold IntTrie.addAt; split_ifs <;> trivial
  | 0, _, v, .leaf u, _ => by unfold IntTrie.addAt; dsimp only; split_ifs <;> trivial
  | 0, _, _, .node _ _, h => h.elim
  | d + 1, k, v, .zero, _ => by
      unfold IntTrie.addAt
      split_ifs
      · trivial
      · exact IntTrie.wf_mkNode (IntTrie.wf_addAt d (k / 2) v .zero (IntTrie.wf_zero d)) (IntTrie.wf_zero d)
      · exact IntTrie.wf_mkNode (IntTrie.wf_zero d) (IntTrie.wf_addAt d (k / 2) v .zero (IntTrie.wf_zero d))
  | d + 1, k, v, .node l r, ⟨hl, hr⟩ => by
      unfold IntTrie.addAt
      split_ifs
      · exact IntTrie.wf_mkNode (IntTrie.wf_addAt d (k / 2) v l hl) hr
      · exact IntTrie.wf_mkNode hl (IntTrie.wf_addAt d (k / 2) v r hr)
  | _ + 1, _, _, .leaf _, h => h.elim

theorem IntTrie.evalR_addAt (s1 s2 t : ℝ) :
    ∀ (d step code k : Nat) (v : Int) (tr : IntTrie), tr.wf d → k < 2 ^ d →
      (IntTrie.addAt d k v tr).evalR s1 s2 t step code =
        tr.evalR s1 s2 t step code + (v : ℝ) * evalCode (code + step * k) s1 s2 t
  | 0, step, code, k, v, .zero, _, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simp only [mul_zero, add_zero, IntTrie.addAt, IntTrie.evalR, zero_add]
      split_ifs with hv
      · have hv0 : v = 0 := (intIsZero_iff v).mp hv; subst hv0; simp [IntTrie.evalR]
      · simp [IntTrie.evalR]
  | 0, step, code, k, v, .leaf u, _, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simp only [mul_zero, add_zero, IntTrie.addAt, IntTrie.evalR]
      split_ifs with hs
      · have hs0 : u + v = 0 := (intIsZero_iff _).mp hs
        have hR : (u : ℝ) + (v : ℝ) = 0 := by exact_mod_cast hs0
        simp only [IntTrie.evalR]; linear_combination -evalCode code s1 s2 t * hR
      · simp only [IntTrie.evalR, Int.cast_add]; ring
  | 0, _, _, _, _, .node _ _, h, _ => h.elim
  | d + 1, step, code, k, v, .zero, _, hk => by
      unfold IntTrie.addAt
      split_ifs with hv hmod
      · have hv0 : v = 0 := (intIsZero_iff v).mp hv; subst hv0; simp [IntTrie.evalR]
      · have hev : k % 2 = 0 := Nat.beq_eq.mp hmod
        have hk2 : k / 2 < 2 ^ d := by omega
        have hcode : code + 2 * step * (k / 2) = code + step * k := by
          have : 2 * (k / 2) = k := by omega
          calc code + 2 * step * (k / 2) = code + step * (2 * (k / 2)) := by ring
            _ = code + step * k := by rw [this]
        rw [IntTrie.evalR_mkNode, IntTrie.evalR_addAt s1 s2 t d (2 * step) code (k / 2) v .zero (IntTrie.wf_zero d) hk2, hcode]
        simp [IntTrie.evalR]
      · have hodd : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h => hmod (Nat.beq_eq.mpr h)
          omega
        have hk2 : k / 2 < 2 ^ d := by omega
        have hcode : code + step + 2 * step * (k / 2) = code + step * k := by
          have : 2 * (k / 2) + 1 = k := by omega
          calc code + step + 2 * step * (k / 2) = code + step * (2 * (k / 2) + 1) := by ring
            _ = code + step * k := by rw [this]
        rw [IntTrie.evalR_mkNode, IntTrie.evalR_addAt s1 s2 t d (2 * step) (code + step) (k / 2) v .zero (IntTrie.wf_zero d) hk2, hcode]
        simp [IntTrie.evalR]
  | d + 1, step, code, k, v, .node l r, ⟨hl, hr⟩, hk => by
      unfold IntTrie.addAt
      split_ifs with hmod
      · have hev : k % 2 = 0 := Nat.beq_eq.mp hmod
        have hk2 : k / 2 < 2 ^ d := by omega
        have hcode : code + 2 * step * (k / 2) = code + step * k := by
          have : 2 * (k / 2) = k := by omega
          calc code + 2 * step * (k / 2) = code + step * (2 * (k / 2)) := by ring
            _ = code + step * k := by rw [this]
        rw [IntTrie.evalR_mkNode, IntTrie.evalR_addAt s1 s2 t d (2 * step) code (k / 2) v l hl hk2, hcode, IntTrie.evalR]
        ring
      · have hodd : k % 2 = 1 := by
          have hne : k % 2 ≠ 0 := fun h => hmod (Nat.beq_eq.mpr h)
          omega
        have hk2 : k / 2 < 2 ^ d := by omega
        have hcode : code + step + 2 * step * (k / 2) = code + step * k := by
          have : 2 * (k / 2) + 1 = k := by omega
          calc code + step + 2 * step * (k / 2) = code + step * (2 * (k / 2) + 1) := by ring
            _ = code + step * k := by rw [this]
        rw [IntTrie.evalR_mkNode, IntTrie.evalR_addAt s1 s2 t d (2 * step) (code + step) (k / 2) v r hr hk2, hcode, IntTrie.evalR]
        ring
  | _ + 1, _, _, _, _, .leaf _, h, _ => h.elim

def IntTrie.merge : IntTrie → IntTrie → IntTrie
  | .zero, t2 => t2
  | t1, .zero => t1
  | .leaf u, .leaf v => let s := u + v; if intIsZero s then .zero else .leaf s
  | .node l1 r1, .node l2 r2 => .mkNode (IntTrie.merge l1 l2) (IntTrie.merge r1 r2)
  | t1, _ => t1

theorem IntTrie.wf_merge : ∀ (d : Nat) (t1 t2 : IntTrie), t1.wf d → t2.wf d → (IntTrie.merge t1 t2).wf d
  | _, .zero, _, _, h2 => h2
  | _, .leaf _, .zero, h1, _ => h1
  | _, .node _ _, .zero, h1, _ => h1
  | 0, .leaf u, .leaf v, _, _ => by unfold IntTrie.merge; dsimp only; split_ifs <;> trivial
  | _ + 1, .leaf _, .leaf _, h1, _ => h1.elim
  | 0, .node _ _, .node _ _, h1, _ => h1.elim
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
      IntTrie.wf_mkNode (IntTrie.wf_merge d l1 l2 hl1 hl2) (IntTrie.wf_merge d r1 r2 hr1 hr2)
  | 0, .leaf _, .node _ _, _, h2 => h2.elim
  | _ + 1, .leaf _, .node _ _, h1, _ => h1.elim
  | 0, .node _ _, .leaf _, h1, _ => h1.elim
  | _ + 1, .node _ _, .leaf _, _, h2 => h2.elim

theorem IntTrie.evalR_merge (s1 s2 t : ℝ) :
    ∀ (d step code : Nat) (t1 t2 : IntTrie), t1.wf d → t2.wf d →
      (IntTrie.merge t1 t2).evalR s1 s2 t step code =
        t1.evalR s1 s2 t step code + t2.evalR s1 s2 t step code
  | _, _, _, .zero, _, _, _ => by simp [IntTrie.merge, IntTrie.evalR]
  | _, _, _, .leaf _, .zero, _, _ => by simp [IntTrie.merge, IntTrie.evalR]
  | _, _, _, .node _ _, .zero, _, _ => by simp [IntTrie.merge, IntTrie.evalR]
  | 0, step, code, .leaf u, .leaf v, _, _ => by
      unfold IntTrie.merge; dsimp only
      split_ifs with hs
      · have hs0 : u + v = 0 := (intIsZero_iff _).mp hs
        have hR : (u : ℝ) + (v : ℝ) = 0 := by exact_mod_cast hs0
        simp only [IntTrie.evalR]; linear_combination -evalCode code s1 s2 t * hR
      · simp only [IntTrie.evalR, Int.cast_add]; ring
  | _ + 1, _, _, .leaf _, .leaf _, h1, _ => h1.elim
  | 0, _, _, .node _ _, .node _ _, h1, _ => h1.elim
  | d + 1, step, code, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
      unfold IntTrie.merge
      rw [IntTrie.evalR_mkNode, IntTrie.evalR_merge s1 s2 t d (2 * step) code l1 l2 hl1 hl2,
          IntTrie.evalR_merge s1 s2 t d (2 * step) (code + step) r1 r2 hr1 hr2,
          IntTrie.evalR, IntTrie.evalR]
      ring
  | 0, _, _, .leaf _, .node _ _, _, h2 => h2.elim
  | _ + 1, _, _, .leaf _, .node _ _, h1, _ => h1.elim
  | 0, _, _, .node _ _, .leaf _, h1, _ => h1.elim
  | _ + 1, _, _, .node _ _, .leaf _, _, h2 => h2.elim

def IntTrie.eq : IntTrie → IntTrie → Bool
  | .zero, .zero => true
  | .leaf u, .leaf v => intEq u v
  | .node l1 r1, .node l2 r2 => IntTrie.eq l1 l2 && IntTrie.eq r1 r2
  | _, _ => false

theorem IntTrie.eq_sound : ∀ (t1 t2 : IntTrie), IntTrie.eq t1 t2 = true → t1 = t2
  | .zero, .zero, _ => rfl
  | .leaf u, .leaf v, h => congrArg IntTrie.leaf ((intEq_iff u v).mp h)
  | .node l1 r1, .node l2 r2, h => by
      simp only [IntTrie.eq, Bool.and_eq_true] at h
      rw [IntTrie.eq_sound l1 l2 h.1, IntTrie.eq_sound r1 r2 h.2]
  | .zero, .leaf _, h => by simp [IntTrie.eq] at h
  | .zero, .node _ _, h => by simp [IntTrie.eq] at h
  | .leaf _, .zero, h => by simp [IntTrie.eq] at h
  | .leaf _, .node _ _, h => by simp [IntTrie.eq] at h
  | .node _ _, .zero, h => by simp [IntTrie.eq] at h
  | .node _ _, .leaf _, h => by simp [IntTrie.eq] at h

/-- Hybrid 12-bit Sparse Trie + overflow `Poly3I` (zero overflow on all `deg ≤ 15` certs, unconditional soundness!). -/
structure Poly3T where
  tr : IntTrie
  extra : Poly3I

def poly3TZero : Poly3T := ⟨.zero, []⟩
def Poly3T.wf (p : Poly3T) : Prop := p.tr.wf 12
def poly3TEvalR (p : Poly3T) (s1 s2 t : ℝ) : ℝ :=
  p.tr.evalR s1 s2 t 1 0 + poly3EvalR p.extra s1 s2 t

def poly3TAddExp (e : Exp3) (v : Int) (p : Poly3T) : Poly3T :=
  if intIsZero v then p
  else if Nat.blt e.a 16 && Nat.blt e.b 16 && Nat.blt e.c 16 then
    ⟨IntTrie.addAt 12 (e.a + 16 * e.b + 256 * e.c) v p.tr, p.extra⟩
  else
    ⟨p.tr, poly3Add p.extra [(e, v)]⟩

theorem poly3TAddExp_wf (e : Exp3) (v : Int) (p : Poly3T) (hp : p.wf) :
    (poly3TAddExp e v p).wf := by
  unfold poly3TAddExp Poly3T.wf at *
  split_ifs
  · exact hp
  · exact IntTrie.wf_addAt 12 _ v p.tr hp
  · exact hp

theorem poly3TEvalR_addExp (e : Exp3) (v : Int) (p : Poly3T) (hp : p.wf) (s1 s2 t : ℝ) :
    poly3TEvalR (poly3TAddExp e v p) s1 s2 t = poly3TEvalR p s1 s2 t + (v : ℝ) * evalExp3 e s1 s2 t := by
  unfold poly3TAddExp
  split_ifs with hv hlt
  · have hv0 : v = 0 := (intIsZero_iff v).mp hv; subst hv0; simp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hlt
    rcases hlt with ⟨⟨ha, hb⟩, hc⟩
    unfold poly3TEvalR
    have hk : e.a + 16 * e.b + 256 * e.c < 2 ^ 12 := by omega
    rw [IntTrie.evalR_addAt s1 s2 t 12 1 0 _ v p.tr hp hk, one_mul, zero_add, evalCode_exp3 e ha hb]
    ring
  · unfold poly3TEvalR
    rw [poly3EvalR_add, poly3EvalR, poly3EvalR]; ring

def poly3TMerge (p q : Poly3T) : Poly3T :=
  ⟨IntTrie.merge p.tr q.tr, poly3Add p.extra q.extra⟩

theorem poly3TMerge_wf {p q : Poly3T} (hp : p.wf) (hq : q.wf) : (poly3TMerge p q).wf :=
  IntTrie.wf_merge 12 p.tr q.tr hp hq

theorem poly3TEvalR_merge {p q : Poly3T} (hp : p.wf) (hq : q.wf) (s1 s2 t : ℝ) :
    poly3TEvalR (poly3TMerge p q) s1 s2 t = poly3TEvalR p s1 s2 t + poly3TEvalR q s1 s2 t := by
  unfold poly3TEvalR poly3TMerge
  rw [IntTrie.evalR_merge s1 s2 t 12 1 0 p.tr q.tr hp hq, poly3EvalR_add]; ring

def poly3TEq (p q : Poly3T) : Bool :=
  IntTrie.eq p.tr q.tr && poly3Eq p.extra q.extra

theorem poly3TEq_sound {p q : Poly3T} (h : poly3TEq p q = true) : p = q := by
  rcases p with ⟨pt, pe⟩
  rcases q with ⟨qt, qe⟩
  simp only [poly3TEq, Bool.and_eq_true] at h
  rw [IntTrie.eq_sound pt qt h.1, (poly3Eq_iff pe qe).mp h.2]

def poly3TFromPoly (p : Poly3I) : Poly3T :=
  p.foldl (fun acc ec => poly3TAddExp ec.1 ec.2 acc) poly3TZero

private theorem poly3TFromPoly_foldl (p : Poly3I) (acc : Poly3T) (hacc : acc.wf) (s1 s2 t : ℝ) :
    (p.foldl (fun a ec => poly3TAddExp ec.1 ec.2 a) acc).wf ∧
    poly3TEvalR (p.foldl (fun a ec => poly3TAddExp ec.1 ec.2 a) acc) s1 s2 t =
      poly3TEvalR acc s1 s2 t + poly3EvalR p s1 s2 t := by
  induction p generalizing acc with
  | nil => exact ⟨hacc, by simp [poly3EvalR]⟩
  | cons x rest ih =>
    rcases x with ⟨e, c⟩
    simp only [List.foldl_cons]
    have h1 := ih (poly3TAddExp e c acc) (poly3TAddExp_wf e c acc hacc)
    refine ⟨h1.1, ?_⟩
    rw [h1.2, poly3TEvalR_addExp e c acc hacc, poly3EvalR]; ring

theorem poly3TFromPoly_wf (p : Poly3I) : (poly3TFromPoly p).wf :=
  (poly3TFromPoly_foldl p poly3TZero trivial 0 0 0).1

theorem poly3TEvalR_fromPoly (p : Poly3I) (s1 s2 t : ℝ) :
    poly3TEvalR (poly3TFromPoly p) s1 s2 t = poly3EvalR p s1 s2 t := by
  have h := (poly3TFromPoly_foldl p poly3TZero trivial s1 s2 t).2
  simpa [poly3TFromPoly, poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR] using h

/-- Multiply a sparse `Poly3I` weight `w` by a `Poly3T` accumulator via leaf traversal. -/
def IntTrie.mulPolyAux (w : Poly3I) : Nat → Nat → IntTrie → Poly3T → Poly3T
  | _, _, .zero, acc => acc
  | _, code, .leaf v, acc =>
      let e : Exp3 := ⟨code % 16, (code / 16) % 16, code / 256⟩
      w.foldl (fun a ec => poly3TAddExp (exp3Add e ec.1) (v * ec.2) a) acc
  | step, code, .node l r, acc =>
      IntTrie.mulPolyAux w (2 * step) (code + step) r (IntTrie.mulPolyAux w (2 * step) code l acc)

private theorem foldl_mulPoly_leaf (w : Poly3I) (e : Exp3) (v : Int) (acc : Poly3T) (hacc : acc.wf) (s1 s2 t : ℝ) :
    (w.foldl (fun a ec => poly3TAddExp (exp3Add e ec.1) (v * ec.2) a) acc).wf ∧
    poly3TEvalR (w.foldl (fun a ec => poly3TAddExp (exp3Add e ec.1) (v * ec.2) a) acc) s1 s2 t =
      poly3TEvalR acc s1 s2 t + (v : ℝ) * evalExp3 e s1 s2 t * poly3EvalR w s1 s2 t := by
  induction w generalizing acc with
  | nil => exact ⟨hacc, by simp [poly3EvalR]⟩
  | cons x rest ih =>
    rcases x with ⟨ew, cw⟩
    simp only [List.foldl_cons]
    have h1 := ih (poly3TAddExp (exp3Add e ew) (v * cw) acc) (poly3TAddExp_wf _ _ acc hacc)
    refine ⟨h1.1, ?_⟩
    rw [h1.2, poly3TEvalR_addExp _ _ acc hacc, evalExp3_add, poly3EvalR, Int.cast_mul]; ring

private theorem IntTrie.mulPolyAux_props (w : Poly3I) (s1 s2 t : ℝ) :
    ∀ (step code : Nat) (tr : IntTrie) (acc : Poly3T), acc.wf →
      (IntTrie.mulPolyAux w step code tr acc).wf ∧
      poly3TEvalR (IntTrie.mulPolyAux w step code tr acc) s1 s2 t =
        poly3TEvalR acc s1 s2 t + tr.evalR s1 s2 t step code * poly3EvalR w s1 s2 t
  | _, _, .zero, acc, hacc => ⟨hacc, by simp [IntTrie.mulPolyAux, IntTrie.evalR]⟩
  | _, code, .leaf v, acc, hacc => by
      unfold IntTrie.mulPolyAux
      have h := foldl_mulPoly_leaf w ⟨code % 16, (code / 16) % 16, code / 256⟩ v acc hacc s1 s2 t
      refine ⟨h.1, ?_⟩
      simpa only [IntTrie.evalR, evalExp3, evalCode] using h.2
  | step, code, .node l r, acc, hacc => by
      unfold IntTrie.mulPolyAux
      have hl := IntTrie.mulPolyAux_props w s1 s2 t (2 * step) code l acc hacc
      have hr := IntTrie.mulPolyAux_props w s1 s2 t (2 * step) (code + step) r _ hl.1
      refine ⟨hr.1, ?_⟩
      rw [hr.2, hl.2, IntTrie.evalR]; ring

def poly3TMulPoly (w : Poly3I) (p : Poly3T) : Poly3T :=
  let acc1 := IntTrie.mulPolyAux w 1 0 p.tr poly3TZero
  poly3TMerge acc1 (poly3TFromPoly (poly3Mul w p.extra))

theorem poly3TMulPoly_wf (w : Poly3I) (p : Poly3T) : (poly3TMulPoly w p).wf :=
  poly3TMerge_wf (IntTrie.mulPolyAux_props w 0 0 0 1 0 p.tr poly3TZero trivial).1 (poly3TFromPoly_wf _)

theorem poly3TEvalR_mulPoly (w : Poly3I) (p : Poly3T) (s1 s2 t : ℝ) :
    poly3TEvalR (poly3TMulPoly w p) s1 s2 t = poly3EvalR w s1 s2 t * poly3TEvalR p s1 s2 t := by
  unfold poly3TMulPoly
  have h1 := IntTrie.mulPolyAux_props w s1 s2 t 1 0 p.tr poly3TZero trivial
  rw [poly3TEvalR_merge h1.1 (poly3TFromPoly_wf _), h1.2, poly3TEvalR_fromPoly, poly3EvalR_mul]
  simp only [poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR, zero_add]; ring

/-- Half-triangle `O(L²/2 * 12)` trie squaring `acc + h²`. -/
def poly3TAddSq : Poly3I → Poly3T → Poly3T
  | [], acc => acc
  | (e₁, c₁) :: rest, acc =>
      let acc1 := poly3TAddExp (exp3Add e₁ e₁) (c₁ * c₁) acc
      let acc2 := rest.foldl (fun a ec => poly3TAddExp (exp3Add e₁ ec.1) (2 * c₁ * ec.2) a) acc1
      poly3TAddSq rest acc2

private theorem foldl_cross_sq (e₁ : Exp3) (c₁ : Int) (rest : Poly3I) (acc : Poly3T) (hacc : acc.wf) (s1 s2 t : ℝ) :
    (rest.foldl (fun a ec => poly3TAddExp (exp3Add e₁ ec.1) (2 * c₁ * ec.2) a) acc).wf ∧
    poly3TEvalR (rest.foldl (fun a ec => poly3TAddExp (exp3Add e₁ ec.1) (2 * c₁ * ec.2) a) acc) s1 s2 t =
      poly3TEvalR acc s1 s2 t + 2 * (c₁ : ℝ) * evalExp3 e₁ s1 s2 t * poly3EvalR rest s1 s2 t := by
  induction rest generalizing acc with
  | nil => exact ⟨hacc, by simp [poly3EvalR]⟩
  | cons x xs ih =>
    rcases x with ⟨e₂, c₂⟩
    simp only [List.foldl_cons]
    have h1 := ih (poly3TAddExp (exp3Add e₁ e₂) (2 * c₁ * c₂) acc) (poly3TAddExp_wf _ _ acc hacc)
    refine ⟨h1.1, ?_⟩
    rw [h1.2, poly3TEvalR_addExp _ _ acc hacc, evalExp3_add, poly3EvalR]
    push_cast; ring

theorem poly3TAddSq_props (h : Poly3I) (acc : Poly3T) (hacc : acc.wf) (s1 s2 t : ℝ) :
    (poly3TAddSq h acc).wf ∧
    poly3TEvalR (poly3TAddSq h acc) s1 s2 t = poly3TEvalR acc s1 s2 t + (poly3EvalR h s1 s2 t) ^ 2 := by
  induction h generalizing acc with
  | nil => exact ⟨hacc, by simp [poly3TAddSq, poly3EvalR]⟩
  | cons x rest ih =>
    rcases x with ⟨e₁, c₁⟩
    unfold poly3TAddSq
    have h1wf : (poly3TAddExp (exp3Add e₁ e₁) (c₁ * c₁) acc).wf := poly3TAddExp_wf _ _ acc hacc
    have h2 := foldl_cross_sq e₁ c₁ rest _ h1wf s1 s2 t
    have h3 := ih _ h2.1
    refine ⟨h3.1, ?_⟩
    rw [h3.2, h2.2, poly3TEvalR_addExp _ _ acc hacc, evalExp3_add, poly3EvalR, Int.cast_mul]; ring

def sumSqTrie (hs : List Poly3I) : Poly3T :=
  hs.foldl (fun acc h => poly3TAddSq h acc) poly3TZero

private theorem sumSqTrie_foldl (hs : List Poly3I) (acc : Poly3T) (hacc : acc.wf) (s1 s2 t : ℝ)
    (hnn : 0 ≤ poly3TEvalR acc s1 s2 t) :
    (hs.foldl (fun a h => poly3TAddSq h a) acc).wf ∧
    0 ≤ poly3TEvalR (hs.foldl (fun a h => poly3TAddSq h a) acc) s1 s2 t := by
  induction hs generalizing acc with
  | nil => exact ⟨hacc, hnn⟩
  | cons h rest ih =>
    simp only [List.foldl_cons]
    have h1 := poly3TAddSq_props h acc hacc s1 s2 t
    exact ih _ h1.1 (by rw [h1.2]; exact add_nonneg hnn (sq_nonneg _))

theorem sumSqTrie_wf (hs : List Poly3I) : (sumSqTrie hs).wf :=
  (sumSqTrie_foldl hs poly3TZero trivial 0 0 0 (by simp [poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR])).1

theorem poly3TEvalR_sumSqTrie_nonneg (hs : List Poly3I) (s1 s2 t : ℝ) :
    0 ≤ poly3TEvalR (sumSqTrie hs) s1 s2 t :=
  (sumSqTrie_foldl hs poly3TZero trivial s1 s2 t
    (by simp [poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR])).2

/-- Half-triangle `O(m²/2 * 12)` trie Gram-matrix expansion (unconditionally equal to full `∑_{i,j} M_ij x_i x_j`!). -/
def gramToTrie (bmons : List Exp3) (M : List (List Int)) : Poly3T :=
  let m := bmons.length
  (List.range m).foldl (fun acc i =>
    let ei := bmons.getD i ⟨0, 0, 0⟩
    let rowI := M.getD i []
    let acc1 := poly3TAddExp (exp3Add ei ei) (rowI.getD i 0) acc
    (List.range (m - 1 - i)).foldl (fun a off =>
      let j := i + 1 + off
      let c := rowI.getD j 0 + (M.getD j []).getD i 0
      poly3TAddExp (exp3Add ei (bmons.getD j ⟨0, 0, 0⟩)) c a) acc1) poly3TZero

private theorem gramToTrie_inner (bmons : List Exp3) (M : List (List Int)) (i : Nat) (s1 s2 t : ℝ) :
    ∀ (l : List Nat) (acc : Poly3T), acc.wf →
      (l.foldl (fun a off =>
        let j := i + 1 + off
        let c := (M.getD i []).getD j 0 + (M.getD j []).getD i 0
        poly3TAddExp (exp3Add (bmons.getD i ⟨0, 0, 0⟩) (bmons.getD j ⟨0, 0, 0⟩)) c a) acc).wf ∧
      poly3TEvalR (l.foldl (fun a off =>
        let j := i + 1 + off
        let c := (M.getD i []).getD j 0 + (M.getD j []).getD i 0
        poly3TAddExp (exp3Add (bmons.getD i ⟨0, 0, 0⟩) (bmons.getD j ⟨0, 0, 0⟩)) c a) acc) s1 s2 t =
        poly3TEvalR acc s1 s2 t +
          (l.map fun off =>
            let j := i + 1 + off
            (((M.getD i []).getD j 0 : ℝ) + ((M.getD j []).getD i 0 : ℝ)) *
              evalExp3 (bmons.getD i ⟨0, 0, 0⟩) s1 s2 t *
              evalExp3 (bmons.getD j ⟨0, 0, 0⟩) s1 s2 t).sum
  | [], acc, hacc => ⟨hacc, by simp⟩
  | off :: rest, acc, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      let e := exp3Add (bmons.getD i ⟨0, 0, 0⟩) (bmons.getD (i + 1 + off) ⟨0, 0, 0⟩)
      let v := (M.getD i []).getD (i + 1 + off) 0 + (M.getD (i + 1 + off) []).getD i 0
      have h1 := gramToTrie_inner bmons M i s1 s2 t rest (poly3TAddExp e v acc) (poly3TAddExp_wf e v acc hacc)
      refine ⟨h1.1, ?_⟩
      rw [h1.2, poly3TEvalR_addExp e v acc hacc, evalExp3_add, Int.cast_add]; ring

theorem gramToTrie_props (bmons : List Exp3) (M : List (List Int)) (s1 s2 t : ℝ) :
    (gramToTrie bmons M).wf ∧
    poly3TEvalR (gramToTrie bmons M) s1 s2 t =
      ∑ i : Fin bmons.length, ∑ j : Fin bmons.length,
        (matGet M i.val j.val : ℝ) *
          evalExp3 (bmons.getD i.val ⟨0, 0, 0⟩) s1 s2 t *
          evalExp3 (bmons.getD j.val ⟨0, 0, 0⟩) s1 s2 t := by
  let m := bmons.length
  let x : Nat → ℝ := fun k => evalExp3 (bmons.getD k ⟨0, 0, 0⟩) s1 s2 t
  have houter : ∀ (l : List Nat) (acc : Poly3T), acc.wf →
      (l.foldl (fun a i =>
        let ei := bmons.getD i ⟨0, 0, 0⟩
        let rowI := M.getD i []
        let acc1 := poly3TAddExp (exp3Add ei ei) (rowI.getD i 0) a
        (List.range (m - 1 - i)).foldl (fun a2 off =>
          let j := i + 1 + off
          let c := rowI.getD j 0 + (M.getD j []).getD i 0
          poly3TAddExp (exp3Add ei (bmons.getD j ⟨0, 0, 0⟩)) c a2) acc1) acc).wf ∧
      poly3TEvalR (l.foldl (fun a i =>
        let ei := bmons.getD i ⟨0, 0, 0⟩
        let rowI := M.getD i []
        let acc1 := poly3TAddExp (exp3Add ei ei) (rowI.getD i 0) a
        (List.range (m - 1 - i)).foldl (fun a2 off =>
          let j := i + 1 + off
          let c := rowI.getD j 0 + (M.getD j []).getD i 0
          poly3TAddExp (exp3Add ei (bmons.getD j ⟨0, 0, 0⟩)) c a2) acc1) acc) s1 s2 t =
      poly3TEvalR acc s1 s2 t +
        (l.map fun i =>
          (matGet M i i : ℝ) * x i * x i +
          ∑ off ∈ Finset.range (m - 1 - i),
            ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off)).sum := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨hacc, by simp⟩
    | cons i rest ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1wf : (poly3TAddExp (exp3Add (bmons.getD i ⟨0, 0, 0⟩) (bmons.getD i ⟨0, 0, 0⟩))
          ((M.getD i []).getD i 0) acc).wf := poly3TAddExp_wf _ _ acc hacc
      have hin := gramToTrie_inner bmons M i s1 s2 t (List.range (m - 1 - i)) _ h1wf
      have hnext := ih _ hin.1
      refine ⟨hnext.1, ?_⟩
      rw [hnext.2, hin.2, poly3TEvalR_addExp _ _ acc hacc, evalExp3_add, sum_list_range_eq_finset]
      unfold matGet x; ring
  have h0 := houter (List.range m) poly3TZero trivial
  refine ⟨h0.1, ?_⟩
  change poly3TEvalR (gramToTrie bmons M) s1 s2 t = ∑ i : Fin m, ∑ j : Fin m, (matGet M i.val j.val : ℝ) * x i.val * x j.val
  unfold gramToTrie
  rw [h0.2]
  simp only [poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR, zero_add, sum_list_range_eq_finset]
  have hfull : (∑ i : Fin m, ∑ j : Fin m, (matGet M i.val j.val : ℝ) * x i.val * x j.val) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (matGet M i j : ℝ) * x i * x j :=
    (Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin m, (matGet M i j.val : ℝ) * x i * x j.val) m).trans
      (Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => (matGet M i j : ℝ) * x i * x j) m)
  rw [hfull]
  have hsplit : ∀ (k : Nat),
      (∑ i ∈ Finset.range k, ((matGet M i i : ℝ) * x i * x i +
        ∑ off ∈ Finset.range (k - 1 - i),
          ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off))) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (matGet M i j : ℝ) * x i * x j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hlast : k + 1 - 1 - k = 0 := by omega
      rw [hlast, Finset.range_zero, Finset.sum_empty, add_zero]
      have hstep : ∀ i ∈ Finset.range k,
          (∑ off ∈ Finset.range (k + 1 - 1 - i),
            ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off)) =
          (∑ off ∈ Finset.range (k - 1 - i),
            ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off)) +
          ((matGet M i k : ℝ) * x i * x k + (matGet M k i : ℝ) * x k * x i) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hlen : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
        rw [hlen, Finset.sum_range_succ, show i + 1 + (k - 1 - i) = k by omega]
        ring
      have hL : (∑ i ∈ Finset.range k, ((matGet M i i : ℝ) * x i * x i +
            ∑ off ∈ Finset.range (k + 1 - 1 - i),
              ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off))) =
          (∑ i ∈ Finset.range k, ((matGet M i i : ℝ) * x i * x i +
            ∑ off ∈ Finset.range (k - 1 - i),
              ((matGet M i (i + 1 + off) : ℝ) + (matGet M (i + 1 + off) i : ℝ)) * x i * x (i + 1 + off))) +
          ∑ i ∈ Finset.range k, ((matGet M i k : ℝ) * x i * x k + (matGet M k i : ℝ) * x k * x i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => by rw [hstep i hi]; ring
      rw [hL, ih]
      have hR1 : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k + 1), (matGet M i j : ℝ) * x i * x j) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (matGet M i j : ℝ) * x i * x j) +
          ∑ i ∈ Finset.range k, (matGet M i k : ℝ) * x i * x k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_range_succ _ k
      rw [hR1, Finset.sum_range_succ (fun j => (matGet M k j : ℝ) * x k * x j) k, Finset.sum_add_distrib]
      ring
  exact hsplit m

/-- Univariate diagonal restriction `P(2u, u², u²)` as `List Int` (low-to-high). -/
def poly3ToDiag1D (p : Poly3I) : List Int :=
  p.foldl (fun acc ec =>
    let deg := ec.1.a + 2 * ec.1.b + 2 * ec.1.c
    let c : Int := ec.2 * ((2 ^ ec.1.a : Nat) : Int)
    polyAddI acc (List.replicate deg 0 ++ [c])) []

/-- Univariate axis restriction `P(u, 0, 0)` as `List Int` (low-to-high). -/
def poly3ToAxis1D (p : Poly3I) : List Int :=
  p.foldl (fun acc ec =>
    if ec.1.b == 0 && ec.1.c == 0 then
      polyAddI acc (List.replicate ec.1.a 0 ++ [ec.2])
    else acc) []

private theorem polyEvalR_replicate_singleton (k : Nat) (c : Int) (u : ℝ) :
    polyEvalR (List.replicate k 0 ++ [c]) u = (c : ℝ) * u ^ k := by
  induction k with
  | zero => simp [polyEvalR]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, polyEvalR, Int.cast_zero, zero_add, ih, pow_succ']
    ring

theorem polyEvalR_poly3ToDiag1D (p : Poly3I) (u : ℝ) :
    polyEvalR (poly3ToDiag1D p) u = poly3EvalR p (2 * u) (u ^ 2) (u ^ 2) := by
  unfold poly3ToDiag1D
  have hfold : ∀ (l : Poly3I) (acc : List Int),
      polyEvalR (l.foldl (fun acc ec =>
        polyAddI acc (List.replicate (ec.1.a + 2 * ec.1.b + 2 * ec.1.c) 0 ++ [ec.2 * ((2 ^ ec.1.a : Nat) : Int)])) acc) u =
      polyEvalR acc u + poly3EvalR l (2 * u) (u ^ 2) (u ^ 2) := by
    intro l
    induction l with
    | nil => intro acc; simp [poly3EvalR]
    | cons ec rest ih =>
      intro acc
      rcases ec with ⟨⟨a, b, c⟩, v⟩
      simp only [List.foldl_cons, ih, polyEvalR_add, polyEvalR_replicate_singleton, poly3EvalR, evalExp3]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_pow, mul_pow, pow_add, pow_mul]
      ring
  rw [hfold, polyEvalR, zero_add]

theorem polyEvalR_poly3ToAxis1D (p : Poly3I) (u : ℝ) :
    polyEvalR (poly3ToAxis1D p) u = poly3EvalR p u 0 0 := by
  unfold poly3ToAxis1D
  have hfold : ∀ (l : Poly3I) (acc : List Int),
      polyEvalR (l.foldl (fun acc ec =>
        if ec.1.b == 0 && ec.1.c == 0 then polyAddI acc (List.replicate ec.1.a 0 ++ [ec.2]) else acc) acc) u =
      polyEvalR acc u + poly3EvalR l u 0 0 := by
    intro l
    induction l with
    | nil => intro acc; simp [poly3EvalR]
    | cons ec rest ih =>
      intro acc
      rcases ec with ⟨⟨a, b, c⟩, v⟩
      simp only [List.foldl_cons]
      split_ifs with hbc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbc
        rcases hbc with ⟨rfl, rfl⟩
        rw [ih, polyEvalR_add, polyEvalR_replicate_singleton, poly3EvalR, evalExp3]
        simp only [pow_zero, mul_one]; ring
      · have hne : b ≠ 0 ∨ c ≠ 0 := by
          by_contra hall; push Not at hall; rcases hall with ⟨rfl, rfl⟩; exact hbc rfl
        have hz : evalExp3 ⟨a, b, c⟩ u 0 0 = 0 := by
          unfold evalExp3
          rcases hne with hb | hc
          · simp [zero_pow hb]
          · simp [zero_pow hc]
        rw [ih, poly3EvalR, hz]; ring
  rw [hfold, polyEvalR, zero_add]

/-! ## Section 6: Complete Pure-Integer Three-Point Certificate & Master Soundness Theorem -/

/-- One rotated-Laguerre angle group `(p_ang, q_ang)` with its weighted `(a, b, coeff)` terms. -/
structure AngleGroupI where
  pAng : Nat
  qAng : Nat
  terms : List (Nat × Nat × Int)

/-- Pure-integer Cohn–de Laat–Salmon three-point lattice-packing certificate. -/
structure ThreePtCertI where
  d : Nat
  u0Num : Nat
  u0Den : Nat
  prMult : Nat
  duMult : Nat
  groups : List AngleGroupI
  -- 10 auxiliary primal SOS blocks (direct `∑ h²` polynomials)
  s1p1 : List Poly3I
  s2p0 : List Poly3I
  s2p1 : List Poly3I
  s3p1 : List Poly3I
  s4p0 : List Poly3I
  s4p1 : List Poly3I
  s5p0 : List Poly3I
  s5p1 : List Poly3I
  -- 4 auxiliary dual SOS blocks (direct `∑ h²` polynomials)
  s8p1 : List Poly3I
  s9p1 : List Poly3I
  s10p0 : List Poly3I
  s10p1 : List Poly3I
  s11p0 : List Poly3I
  s11p1 : List Poly3I
  -- 4 exact residual Gram matrices + lower-triangular congruence witnesses `V`
  Ms1 : List (List Int)
  Vs1 : List (List Int)
  Ms3 : List (List Int)
  Vs3 : List (List Int)
  Ms8 : List (List Int)
  Vs8 : List (List Int)
  Ms9 : List (List Int)
  Vs9 : List (List Int)
  -- 1D diagonal & axis SOS witnesses (`CohnElkiesCert.SosWitnessI`)
  wDiag : SosWitnessI
  wAxis : SosWitnessI

/-- Build canonical `P` (`dual = false`) or `Q` (`dual = true`) in `ℤ[S₁, S₂, T]` from `groups`. -/
def buildRotLagPoly3 (d : Nat) (dual : Bool) (groups : List AngleGroupI) : Poly3I :=
  groups.foldl (fun acc g =>
    let F2 : Poly2I := g.terms.foldl (fun a2 t =>
      let a := t.1
      let b := t.2.1
      let w := t.2.2
      let sgn : Int := if dual && (a + b) % 2 == 1 then -w else w
      poly2Add a2 (poly2MulTerm 0 0 sgn (symScaledLag2I d a b g.qAng))) []
    poly3Add acc (substAnglePoly2 g.pAng g.qAng F2)) []

/-- Weight polynomials for primal and dual SOS decompositions. -/
def polyPart1 : Poly3I := poly3FromTerms [(⟨2, 0, 0⟩, 1), (⟨0, 1, 0⟩, -4)]
def polyW2 (u0Num u0Den : Nat) : Poly3I :=
  let uN : Int := u0Num; let uD : Int := u0Den
  poly3FromTerms [(⟨0, 1, 0⟩, uD * uD), (⟨1, 0, 0⟩, -(uN * uD)), (⟨0, 0, 0⟩, uN * uN)]
def polyW3 (u0Num u0Den : Nat) : Poly3I :=
  let uN : Int := u0Num; let uD : Int := u0Den
  poly3FromTerms [(⟨1, 0, 0⟩, uD), (⟨0, 0, 0⟩, -(2 * uN))]
def polyW4 : Poly3I := poly3FromTerms [(⟨0, 1, 1⟩, 1), (⟨0, 0, 2⟩, -1)]
def polyW5 (u0Num u0Den : Nat) : Poly3I :=
  let uN : Int := u0Num; let uD : Int := u0Den
  poly3FromTerms [(⟨2, 0, 0⟩, uD * uD), (⟨1, 0, 0⟩, -(2 * uN * uD)), (⟨0, 0, 0⟩, uN * uN), (⟨0, 0, 1⟩, -(4 * uD * uD))]
def polyD9 : Poly3I := [(⟨1, 0, 0⟩, 1)]
def polyD10 : Poly3I := [(⟨0, 1, 0⟩, 1)]

/-- Pure-integer executable 3-point certificate verifier (zero `Rat`, zero `native_decide`). -/
def checkThreePtCertI (c : ThreePtCertI) (gSqNum gDen : Nat) : Bool :=
  let groupsOk := c.groups.all fun g => g.pAng ≤ g.qAng && 0 < g.qAng
  if 0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.prMult && 0 < c.duMult && 0 < gDen && groupsOk then
    let P := buildRotLagPoly3 c.d false c.groups
    let Q := buildRotLagPoly3 c.d true c.groups
    let P0 := poly3EvalZeroI P
    let Q0 := poly3EvalZeroI Q
    if 0 < P0 && 0 < Q0 then
      -- 1. Check 4 DiagDom Gram matrices (30 × 30)
      let m := bmons6.length
      if checkDiagDomI m c.Ms1 c.Vs1 && checkDiagDomI m c.Ms3 c.Vs3 &&
         checkDiagDomI m c.Ms8 c.Vs8 && checkDiagDomI m c.Ms9 c.Vs9 then
        -- 2. Reconstruct primal SOS polynomial via 12-bit Sparse Trie and compare with -prMult * P
        let w2 := polyW2 c.u0Num c.u0Den
        let w3 := polyW3 c.u0Num c.u0Den
        let w5 := polyW5 c.u0Num c.u0Den
        let prLhs := poly3TFromPoly (poly3Scale (-(c.prMult : Int)) P)
        let prRhs :=
          poly3TMerge (gramToTrie bmons6 c.Ms1)
          (poly3TMerge (poly3TMulPoly polyPart1 (sumSqTrie c.s1p1))
          (poly3TMerge (poly3TMulPoly w2 (sumSqTrie c.s2p0))
          (poly3TMerge (poly3TMulPoly (poly3Mul w2 polyPart1) (sumSqTrie c.s2p1))
          (poly3TMerge (poly3TMulPoly w3 (gramToTrie bmons6 c.Ms3))
          (poly3TMerge (poly3TMulPoly (poly3Mul w3 polyPart1) (sumSqTrie c.s3p1))
          (poly3TMerge (poly3TMulPoly polyW4 (sumSqTrie c.s4p0))
          (poly3TMerge (poly3TMulPoly (poly3Mul polyW4 polyPart1) (sumSqTrie c.s4p1))
          (poly3TMerge (poly3TMulPoly w5 (sumSqTrie c.s5p0))
                       (poly3TMulPoly (poly3Mul w5 polyPart1) (sumSqTrie c.s5p1))))))))))
        -- 3. Reconstruct dual SOS polynomial via 12-bit Sparse Trie and compare with duMult * Q
        let duLhs := poly3TFromPoly (poly3Scale (c.duMult : Int) Q)
        let duRhs :=
          poly3TMerge (gramToTrie bmons6 c.Ms8)
          (poly3TMerge (poly3TMulPoly polyPart1 (sumSqTrie c.s8p1))
          (poly3TMerge (poly3TMulPoly polyD9 (gramToTrie bmons6 c.Ms9))
          (poly3TMerge (poly3TMulPoly (poly3Mul polyD9 polyPart1) (sumSqTrie c.s9p1))
          (poly3TMerge (poly3TMulPoly polyD10 (sumSqTrie c.s10p0))
          (poly3TMerge (poly3TMulPoly (poly3Mul polyD10 polyPart1) (sumSqTrie c.s10p1))
          (poly3TMerge (poly3TMulPoly polyW4 (sumSqTrie c.s11p0))
                       (poly3TMulPoly (poly3Mul polyW4 polyPart1) (sumSqTrie c.s11p1))))))))
        -- 4. 1D diagonal & axis SOS witnesses
        let fDiag := polyShiftScaleI (polyScaleI (-1) (poly3ToDiag1D P)) c.u0Num c.u0Den 1
        let fAxis := polyShiftScaleI (polyScaleI (-1) (poly3ToAxis1D P)) c.u0Num c.u0Den 1
        -- 5. Exact origin inequality: (u0 / (2π)) * (P0 / Q0)^(1/d) ≤ gSqNum / gDen
        poly3TEq prLhs prRhs &&
        poly3TEq duLhs duRhs &&
        checkSosI fDiag c.wDiag &&
        checkSosI fAxis c.wAxis &&
        Nat.ble (c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat * gDen ^ c.d)
                (c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat * gSqNum ^ c.d)
      else false
    else false
  else false

/-- Convert `groups : List AngleGroupI` into the corresponding flat `List RotLagTerm` for `ThreePoint`. -/
noncomputable def groupsToRotLagTerms (groups : List AngleGroupI)
    (hgroups : ∀ g ∈ groups, g.pAng ≤ g.qAng ∧ 0 < g.qAng) : List RotLagTerm :=
  groups.attach.flatMap fun ⟨g, hg⟩ =>
    let hpg := (hgroups g hg).1
    let hqg := (hgroups g hg).2
    let c : ℝ := Real.sqrt ((g.pAng : ℝ) / (g.qAng : ℝ))
    let sn : ℝ := Real.sqrt (((g.qAng - g.pAng : Nat) : ℝ) / (g.qAng : ℝ))
    have hqR : (0 : ℝ) < (g.qAng : ℝ) := by exact_mod_cast hqg
    have hcsP : c ^ 2 + sn ^ 2 = 1 := by
      dsimp only [c, sn]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hpg]
      field_simp [hqR.ne']; ring
    have hcsM : c ^ 2 + (-sn) ^ 2 = 1 := by simpa [neg_sq] using hcsP
    g.terms.flatMap fun t =>
      let a := t.1
      let b := t.2.1
      let w := t.2.2
      let fac : ℝ := (w : ℝ) * ((g.qAng : ℝ) ^ (a + b)) *
        ((2 ^ a * a.factorial : Nat) : ℝ) * ((2 ^ b * b.factorial : Nat) : ℝ) / 2
      if a = b then
        [ ⟨a, a, c, sn, hcsP, fac⟩,
          ⟨a, a, c, -sn, hcsM, fac⟩ ]
      else
        [ ⟨a, b, c, sn, hcsP, fac⟩,
          ⟨b, a, c, sn, hcsP, fac⟩,
          ⟨a, b, c, -sn, hcsM, fac⟩,
          ⟨b, a, c, -sn, hcsM, fac⟩ ]

private theorem evalRotLagTerms_eq_map_sum (d : Nat) (dual : Bool) (l : List RotLagTerm)
    (u v d_dot : ℝ) :
    evalRotLagTerms d dual l u v d_dot =
      (l.map fun τ =>
        (if dual then (-1 : ℝ) ^ (τ.a + τ.b) else 1) * τ.coeff *
          laguerrePoly ((d : ℝ) / 2 - 1) τ.a (rotU τ.c τ.s u v d_dot) *
          laguerrePoly ((d : ℝ) / 2 - 1) τ.b (rotV τ.c τ.s u v d_dot)).sum := by
  unfold evalRotLagTerms
  induction l with
  | nil => simp
  | cons τ rest ih =>
    change (∑ i : Fin (rest.length + 1),
      (if dual then (-1 : ℝ) ^ ((τ :: rest)[i.val].a + (τ :: rest)[i.val].b) else 1) * (τ :: rest)[i.val].coeff *
        laguerrePoly ((d : ℝ) / 2 - 1) (τ :: rest)[i.val].a (rotU (τ :: rest)[i.val].c (τ :: rest)[i.val].s u v d_dot) *
        laguerrePoly ((d : ℝ) / 2 - 1) (τ :: rest)[i.val].b (rotV (τ :: rest)[i.val].c (τ :: rest)[i.val].s u v d_dot)) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

private theorem evalRotLagTerms_append (d : Nat) (dual : Bool) (l₁ l₂ : List RotLagTerm)
    (u v d_dot : ℝ) :
    evalRotLagTerms d dual (l₁ ++ l₂) u v d_dot =
      evalRotLagTerms d dual l₁ u v d_dot + evalRotLagTerms d dual l₂ u v d_dot := by
  rw [evalRotLagTerms_eq_map_sum, evalRotLagTerms_eq_map_sum, evalRotLagTerms_eq_map_sum,
      List.map_append, List.sum_append]

private theorem evalRotLagTerms_flatMap {α : Type*} (d : Nat) (dual : Bool)
    (l : List α) (f : α → List RotLagTerm) (u v d_dot : ℝ) :
    evalRotLagTerms d dual (l.flatMap f) u v d_dot =
      (l.map fun x => evalRotLagTerms d dual (f x) u v d_dot).sum := by
  induction l with
  | nil => simp [evalRotLagTerms]
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evalRotLagTerms_append, ih]

private theorem poly3EvalR_buildRotLagPoly3 {d : Nat} (hd : 1 ≤ d) (dual : Bool)
    (groups : List AngleGroupI) (hgroups : ∀ g ∈ groups, g.pAng ≤ g.qAng ∧ 0 < g.qAng)
    (u v d_dot : ℝ) :
    poly3EvalR (buildRotLagPoly3 d dual groups) (u + v) (u * v) (d_dot ^ 2) =
      evalRotLagTerms d dual (groupsToRotLagTerms groups hgroups) u v d_dot := by
  unfold buildRotLagPoly3 groupsToRotLagTerms
  rw [evalRotLagTerms_flatMap]
  -- Prove foldl matches sum over groups.attach
  have houter : ∀ (l : List AngleGroupI) (hl : ∀ g ∈ l, g.pAng ≤ g.qAng ∧ 0 < g.qAng) (acc : Poly3I),
      poly3EvalR (l.foldl (fun acc g =>
        let F2 : Poly2I := g.terms.foldl (fun a2 t =>
          let sgn : Int := if dual && (t.1 + t.2.1) % 2 == 1 then -t.2.2 else t.2.2
          poly2Add a2 (poly2MulTerm 0 0 sgn (symScaledLag2I d t.1 t.2.1 g.qAng))) []
        poly3Add acc (substAnglePoly2 g.pAng g.qAng F2)) acc) (u + v) (u * v) (d_dot ^ 2) =
      poly3EvalR acc (u + v) (u * v) (d_dot ^ 2) +
        (l.attach.map fun ⟨g, hg⟩ =>
          let hpg := (hl g hg).1; let hqg := (hl g hg).2
          let c : ℝ := Real.sqrt ((g.pAng : ℝ) / (g.qAng : ℝ))
          let sn : ℝ := Real.sqrt (((g.qAng - g.pAng : Nat) : ℝ) / (g.qAng : ℝ))
          have hqR : (0 : ℝ) < (g.qAng : ℝ) := by exact_mod_cast hqg
          have hcsP : c ^ 2 + sn ^ 2 = 1 := by
            dsimp only [c, sn]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hpg]
            field_simp [hqR.ne']; ring
          have hcsM : c ^ 2 + (-sn) ^ 2 = 1 := by simpa [neg_sq] using hcsP
          evalRotLagTerms d dual (g.terms.flatMap fun t =>
            let a := t.1; let b := t.2.1; let w := t.2.2
            let fac : ℝ := (w : ℝ) * ((g.qAng : ℝ) ^ (a + b)) *
              ((2 ^ a * a.factorial : Nat) : ℝ) * ((2 ^ b * b.factorial : Nat) : ℝ) / 2
            if a = b then [⟨a, a, c, sn, hcsP, fac⟩, ⟨a, a, c, -sn, hcsM, fac⟩]
            else [⟨a, b, c, sn, hcsP, fac⟩, ⟨b, a, c, sn, hcsP, fac⟩,
                  ⟨a, b, c, -sn, hcsM, fac⟩, ⟨b, a, c, -sn, hcsM, fac⟩]) u v d_dot).sum := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons g rest ih =>
      intro hl acc
      have hpg := (hl g (List.mem_cons_self ..)).1
      have hqg := (hl g (List.mem_cons_self ..)).2
      simp only [List.foldl_cons, List.attach_cons, List.map_cons, List.sum_cons]
      rw [ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) _, poly3EvalR_add,
          poly3EvalR_substAnglePoly2 hpg hqg _ u v d_dot]
      rw [List.map_map]
      -- Match single angle group F2 against evalRotLagTerms!
      let c : ℝ := Real.sqrt ((g.pAng : ℝ) / (g.qAng : ℝ))
      let sn : ℝ := Real.sqrt (((g.qAng - g.pAng : Nat) : ℝ) / (g.qAng : ℝ))
      have hqR : (0 : ℝ) < (g.qAng : ℝ) := by exact_mod_cast hqg
      have hcsP : c ^ 2 + sn ^ 2 = 1 := by
        dsimp only [c, sn]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hpg]
        field_simp [hqR.ne']; ring
      have hcsM : c ^ 2 + (-sn) ^ 2 = 1 := by simpa [neg_sq] using hcsP
      have hgrp :
          (poly2EvalR (g.terms.foldl (fun a2 t =>
              let sgn : Int := if dual && (t.1 + t.2.1) % 2 == 1 then -t.2.2 else t.2.2
              poly2Add a2 (poly2MulTerm 0 0 sgn (symScaledLag2I d t.1 t.2.1 g.qAng))) [])
              ((g.qAng : ℝ) * rotU c sn u v d_dot + (g.qAng : ℝ) * rotV c sn u v d_dot)
              ((g.qAng : ℝ) * rotU c sn u v d_dot * ((g.qAng : ℝ) * rotV c sn u v d_dot)) +
           poly2EvalR (g.terms.foldl (fun a2 t =>
              let sgn : Int := if dual && (t.1 + t.2.1) % 2 == 1 then -t.2.2 else t.2.2
              poly2Add a2 (poly2MulTerm 0 0 sgn (symScaledLag2I d t.1 t.2.1 g.qAng))) [])
              ((g.qAng : ℝ) * rotU c (-sn) u v d_dot + (g.qAng : ℝ) * rotV c (-sn) u v d_dot)
              ((g.qAng : ℝ) * rotU c (-sn) u v d_dot * ((g.qAng : ℝ) * rotV c (-sn) u v d_dot))) / 2 =
          evalRotLagTerms d dual (g.terms.flatMap fun t =>
            let a := t.1; let b := t.2.1; let w := t.2.2
            let fac : ℝ := (w : ℝ) * ((g.qAng : ℝ) ^ (a + b)) *
              ((2 ^ a * a.factorial : Nat) : ℝ) * ((2 ^ b * b.factorial : Nat) : ℝ) / 2
            if a = b then [⟨a, a, c, sn, hcsP, fac⟩, ⟨a, a, c, -sn, hcsM, fac⟩]
            else [⟨a, b, c, sn, hcsP, fac⟩, ⟨b, a, c, sn, hcsP, fac⟩,
                  ⟨a, b, c, -sn, hcsM, fac⟩, ⟨b, a, c, -sn, hcsM, fac⟩]) u v d_dot := by
        rw [evalRotLagTerms_flatMap, foldl_poly2Add_eval, foldl_poly2Add_eval, poly2EvalR, poly2EvalR,
            zero_add, zero_add]
        have hsum_add : ∀ (l : List (Nat × Nat × Int)),
            ((l.map fun t =>
                let sgn : Int := if dual && (t.1 + t.2.1) % 2 == 1 then -t.2.2 else t.2.2
                poly2EvalR (poly2MulTerm 0 0 sgn (symScaledLag2I d t.1 t.2.1 g.qAng))
                  ((g.qAng : ℝ) * rotU c sn u v d_dot + (g.qAng : ℝ) * rotV c sn u v d_dot)
                  ((g.qAng : ℝ) * rotU c sn u v d_dot * ((g.qAng : ℝ) * rotV c sn u v d_dot))).sum +
             (l.map fun t =>
                let sgn : Int := if dual && (t.1 + t.2.1) % 2 == 1 then -t.2.2 else t.2.2
                poly2EvalR (poly2MulTerm 0 0 sgn (symScaledLag2I d t.1 t.2.1 g.qAng))
                  ((g.qAng : ℝ) * rotU c (-sn) u v d_dot + (g.qAng : ℝ) * rotV c (-sn) u v d_dot)
                  ((g.qAng : ℝ) * rotU c (-sn) u v d_dot * ((g.qAng : ℝ) * rotV c (-sn) u v d_dot))).sum) / 2 =
            (l.map fun t =>
              let a := t.1; let b := t.2.1; let w := t.2.2
              let fac : ℝ := (w : ℝ) * ((g.qAng : ℝ) ^ (a + b)) *
                ((2 ^ a * a.factorial : Nat) : ℝ) * ((2 ^ b * b.factorial : Nat) : ℝ) / 2
              evalRotLagTerms d dual (if a = b then [⟨a, a, c, sn, hcsP, fac⟩, ⟨a, a, c, -sn, hcsM, fac⟩]
                else [⟨a, b, c, sn, hcsP, fac⟩, ⟨b, a, c, sn, hcsP, fac⟩,
                      ⟨a, b, c, -sn, hcsM, fac⟩, ⟨b, a, c, -sn, hcsM, fac⟩]) u v d_dot).sum := by
          intro l
          induction l with
          | nil => simp
          | cons t ts iht =>
            rcases t with ⟨a, b, w⟩
            simp only [List.map_cons, List.sum_cons]
            rw [show ∀ x₁ x₂ y₁ y₂ : ℝ, (x₁ + y₁ + (x₂ + y₂)) / 2 = (x₁ + x₂) / 2 + (y₁ + y₂) / 2 by intros; ring]
            rw [iht]
            congr 1
            rw [poly2EvalR_mulTerm, poly2EvalR_mulTerm,
                poly2EvalR_symScaledLag2I hd hqg, poly2EvalR_symScaledLag2I hd hqg]
            have hdivU1 : (g.qAng : ℝ) * rotU c sn u v d_dot / (g.qAng : ℝ) = rotU c sn u v d_dot := by
              field_simp [hqR.ne']
            have hdivV1 : (g.qAng : ℝ) * rotV c sn u v d_dot / (g.qAng : ℝ) = rotV c sn u v d_dot := by
              field_simp [hqR.ne']
            have hdivU2 : (g.qAng : ℝ) * rotU c (-sn) u v d_dot / (g.qAng : ℝ) = rotU c (-sn) u v d_dot := by
              field_simp [hqR.ne']
            have hdivV2 : (g.qAng : ℝ) * rotV c (-sn) u v d_dot / (g.qAng : ℝ) = rotV c (-sn) u v d_dot := by
              field_simp [hqR.ne']
            rw [hdivU1, hdivV1, hdivU2, hdivV2]
            have hsgn : (((if dual && (a + b) % 2 == 1 then -w else w : Int) : ℝ)) =
                (if dual then (-1 : ℝ) ^ (a + b) else 1) * (w : ℝ) := by
              cases dual
              · simp
              · rcases Nat.even_or_odd' (a + b) with ⟨m, hm | hm⟩
                · rw [hm]; simp [pow_mul]
                · rw [hm]; have hmod : (2 * m + 1) % 2 = 1 := by omega
                  simp [hmod, pow_succ, pow_mul]
            rw [hsgn]
            by_cases hab : a = b
            · subst hab
              rw [evalRotLagTerms_eq_map_sum]
              cases dual <;>
                simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  pow_zero, pow_add, mul_one, add_zero] <;> ring
            · rw [evalRotLagTerms_eq_map_sum]
              cases dual <;>
                simp only [hab, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  pow_zero, pow_add, mul_one, add_zero] <;> ring
        exact hsum_add g.terms
      rw [hgrp]
      dsimp only [c, sn, Function.comp_def]
      ring
  rw [houter groups hgroups [], poly3EvalR, zero_add]

private theorem pi_gt_3pt : ((15707963 : ℝ) / 5000000) < Real.pi := by
  have h := Real.pi_gt_d20; linarith

/-- **Master Soundness Theorem for Three-Point Lattice-Packing Certificates**:
Any pure-integer certificate passing `checkThreePtCertI` proves an upper-triangular Hermite
bound `λ₁(R)² ≤ (gSqNum / gDen) * (∏ i, R i i ^ 2)^(1/d)` strictly within Lean's kernel. -/
theorem checkThreePtCertI_sound (c : ThreePtCertI) (gSqNum gDen : Nat)
    (hchk : checkThreePtCertI c gSqNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gSqNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkThreePtCertI at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpos
    rcases hpos with ⟨⟨⟨⟨⟨⟨hd, hu0N⟩, hu0D⟩, hprM⟩, hduM⟩, hgD⟩, hgroupsB⟩
    have hgroups : ∀ g ∈ c.groups, g.pAng ≤ g.qAng ∧ 0 < g.qAng := hgroupsB
    set P := buildRotLagPoly3 c.d false c.groups
    set Q := buildRotLagPoly3 c.d true c.groups
    set P0 := poly3EvalZeroI P
    set Q0 := poly3EvalZeroI Q
    split at hchk
    · rename_i hPQ0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0
      rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
      split at hchk
      · rename_i hdd
        simp only [Bool.and_eq_true, Nat.ble_eq] at hdd hchk
        rcases hdd with ⟨⟨⟨hdd1, hdd3⟩, hdd8⟩, hdd9⟩
        rcases hchk with ⟨⟨⟨⟨hprEqB, hduEqB⟩, hdiagChk⟩, haxisChk⟩, hboundNat⟩
        have hprEq := poly3TEq_sound hprEqB
        have hduEq := poly3TEq_sound hduEqB
        let terms := groupsToRotLagTerms c.groups hgroups
        let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
        have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
        have hu0D_pos : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0D
        have hprM_pos : (0 : ℝ) < (c.prMult : ℝ) := by exact_mod_cast hprM
        have hduM_pos : (0 : ℝ) < (c.duMult : ℝ) := by exact_mod_cast hduM
        have hP_eval : ∀ u v d_dot : ℝ,
            evalRotLagTerms c.d false terms u v d_dot = poly3EvalR P (u + v) (u * v) (d_dot ^ 2) :=
          fun u v d_dot => (poly3EvalR_buildRotLagPoly3 hd false c.groups hgroups u v d_dot).symm
        have hQ_eval : ∀ u v d_dot : ℝ,
            evalRotLagTerms c.d true terms u v d_dot = poly3EvalR Q (u + v) (u * v) (d_dot ^ 2) :=
          fun u v d_dot => (poly3EvalR_buildRotLagPoly3 hd true c.groups hgroups u v d_dot).symm
        have hP0_eq : evalRotLagTerms c.d false terms 0 0 0 = (P0 : ℝ) := by
          rw [hP_eval]; simpa [P0] using poly3EvalR_zero P
        have hQ0_eq : evalRotLagTerms c.d true terms 0 0 0 = (Q0 : ℝ) := by
          rw [hQ_eval]; simpa [Q0] using poly3EvalR_zero Q
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        -- Helper: 1D axis nonpositivity
        have hAxis : ∀ u : ℝ, u0 ≤ u → poly3EvalR P u 0 0 ≤ 0 := by
          intro u hu
          let y : ℝ := u - u0
          have hy_nn : 0 ≤ y := by linarith
          have hsos := checkSosI_sound _ c.wAxis haxisChk y hy_nn
          rw [polyEvalR_shiftScaleI _ c.u0Num c.u0Den 1 hu0D y, polyEvalR_scale, polyEvalR_poly3ToAxis1D] at hsos
          have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (1 : Nat) * y) / (c.u0Den : ℝ) = u := by
            dsimp only [y, u0]; push_cast; field_simp [hu0D_pos.ne']; ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToAxis1D P)).length - 1) :=
            pow_pos hu0D_pos _
          have hneg : 0 ≤ -poly3EvalR P u 0 0 := by
            have : 0 ≤ (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToAxis1D P)).length - 1) * (-poly3EvalR P u 0 0) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this hdenPow
          linarith
        -- Helper: 1D diagonal nonpositivity
        have hDiag : ∀ u : ℝ, u0 ≤ u → poly3EvalR P (2 * u) (u ^ 2) (u ^ 2) ≤ 0 := by
          intro u hu
          let y : ℝ := u - u0
          have hy_nn : 0 ≤ y := by linarith
          have hsos := checkSosI_sound _ c.wDiag hdiagChk y hy_nn
          rw [polyEvalR_shiftScaleI _ c.u0Num c.u0Den 1 hu0D y, polyEvalR_scale, polyEvalR_poly3ToDiag1D] at hsos
          have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (1 : Nat) * y) / (c.u0Den : ℝ) = u := by
            dsimp only [y, u0]; push_cast; field_simp [hu0D_pos.ne']; ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToDiag1D P)).length - 1) :=
            pow_pos hu0D_pos _
          have hneg : 0 ≤ -poly3EvalR P (2 * u) (u ^ 2) (u ^ 2) := by
            have : 0 ≤ (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToDiag1D P)).length - 1) * (-poly3EvalR P (2 * u) (u ^ 2) (u ^ 2)) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this hdenPow
          linarith
        -- Weight nonnegativity helpers
        have hpart1_nn : ∀ u v d_dot : ℝ, 0 ≤ poly3EvalR polyPart1 (u + v) (u * v) (d_dot ^ 2) := by
          intro u v d_dot
          simp only [polyPart1, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
          push_cast; nlinarith [sq_nonneg (u - v)]
        have hw4_nn : ∀ u v d_dot : ℝ, d_dot ^ 2 ≤ u * v → 0 ≤ poly3EvalR polyW4 (u + v) (u * v) (d_dot ^ 2) := by
          intro u v d_dot hcs
          simp only [polyW4, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
          push_cast; nlinarith [mul_nonneg (sq_nonneg d_dot) (sub_nonneg.mpr hcs)]
        -- Helper: Gram matrix polynomial nonnegativity from DiagDom
        have hgram_nn : ∀ (M V : List (List Int)), checkDiagDomI bmons6.length M V = true →
            ∀ s1 s2 t : ℝ, 0 ≤ poly3TEvalR (gramToTrie bmons6 M) s1 s2 t := by
          intro M V hddM s1 s2 t
          rw [(gramToTrie_props bmons6 M s1 s2 t).2]
          exact checkDiagDomI_sound bmons6.length M V hddM
            (fun i => evalExp3 (bmons6.getD i.val ⟨0, 0, 0⟩) s1 s2 t)
        -- Primal S_lat nonpositivity
        have hSlat : ∀ u v d_dot : ℝ,
            u0 ≤ u → u0 ≤ v → u0 ≤ u + v + 2 * d_dot → u0 ≤ u + v - 2 * d_dot →
            d_dot ^ 2 ≤ u * v → evalRotLagTerms c.d false terms u v d_dot ≤ 0 := by
          intro u v d_dot hu hv hadd hsub hcs
          rw [hP_eval]
          have heval := congrArg (fun p => poly3TEvalR p (u + v) (u * v) (d_dot ^ 2)) hprEq
          rw [poly3TEvalR_fromPoly, poly3EvalR_scale] at heval
          have hw2_nn : 0 ≤ poly3EvalR (polyW2 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
            simp only [polyW2, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            have h1 : 0 ≤ (c.u0Den : ℝ) * u - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hu; linarith
            have h2 : 0 ≤ (c.u0Den : ℝ) * v - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hv; linarith
            push_cast; nlinarith [mul_nonneg h1 h2]
          have hw3_nn : 0 ≤ poly3EvalR (polyW3 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
            simp only [polyW3, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, add_zero]
            have h1 : 0 ≤ (c.u0Den : ℝ) * u - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hu; linarith
            have h2 : 0 ≤ (c.u0Den : ℝ) * v - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hv; linarith
            push_cast; linarith
          have hw5_nn : 0 ≤ poly3EvalR (polyW5 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
            simp only [polyW5, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            have h1 : 0 ≤ (c.u0Den : ℝ) * (u + v + 2 * d_dot) - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hadd; linarith
            have h2 : 0 ≤ (c.u0Den : ℝ) * (u + v - 2 * d_dot) - (c.u0Num : ℝ) := by
              have := (div_le_iff₀ hu0D_pos).mp hsub; linarith
            push_cast; nlinarith [mul_nonneg h1 h2]
          have hrhs_nn : 0 ≤ (((-(c.prMult : Int) : Int) : ℝ)) * poly3EvalR P (u + v) (u * v) (d_dot ^ 2) := by
            rw [heval]
            have hwf_m1 : (gramToTrie bmons6 c.Ms1).wf := (gramToTrie_props bmons6 c.Ms1 0 0 0).1
            repeat rw [poly3TEvalR_merge (by first | exact hwf_m1 | exact poly3TMulPoly_wf _ _)
              (by repeat first | exact poly3TMulPoly_wf _ _ | apply poly3TMerge_wf)]
            simp only [poly3TEvalR_mulPoly, poly3EvalR_mul]
            have h1 := hgram_nn c.Ms1 c.Vs1 hdd1 (u + v) (u * v) (d_dot ^ 2)
            have h2 := hpart1_nn u v d_dot
            have h3 := poly3TEvalR_sumSqTrie_nonneg c.s1p1 (u + v) (u * v) (d_dot ^ 2)
            have h4 := poly3TEvalR_sumSqTrie_nonneg c.s2p0 (u + v) (u * v) (d_dot ^ 2)
            have h5 := poly3TEvalR_sumSqTrie_nonneg c.s2p1 (u + v) (u * v) (d_dot ^ 2)
            have h6 := hgram_nn c.Ms3 c.Vs3 hdd3 (u + v) (u * v) (d_dot ^ 2)
            have h7 := poly3TEvalR_sumSqTrie_nonneg c.s3p1 (u + v) (u * v) (d_dot ^ 2)
            have h8 := hw4_nn u v d_dot hcs
            have h9 := poly3TEvalR_sumSqTrie_nonneg c.s4p0 (u + v) (u * v) (d_dot ^ 2)
            have h10 := poly3TEvalR_sumSqTrie_nonneg c.s4p1 (u + v) (u * v) (d_dot ^ 2)
            have h11 := poly3TEvalR_sumSqTrie_nonneg c.s5p0 (u + v) (u * v) (d_dot ^ 2)
            have h12 := poly3TEvalR_sumSqTrie_nonneg c.s5p1 (u + v) (u * v) (d_dot ^ 2)
            positivity
          have hneg : 0 ≤ -poly3EvalR P (u + v) (u * v) (d_dot ^ 2) := by
            have : 0 ≤ (c.prMult : ℝ) * (-poly3EvalR P (u + v) (u * v) (d_dot ^ 2)) := by
              push_cast at hrhs_nn; linarith
            exact nonneg_of_mul_nonneg_right this hprM_pos
          linarith
        -- Dual nonnegativity
        have hQ_ge : ∀ u v d_dot : ℝ, 0 ≤ u → 0 ≤ v → d_dot ^ 2 ≤ u * v →
            0 ≤ evalRotLagTerms c.d true terms u v d_dot := by
          intro u v d_dot hu hv hcs
          rw [hQ_eval]
          have heval := congrArg (fun p => poly3TEvalR p (u + v) (u * v) (d_dot ^ 2)) hduEq
          rw [poly3TEvalR_fromPoly, poly3EvalR_scale] at heval
          have hd9_nn : 0 ≤ poly3EvalR polyD9 (u + v) (u * v) (d_dot ^ 2) := by
            simp only [polyD9, poly3EvalR, evalExp3, pow_zero, pow_one, Int.cast_one]; linarith
          have hd10_nn : 0 ≤ poly3EvalR polyD10 (u + v) (u * v) (d_dot ^ 2) := by
            simp only [polyD10, poly3EvalR, evalExp3, pow_zero, pow_one, Int.cast_one]
            have : 0 ≤ u * v := mul_nonneg hu hv
            linarith
          have hrhs_nn : 0 ≤ ((c.duMult : Int) : ℝ) * poly3EvalR Q (u + v) (u * v) (d_dot ^ 2) := by
            rw [heval]
            have hwf_m8 : (gramToTrie bmons6 c.Ms8).wf := (gramToTrie_props bmons6 c.Ms8 0 0 0).1
            repeat rw [poly3TEvalR_merge (by first | exact hwf_m8 | exact poly3TMulPoly_wf _ _)
              (by repeat first | exact poly3TMulPoly_wf _ _ | apply poly3TMerge_wf)]
            simp only [poly3TEvalR_mulPoly, poly3EvalR_mul]
            have h1 := hgram_nn c.Ms8 c.Vs8 hdd8 (u + v) (u * v) (d_dot ^ 2)
            have h2 := hpart1_nn u v d_dot
            have h3 := poly3TEvalR_sumSqTrie_nonneg c.s8p1 (u + v) (u * v) (d_dot ^ 2)
            have h4 := hgram_nn c.Ms9 c.Vs9 hdd9 (u + v) (u * v) (d_dot ^ 2)
            have h5 := poly3TEvalR_sumSqTrie_nonneg c.s9p1 (u + v) (u * v) (d_dot ^ 2)
            have h6 := poly3TEvalR_sumSqTrie_nonneg c.s10p0 (u + v) (u * v) (d_dot ^ 2)
            have h7 := poly3TEvalR_sumSqTrie_nonneg c.s10p1 (u + v) (u * v) (d_dot ^ 2)
            have h8 := hw4_nn u v d_dot hcs
            have h9 := poly3TEvalR_sumSqTrie_nonneg c.s11p0 (u + v) (u * v) (d_dot ^ 2)
            have h10 := poly3TEvalR_sumSqTrie_nonneg c.s11p1 (u + v) (u * v) (d_dot ^ 2)
            positivity
          exact nonneg_of_mul_nonneg_right (by simpa using hrhs_nn) hduM_pos
        -- Invoke master Theorem 1.4!
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := threePoint_upperTriangular hd R hR_upper' hdiag terms hu0_pos
          (by rw [hP0_eq]; exact hP0R)
          (by rw [hQ0_eq]; exact hQ0R)
          (fun u hu => by rw [hP_eval]; simpa using hAxis u hu)
          (fun w hw => by rw [hP_eval]; simpa using hAxis w hw)
          (fun u hu => by rw [hP_eval]; simpa [two_mul, sq] using hDiag u hu)
          (fun u hu => by rw [hP_eval]; simpa [two_mul, sq, neg_sq] using hDiag u hu)
          hSlat hQ_ge
        rw [hP0_eq, hQ0_eq] at hv_le
        -- Convert primalSq to Finset.Ici form
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        -- Certify `(u0 / (2π)) * (P0 / Q0)^(1/d) ≤ gSqNum / gDen` from `hboundNat`
        have hconst_le : (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
            (gSqNum : ℝ) / (gDen : ℝ) := by
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_3pt; linarith
          have hu0_pi_le : u0 / (2 * Real.pi) ≤
              ((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) := by
            dsimp only [u0]
            have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (c.u0Num : ℝ) / (c.u0Den : ℝ))
              (by norm_num : (0 : ℝ) < (31415926 : ℝ) / 5000000) hpi2.le
            refine h1.trans_eq ?_
            field_simp [hu0D_pos.ne']
          have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
            have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
            exact_mod_cast this
          have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
            have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
            exact_mod_cast this
          have hnatR :
              (c.u0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (P0 : ℝ) * (gDen : ℝ) ^ c.d ≤
              (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (Q0 : ℝ) * (gSqNum : ℝ) ^ c.d := by
            have hcast :
                ((c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat * gSqNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hboundNat
            push_cast at hcast
            rw [hP0_toNat, hQ0_toNat] at hcast
            exact hcast
          have hpow_le :
              (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) *
                ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gSqNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
            have hexp : (1 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 1 := by field_simp [hdR]
            rw [hexp, Real.rpow_one, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hQ0R) hden3]
            linarith
          have hstep1 :
              (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
              (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
          have hstep2 :
              (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
                ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
              (gSqNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd)
            linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hchk
    · simp at hchk
  · simp at hchk

#print axioms checkThreePtCertI_sound

/-! ## Section 7: Modular Parallel-Checkable Entry Point (`threePointCert_sound_modular`) -/

def checkThreePtMeta (c : ThreePtCertI) (gSqNum gDen : Nat) : Bool :=
  0 < c.d && 0 < c.u0Num && 0 < c.u0Den && 0 < c.prMult && 0 < c.duMult && 0 < gDen &&
  c.groups.all fun g => g.pAng ≤ g.qAng && 0 < g.qAng

def checkThreePtPrimal (c : ThreePtCertI) (P : Poly3I) : Bool :=
  let w2 := polyW2 c.u0Num c.u0Den
  let w3 := polyW3 c.u0Num c.u0Den
  let w5 := polyW5 c.u0Num c.u0Den
  let prLhs := poly3TFromPoly (poly3Scale (-(c.prMult : Int)) P)
  let prRhs :=
    poly3TMerge (gramToTrie bmons6 c.Ms1)
    (poly3TMerge (poly3TMulPoly polyPart1 (sumSqTrie c.s1p1))
    (poly3TMerge (poly3TMulPoly w2 (sumSqTrie c.s2p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul w2 polyPart1) (sumSqTrie c.s2p1))
    (poly3TMerge (poly3TMulPoly w3 (gramToTrie bmons6 c.Ms3))
    (poly3TMerge (poly3TMulPoly (poly3Mul w3 polyPart1) (sumSqTrie c.s3p1))
    (poly3TMerge (poly3TMulPoly polyW4 (sumSqTrie c.s4p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul polyW4 polyPart1) (sumSqTrie c.s4p1))
    (poly3TMerge (poly3TMulPoly w5 (sumSqTrie c.s5p0))
                 (poly3TMulPoly (poly3Mul w5 polyPart1) (sumSqTrie c.s5p1))))))))))
  poly3TEq prLhs prRhs

def checkThreePtDual (c : ThreePtCertI) (Q : Poly3I) : Bool :=
  let duLhs := poly3TFromPoly (poly3Scale (c.duMult : Int) Q)
  let duRhs :=
    poly3TMerge (gramToTrie bmons6 c.Ms8)
    (poly3TMerge (poly3TMulPoly polyPart1 (sumSqTrie c.s8p1))
    (poly3TMerge (poly3TMulPoly polyD9 (gramToTrie bmons6 c.Ms9))
    (poly3TMerge (poly3TMulPoly (poly3Mul polyD9 polyPart1) (sumSqTrie c.s9p1))
    (poly3TMerge (poly3TMulPoly polyD10 (sumSqTrie c.s10p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul polyD10 polyPart1) (sumSqTrie c.s10p1))
    (poly3TMerge (poly3TMulPoly polyW4 (sumSqTrie c.s11p0))
                 (poly3TMulPoly (poly3Mul polyW4 polyPart1) (sumSqTrie c.s11p1))))))))
  poly3TEq duLhs duRhs

def checkThreePt1D (c : ThreePtCertI) (P Q : Poly3I) (gSqNum gDen : Nat) : Bool :=
  let P0 := poly3EvalZeroI P
  let Q0 := poly3EvalZeroI Q
  if 0 < P0 && 0 < Q0 then
    let fDiag := polyShiftScaleI (polyScaleI (-1) (poly3ToDiag1D P)) c.u0Num c.u0Den 1
    let fAxis := polyShiftScaleI (polyScaleI (-1) (poly3ToAxis1D P)) c.u0Num c.u0Den 1
    checkSosI fDiag c.wDiag &&
    checkSosI fAxis c.wAxis &&
    Nat.ble (c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat * gDen ^ c.d)
            (c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat * gSqNum ^ c.d)
  else false

/-- Modular parallel-verifiable soundness theorem (avoids zeta-recomputing `P`/`Q` and uses fast `O(m³)` `checkDiagDomFastI`). -/
theorem threePointCert_sound_modular (c : ThreePtCertI) (P Q : Poly3I) (gSqNum gDen : Nat)
    (hmeta : checkThreePtMeta c gSqNum gDen = true)
    (hP_eq : poly3Eq (buildRotLagPoly3 c.d false c.groups) P = true)
    (hQ_eq : poly3Eq (buildRotLagPoly3 c.d true c.groups) Q = true)
    (hdd1 : checkDiagDomFastI bmons6.length c.Ms1 c.Vs1 = true)
    (hdd3 : checkDiagDomFastI bmons6.length c.Ms3 c.Vs3 = true)
    (hdd8 : checkDiagDomFastI bmons6.length c.Ms8 c.Vs8 = true)
    (hdd9 : checkDiagDomFastI bmons6.length c.Ms9 c.Vs9 = true)
    (hpr : checkThreePtPrimal c P = true)
    (hdu : checkThreePtDual c Q = true)
    (h1d : checkThreePt1D c P Q gSqNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gSqNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkThreePtMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨hd, hu0N⟩, hu0D⟩, hprM⟩, hduM⟩, hgD⟩, hgroupsB⟩
  have hgroups : ∀ g ∈ c.groups, g.pAng ≤ g.qAng ∧ 0 < g.qAng := hgroupsB
  have hP_def : buildRotLagPoly3 c.d false c.groups = P := (poly3Eq_iff _ _).mp hP_eq
  have hQ_def : buildRotLagPoly3 c.d true c.groups = Q := (poly3Eq_iff _ _).mp hQ_eq
  unfold checkThreePtPrimal at hpr
  unfold checkThreePtDual at hdu
  have hprEq := poly3TEq_sound hpr
  have hduEq := poly3TEq_sound hdu
  unfold checkThreePt1D at h1d
  dsimp only at h1d
  set P0 := poly3EvalZeroI P
  set Q0 := poly3EvalZeroI Q
  split at h1d
  · rename_i hPQ0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0
    rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1d
    rcases h1d with ⟨⟨hdiagChk, haxisChk⟩, hboundNat⟩
    let terms := groupsToRotLagTerms c.groups hgroups
    let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
    have hu0_pos : 0 < u0 := div_pos (by exact_mod_cast hu0N) (by exact_mod_cast hu0D)
    have hu0D_pos : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0D
    have hprM_pos : (0 : ℝ) < (c.prMult : ℝ) := by exact_mod_cast hprM
    have hduM_pos : (0 : ℝ) < (c.duMult : ℝ) := by exact_mod_cast hduM
    have hP_eval : ∀ u v d_dot : ℝ,
        evalRotLagTerms c.d false terms u v d_dot = poly3EvalR P (u + v) (u * v) (d_dot ^ 2) :=
      fun u v d_dot => by rw [← hP_def]; exact (poly3EvalR_buildRotLagPoly3 hd false c.groups hgroups u v d_dot).symm
    have hQ_eval : ∀ u v d_dot : ℝ,
        evalRotLagTerms c.d true terms u v d_dot = poly3EvalR Q (u + v) (u * v) (d_dot ^ 2) :=
      fun u v d_dot => by rw [← hQ_def]; exact (poly3EvalR_buildRotLagPoly3 hd true c.groups hgroups u v d_dot).symm
    have hP0_eq : evalRotLagTerms c.d false terms 0 0 0 = (P0 : ℝ) := by
      rw [hP_eval]; simpa [P0] using poly3EvalR_zero P
    have hQ0_eq : evalRotLagTerms c.d true terms 0 0 0 = (Q0 : ℝ) := by
      rw [hQ_eval]; simpa [Q0] using poly3EvalR_zero Q
    have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
    have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
    have hAxis : ∀ u : ℝ, u0 ≤ u → poly3EvalR P u 0 0 ≤ 0 := by
      intro u hu
      let y : ℝ := u - u0
      have hy_nn : 0 ≤ y := by linarith
      have hsos := checkSosI_sound _ c.wAxis haxisChk y hy_nn
      rw [polyEvalR_shiftScaleI _ c.u0Num c.u0Den 1 hu0D y, polyEvalR_scale, polyEvalR_poly3ToAxis1D] at hsos
      have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (1 : Nat) * y) / (c.u0Den : ℝ) = u := by
        dsimp only [y, u0]; push_cast; field_simp [hu0D_pos.ne']; ring
      rw [hu_eq] at hsos
      have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToAxis1D P)).length - 1) :=
        pow_pos hu0D_pos _
      have hneg : 0 ≤ -poly3EvalR P u 0 0 := by
        have : 0 ≤ (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToAxis1D P)).length - 1) * (-poly3EvalR P u 0 0) := by
          simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
        exact nonneg_of_mul_nonneg_right this hdenPow
      linarith
    have hDiag : ∀ u : ℝ, u0 ≤ u → poly3EvalR P (2 * u) (u ^ 2) (u ^ 2) ≤ 0 := by
      intro u hu
      let y : ℝ := u - u0
      have hy_nn : 0 ≤ y := by linarith
      have hsos := checkSosI_sound _ c.wDiag hdiagChk y hy_nn
      rw [polyEvalR_shiftScaleI _ c.u0Num c.u0Den 1 hu0D y, polyEvalR_scale, polyEvalR_poly3ToDiag1D] at hsos
      have hu_eq : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (1 : Nat) * y) / (c.u0Den : ℝ) = u := by
        dsimp only [y, u0]; push_cast; field_simp [hu0D_pos.ne']; ring
      rw [hu_eq] at hsos
      have hdenPow : (0 : ℝ) < (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToDiag1D P)).length - 1) :=
        pow_pos hu0D_pos _
      have hneg : 0 ≤ -poly3EvalR P (2 * u) (u ^ 2) (u ^ 2) := by
        have : 0 ≤ (c.u0Den : ℝ) ^ ((polyScaleI (-1) (poly3ToDiag1D P)).length - 1) * (-poly3EvalR P (2 * u) (u ^ 2) (u ^ 2)) := by
          simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
        exact nonneg_of_mul_nonneg_right this hdenPow
      linarith
    have hpart1_nn : ∀ u v d_dot : ℝ, 0 ≤ poly3EvalR polyPart1 (u + v) (u * v) (d_dot ^ 2) := by
      intro u v d_dot
      simp only [polyPart1, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
      push_cast; nlinarith [sq_nonneg (u - v)]
    have hw4_nn : ∀ u v d_dot : ℝ, d_dot ^ 2 ≤ u * v → 0 ≤ poly3EvalR polyW4 (u + v) (u * v) (d_dot ^ 2) := by
      intro u v d_dot hcs
      simp only [polyW4, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
      push_cast; nlinarith [mul_nonneg (sq_nonneg d_dot) (sub_nonneg.mpr hcs)]
    have hgram_nn : ∀ (M V : List (List Int)), checkDiagDomFastI bmons6.length M V = true →
        ∀ s1 s2 t : ℝ, 0 ≤ poly3TEvalR (gramToTrie bmons6 M) s1 s2 t := by
      intro M V hddM s1 s2 t
      rw [(gramToTrie_props bmons6 M s1 s2 t).2]
      exact checkDiagDomFastI_sound bmons6.length M V hddM
        (fun i => evalExp3 (bmons6.getD i.val ⟨0, 0, 0⟩) s1 s2 t)
    have hSlat : ∀ u v d_dot : ℝ,
        u0 ≤ u → u0 ≤ v → u0 ≤ u + v + 2 * d_dot → u0 ≤ u + v - 2 * d_dot →
        d_dot ^ 2 ≤ u * v → evalRotLagTerms c.d false terms u v d_dot ≤ 0 := by
      intro u v d_dot hu hv hadd hsub hcs
      rw [hP_eval]
      have heval := congrArg (fun p => poly3TEvalR p (u + v) (u * v) (d_dot ^ 2)) hprEq
      rw [poly3TEvalR_fromPoly, poly3EvalR_scale] at heval
      have hw2_nn : 0 ≤ poly3EvalR (polyW2 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
        simp only [polyW2, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
        have h1 : 0 ≤ (c.u0Den : ℝ) * u - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hu; linarith
        have h2 : 0 ≤ (c.u0Den : ℝ) * v - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hv; linarith
        push_cast; nlinarith [mul_nonneg h1 h2]
      have hw3_nn : 0 ≤ poly3EvalR (polyW3 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
        simp only [polyW3, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
        have h1 : 0 ≤ (c.u0Den : ℝ) * u - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hu; linarith
        have h2 : 0 ≤ (c.u0Den : ℝ) * v - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hv; linarith
        push_cast; linarith
      have hw5_nn : 0 ≤ poly3EvalR (polyW5 c.u0Num c.u0Den) (u + v) (u * v) (d_dot ^ 2) := by
        simp only [polyW5, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
        have h1 : 0 ≤ (c.u0Den : ℝ) * (u + v + 2 * d_dot) - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hadd; linarith
        have h2 : 0 ≤ (c.u0Den : ℝ) * (u + v - 2 * d_dot) - (c.u0Num : ℝ) := by have := (div_le_iff₀ hu0D_pos).mp hsub; linarith
        push_cast; nlinarith [mul_nonneg h1 h2]
      have hrhs_nn : 0 ≤ (((-(c.prMult : Int) : Int) : ℝ)) * poly3EvalR P (u + v) (u * v) (d_dot ^ 2) := by
        rw [heval]
        have hwf_m1 : (gramToTrie bmons6 c.Ms1).wf := (gramToTrie_props bmons6 c.Ms1 0 0 0).1
        repeat rw [poly3TEvalR_merge (by first | exact hwf_m1 | exact poly3TMulPoly_wf _ _)
          (by repeat first | exact poly3TMulPoly_wf _ _ | apply poly3TMerge_wf)]
        simp only [poly3TEvalR_mulPoly, poly3EvalR_mul]
        have h1 := hgram_nn c.Ms1 c.Vs1 hdd1 (u + v) (u * v) (d_dot ^ 2)
        have h2 := hpart1_nn u v d_dot
        have h3 := poly3TEvalR_sumSqTrie_nonneg c.s1p1 (u + v) (u * v) (d_dot ^ 2)
        have h4 := poly3TEvalR_sumSqTrie_nonneg c.s2p0 (u + v) (u * v) (d_dot ^ 2)
        have h5 := poly3TEvalR_sumSqTrie_nonneg c.s2p1 (u + v) (u * v) (d_dot ^ 2)
        have h6 := hgram_nn c.Ms3 c.Vs3 hdd3 (u + v) (u * v) (d_dot ^ 2)
        have h7 := poly3TEvalR_sumSqTrie_nonneg c.s3p1 (u + v) (u * v) (d_dot ^ 2)
        have h8 := hw4_nn u v d_dot hcs
        have h9 := poly3TEvalR_sumSqTrie_nonneg c.s4p0 (u + v) (u * v) (d_dot ^ 2)
        have h10 := poly3TEvalR_sumSqTrie_nonneg c.s4p1 (u + v) (u * v) (d_dot ^ 2)
        have h11 := poly3TEvalR_sumSqTrie_nonneg c.s5p0 (u + v) (u * v) (d_dot ^ 2)
        have h12 := poly3TEvalR_sumSqTrie_nonneg c.s5p1 (u + v) (u * v) (d_dot ^ 2)
        positivity
      have hneg : 0 ≤ -poly3EvalR P (u + v) (u * v) (d_dot ^ 2) := by
        have : 0 ≤ (c.prMult : ℝ) * (-poly3EvalR P (u + v) (u * v) (d_dot ^ 2)) := by
          push_cast at hrhs_nn; linarith
        exact nonneg_of_mul_nonneg_right this hprM_pos
      linarith
    have hQ_ge : ∀ u v d_dot : ℝ, 0 ≤ u → 0 ≤ v → d_dot ^ 2 ≤ u * v →
        0 ≤ evalRotLagTerms c.d true terms u v d_dot := by
      intro u v d_dot hu hv hcs
      rw [hQ_eval]
      have heval := congrArg (fun p => poly3TEvalR p (u + v) (u * v) (d_dot ^ 2)) hduEq
      rw [poly3TEvalR_fromPoly, poly3EvalR_scale] at heval
      have hd9_nn : 0 ≤ poly3EvalR polyD9 (u + v) (u * v) (d_dot ^ 2) := by
        simp only [polyD9, poly3EvalR, evalExp3, pow_zero, pow_one, Int.cast_one]; linarith
      have hd10_nn : 0 ≤ poly3EvalR polyD10 (u + v) (u * v) (d_dot ^ 2) := by
        simp only [polyD10, poly3EvalR, evalExp3, pow_zero, pow_one, Int.cast_one]
        have : 0 ≤ u * v := mul_nonneg hu hv; linarith
      have hrhs_nn : 0 ≤ ((c.duMult : Int) : ℝ) * poly3EvalR Q (u + v) (u * v) (d_dot ^ 2) := by
        rw [heval]
        have hwf_m8 : (gramToTrie bmons6 c.Ms8).wf := (gramToTrie_props bmons6 c.Ms8 0 0 0).1
        repeat rw [poly3TEvalR_merge (by first | exact hwf_m8 | exact poly3TMulPoly_wf _ _)
          (by repeat first | exact poly3TMulPoly_wf _ _ | apply poly3TMerge_wf)]
        simp only [poly3TEvalR_mulPoly, poly3EvalR_mul]
        have h1 := hgram_nn c.Ms8 c.Vs8 hdd8 (u + v) (u * v) (d_dot ^ 2)
        have h2 := hpart1_nn u v d_dot
        have h3 := poly3TEvalR_sumSqTrie_nonneg c.s8p1 (u + v) (u * v) (d_dot ^ 2)
        have h4 := hgram_nn c.Ms9 c.Vs9 hdd9 (u + v) (u * v) (d_dot ^ 2)
        have h5 := poly3TEvalR_sumSqTrie_nonneg c.s9p1 (u + v) (u * v) (d_dot ^ 2)
        have h6 := poly3TEvalR_sumSqTrie_nonneg c.s10p0 (u + v) (u * v) (d_dot ^ 2)
        have h7 := poly3TEvalR_sumSqTrie_nonneg c.s10p1 (u + v) (u * v) (d_dot ^ 2)
        have h8 := hw4_nn u v d_dot hcs
        have h9 := poly3TEvalR_sumSqTrie_nonneg c.s11p0 (u + v) (u * v) (d_dot ^ 2)
        have h10 := poly3TEvalR_sumSqTrie_nonneg c.s11p1 (u + v) (u * v) (d_dot ^ 2)
        positivity
      exact nonneg_of_mul_nonneg_right (by simpa using hrhs_nn) hduM_pos
    have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
    obtain ⟨v, hv_ne, hv_le⟩ := threePoint_upperTriangular hd R hR_upper' hdiag terms hu0_pos
      (by rw [hP0_eq]; exact hP0R) (by rw [hQ0_eq]; exact hQ0R)
      (fun u hu => by rw [hP_eval]; simpa using hAxis u hu)
      (fun w hw => by rw [hP_eval]; simpa using hAxis w hw)
      (fun u hu => by rw [hP_eval]; simpa [two_mul, sq] using hDiag u hu)
      (fun u hu => by rw [hP_eval]; simpa [two_mul, sq, neg_sq] using hDiag u hu)
      hSlat hQ_ge
    rw [hP0_eq, hQ0_eq] at hv_le
    have hprimal_eq : primalSq R v 0 =
        ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
      unfold primalSq
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; simp only [Pi.zero_apply, add_zero]
      exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
        have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
        rw [hR_upper' i j hij, zero_mul]).symm
    have hconst_le : (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
        (gSqNum : ℝ) / (gDen : ℝ) := by
      have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_3pt; linarith
      have hu0_pi_le : u0 / (2 * Real.pi) ≤
          ((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) := by
        dsimp only [u0]
        have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (c.u0Num : ℝ) / (c.u0Den : ℝ))
          (by norm_num : (0 : ℝ) < (31415926 : ℝ) / 5000000) hpi2.le
        refine h1.trans_eq ?_; field_simp [hu0D_pos.ne']
      have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
        have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le; exact_mod_cast this
      have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
        have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le; exact_mod_cast this
      have hnatR :
          (c.u0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (P0 : ℝ) * (gDen : ℝ) ^ c.d ≤
          (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (Q0 : ℝ) * (gSqNum : ℝ) ^ c.d := by
        have hcast :
            ((c.u0Num ^ c.d * 5000000 ^ c.d * P0.toNat * gDen ^ c.d : Nat) : ℝ) ≤
            ((c.u0Den ^ c.d * 31415926 ^ c.d * Q0.toNat * gSqNum ^ c.d : Nat) : ℝ) := by
          exact_mod_cast hboundNat
        push_cast at hcast; rw [hP0_toNat, hQ0_toNat] at hcast; exact hcast
      have hpow_le :
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ))) ^ c.d ≤
          ((gSqNum : ℝ) / (gDen : ℝ)) ^ c.d := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
        have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
        have hexp : (1 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 1 := by field_simp [hdR]
        rw [hexp, Real.rpow_one, div_pow, div_pow, mul_pow, mul_pow]
        have hden1 : (0 : ℝ) < (c.u0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
        have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hQ0R) hden3]; linarith
      have hstep1 :
          (u0 / (2 * Real.pi)) * ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) :=
        mul_le_mul_of_nonneg_right hu0_pi_le (by positivity)
      have hstep2 :
          (((c.u0Num : ℝ) * 5000000) / ((c.u0Den : ℝ) * 31415926)) *
            ((P0 : ℝ) / (Q0 : ℝ)) ^ ((1 : ℝ) / (c.d : ℝ)) ≤
          (gSqNum : ℝ) / (gDen : ℝ) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd); linarith
      exact hstep1.trans hstep2
    have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
    refine ⟨v, hv_ne, ?_⟩
    rw [← hprimal_eq]
    exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
  · simp at h1d

#print axioms threePointCert_sound_modular

end HermiteSVP.Bkz.ThreePointCert
