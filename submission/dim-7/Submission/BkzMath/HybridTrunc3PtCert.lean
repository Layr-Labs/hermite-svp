import Submission.BkzMath.HybridTrunc3Pt
import Submission.BkzMath.CohnElkiesCert
import Submission.BkzMath.ThreePointCert
import Submission.BkzMath.ZubrilinaCert

/-!
# Pure-Integer Modular Certificate Verifier for `HybridTrunc3Pt` (`Thm 1.1-Lat + Zubrilina`)

This module implements a pure-`Int`/`Nat` kernel-checkable verifier (zero `Rat`, zero
`native_decide`, strictly kernel `decide`) for `HybridTrunc3Pt.hybridTrunc3Pt_upperTriangular`.

Key algebraic architecture:
1. Centered integer coordinates `x = 2u - 3`, `y = 2v - 3`, `S₁ = x + y`, `S₂ = x y`, `Z = t`.
2. Exact integer Gegenbauer polynomials `G2_ℓ(S₁, S₂, Z)` built via `4 u v = S₂ + 3 S₁ + 9`.
3. Manifestly PSD rank-1 radial factors `aVecs[ℓ]` directly yielding `P₃(S₁, S₂, Z)` and its
   exact 1D integer restrictions `p3_0`, `p3_x0(s)`, `p3_xx(s)`, `p3_xmx(s)`.
4. 9-weight Archimedean Putinar SOS identity `-prMult * P₃ = SOS` in 12-bit sparse binary trie
   `Poly3T`, with exact residual Gram matrix `Ms1` (plus optional `Ms2` at odd `d₃`) certified
   via `ThreePointCert.checkDiagDomFastI`.
5. Degree-4 Taylor bin envelopes `1 ± w + w²/2 ± w³/6 + w⁴/24` and modular parallel-checkable
   entry point `hybridCert_sound_modular` (splitting bin checks across chunks).
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.HybridTrunc3PtCert

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.ThreePointCert
open HermiteSVP.Bkz.Zubrilina
open HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.HybridTrunc3Pt

/-! ## Section 1: Monomial Basis, Dense-to-Sparse Trie Adapter, and 1D Integer Helpers -/

/-- Exact centered symmetric monomial basis `S₁^a S₂^b Z^c` (`a + 2b + c ≤ mh`). -/
def bmonsHyb (mh : Nat) : List Exp3 :=
  (List.range (mh + 1)).flatMap fun deg =>
    (List.range (deg / 2 + 1)).flatMap fun b =>
      let rem := deg - 2 * b
      (List.range (rem + 1)).map fun c =>
        ⟨rem - c, b, c⟩

/-- Tail-recursive integer inner product of two column vectors (zero `List.getD`). -/
def dotIntAux (acc : Int) : List Int → List Int → Int
  | a :: as, b :: bs => dotIntAux (acc + a * b) as bs
  | _, _ => acc

def dotInt (xs ys : List Int) : Int := dotIntAux 0 xs ys

private theorem dotIntAux_eq : ∀ (xs ys : List Int) (acc : Int) (R : Nat),
    xs.length ≤ R → ys.length ≤ R →
    (dotIntAux acc xs ys : ℝ) =
      (acc : ℝ) + ∑ r ∈ Finset.range R, (xs.getD r 0 : ℝ) * (ys.getD r 0 : ℝ)
  | [], ys, acc, R, _, _ => by simp [dotIntAux]
  | a :: as, [], acc, R, _, _ => by simp [dotIntAux]
  | a :: as, b :: bs, acc, 0, hxs, _ => by simp at hxs
  | a :: as, b :: bs, acc, R + 1, hxs, hys => by
      simp only [List.length_cons] at hxs hys
      simp only [dotIntAux]
      rw [dotIntAux_eq as bs (acc + a * b) R (by omega) (by omega), Finset.sum_range_succ']
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      push_cast; ring

noncomputable def colsLinR : List Exp3 → List (List Int) → ℝ → ℝ → ℝ → Nat → ℝ
  | e :: es, c :: cs, s1, s2, t, r =>
      (c.getD r 0 : ℝ) * evalExp3 e s1 s2 t + colsLinR es cs s1 s2 t r
  | _, _, _, _, _, _ => 0

def sumSqColsRow (ei : Exp3) (ci : List Int) : List Exp3 → List (List Int) → Poly3T → Poly3T
  | ej :: es, cj :: cs, acc =>
      let s := dotInt ci cj
      let acc' := if s == 0 then acc else poly3TAddExp (exp3Add ei ej) (2 * s) acc
      sumSqColsRow ei ci es cs acc'
  | _, _, acc => acc

def sumSqColsAux : List Exp3 → List (List Int) → Poly3T → Poly3T
  | ei :: es, ci :: cs, acc =>
      let d := dotInt ci ci
      let acc1 := if d == 0 then acc else poly3TAddExp (exp3Add ei ei) d acc
      let acc2 := sumSqColsRow ei ci es cs acc1
      sumSqColsAux es cs acc2
  | _, _, acc => acc

/-- Column-major half-triangle SOS accumulator (`O(nb²/2)` trie insertions instead of `O(R·nb²/2)`). -/
def sumSqColsTrie (bmons : List Exp3) (cols : List (List Int)) : Poly3T :=
  sumSqColsAux bmons cols poly3TZero

private theorem foldl_max_len_ge (l : List (List Int)) (m : Nat) :
    m ≤ l.foldl (fun a c => max a c.length) m ∧
    ∀ c ∈ l, c.length ≤ l.foldl (fun a c => max a c.length) m := by
  induction l generalizing m with
  | nil => exact ⟨le_rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have h := ih (max m x.length)
      refine ⟨(le_max_left m x.length).trans h.1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact (le_max_right m c.length).trans h.1
      · exact h.2 c hmem

private theorem sumSqColsRow_props (ei : Exp3) (ci : List Int) (R : Nat) (hci : ci.length ≤ R)
    (s1 s2 t : ℝ) :
    ∀ (es : List Exp3) (cs : List (List Int)) (acc : Poly3T),
      (∀ c ∈ cs, c.length ≤ R) → acc.wf →
      (sumSqColsRow ei ci es cs acc).wf ∧
      poly3TEvalR (sumSqColsRow ei ci es cs acc) s1 s2 t =
        poly3TEvalR acc s1 s2 t +
          ∑ r ∈ Finset.range R, 2 * ((ci.getD r 0 : ℝ) * evalExp3 ei s1 s2 t) * colsLinR es cs s1 s2 t r
  | [], _, acc, _, hacc => by simp [sumSqColsRow, colsLinR, hacc]
  | _ :: _, [], acc, _, hacc => by simp [sumSqColsRow, colsLinR, hacc]
  | ej :: es, cj :: cs, acc, hcs, hacc => by
      have hcj : cj.length ≤ R := hcs cj List.mem_cons_self
      have hcs' : ∀ c ∈ cs, c.length ≤ R := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      dsimp only [sumSqColsRow]
      set s := dotInt ci cj
      have hstep : (if s == 0 then acc else poly3TAddExp (exp3Add ei ej) (2 * s) acc).wf ∧
          poly3TEvalR (if s == 0 then acc else poly3TAddExp (exp3Add ei ej) (2 * s) acc) s1 s2 t =
            poly3TEvalR acc s1 s2 t + 2 * (s : ℝ) * evalExp3 ei s1 s2 t * evalExp3 ej s1 s2 t := by
        by_cases hs : s = 0
        · simp [hs, hacc]
        · have hbeq : (s == 0) = false := beq_false_of_ne hs
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨poly3TAddExp_wf _ _ acc hacc, ?_⟩
          rw [poly3TEvalR_addExp _ _ acc hacc, evalExp3_add, Int.cast_mul, Int.cast_ofNat]; ring
      have ih := sumSqColsRow_props ei ci R hci s1 s2 t es cs _ hcs' hstep.1
      refine ⟨ih.1, ?_⟩
      rw [ih.2, hstep.2]
      have hs_eq : (s : ℝ) = ∑ r ∈ Finset.range R, (ci.getD r 0 : ℝ) * (cj.getD r 0 : ℝ) := by
        simpa [s, dotInt] using dotIntAux_eq ci cj 0 R hci hcj
      rw [hs_eq]
      simp only [colsLinR, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      have hterm : ∑ r ∈ Finset.range R,
          2 * ((ci.getD r 0 : ℝ) * (cj.getD r 0 : ℝ)) * evalExp3 ei s1 s2 t * evalExp3 ej s1 s2 t =
          ∑ r ∈ Finset.range R,
            2 * ((ci.getD r 0 : ℝ) * evalExp3 ei s1 s2 t) * ((cj.getD r 0 : ℝ) * evalExp3 ej s1 s2 t) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hterm]; ring

private theorem sumSqColsAux_props (R : Nat) (s1 s2 t : ℝ) :
    ∀ (es : List Exp3) (cs : List (List Int)) (acc : Poly3T),
      (∀ c ∈ cs, c.length ≤ R) → acc.wf →
      (sumSqColsAux es cs acc).wf ∧
      poly3TEvalR (sumSqColsAux es cs acc) s1 s2 t =
        poly3TEvalR acc s1 s2 t + ∑ r ∈ Finset.range R, (colsLinR es cs s1 s2 t r) ^ 2
  | [], _, acc, _, hacc => by simp [sumSqColsAux, colsLinR, hacc]
  | _ :: _, [], acc, _, hacc => by simp [sumSqColsAux, colsLinR, hacc]
  | ei :: es, ci :: cs, acc, hcs, hacc => by
      have hci : ci.length ≤ R := hcs ci List.mem_cons_self
      have hcs' : ∀ c ∈ cs, c.length ≤ R := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      dsimp only [sumSqColsAux]
      set d := dotInt ci ci
      have hstep1 : (if d == 0 then acc else poly3TAddExp (exp3Add ei ei) d acc).wf ∧
          poly3TEvalR (if d == 0 then acc else poly3TAddExp (exp3Add ei ei) d acc) s1 s2 t =
            poly3TEvalR acc s1 s2 t + (d : ℝ) * (evalExp3 ei s1 s2 t) ^ 2 := by
        by_cases hd : d = 0
        · simp [hd, hacc]
        · have hbeq : (d == 0) = false := beq_false_of_ne hd
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨poly3TAddExp_wf _ _ acc hacc, ?_⟩
          rw [poly3TEvalR_addExp _ _ acc hacc, evalExp3_add]; ring
      have hstep2 := sumSqColsRow_props ei ci R hci s1 s2 t es cs _ hcs' hstep1.1
      have ih := sumSqColsAux_props R s1 s2 t es cs _ hcs' hstep2.1
      refine ⟨ih.1, ?_⟩
      rw [ih.2, hstep2.2, hstep1.2]
      have hd_eq : (d : ℝ) = ∑ r ∈ Finset.range R, (ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ) := by
        simpa [d, dotInt] using dotIntAux_eq ci ci 0 R hci hci
      rw [hd_eq, Finset.sum_mul]
      have hcomb :
          (∑ r ∈ Finset.range R, (ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ) * evalExp3 ei s1 s2 t ^ 2) +
          (∑ r ∈ Finset.range R, 2 * ((ci.getD r 0 : ℝ) * evalExp3 ei s1 s2 t) * colsLinR es cs s1 s2 t r) +
          (∑ r ∈ Finset.range R, colsLinR es cs s1 s2 t r ^ 2) =
          ∑ r ∈ Finset.range R, (colsLinR (ei :: es) (ci :: cs) s1 s2 t r) ^ 2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [colsLinR]; ring
      linarith

theorem sumSqColsTrie_wf (bmons : List Exp3) (cols : List (List Int)) :
    (sumSqColsTrie bmons cols).wf :=
  (sumSqColsAux_props _ 0 0 0 bmons cols poly3TZero (foldl_max_len_ge cols 0).2 trivial).1

theorem poly3TEvalR_sumSqColsTrie_nonneg (bmons : List Exp3) (cols : List (List Int)) (s1 s2 t : ℝ) :
    0 ≤ poly3TEvalR (sumSqColsTrie bmons cols) s1 s2 t := by
  unfold sumSqColsTrie
  rw [(sumSqColsAux_props _ s1 s2 t bmons cols poly3TZero (foldl_max_len_ge cols 0).2 trivial).2]
  simp only [poly3TEvalR, poly3TZero, IntTrie.evalR, poly3EvalR, zero_add]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Evaluate a 1D integer polynomial at an integer point. -/
def polyEvalIntI : List Int → Int → Int
  | [], _ => 0
  | c :: rest, x => c + x * polyEvalIntI rest x

theorem polyEvalIntI_eq_real (p : List Int) (x : Int) :
    (polyEvalIntI p x : ℝ) = polyEvalR p (x : ℝ) := by
  induction p with
  | nil => simp [polyEvalIntI, polyEvalR]
  | cons c rest ih =>
    simp only [polyEvalIntI, polyEvalR, Int.cast_add, Int.cast_mul, ih]

/-- Exact composition `p(a0 + a1 * s)` in `ℤ[s]`. -/
def polyCompLinearI (a0 a1 : Int) : List Int → List Int
  | [] => []
  | c :: rest => polyAddI [c] (polyMulI [a0, a1] (polyCompLinearI a0 a1 rest))

theorem polyEvalR_polyCompLinearI (a0 a1 : Int) (p : List Int) (s : ℝ) :
    polyEvalR (polyCompLinearI a0 a1 p) s = polyEvalR p ((a0 : ℝ) + (a1 : ℝ) * s) := by
  induction p with
  | nil => simp [polyCompLinearI, polyEvalR]
  | cons c rest ih =>
    simp only [polyCompLinearI, polyEvalR_add, polyEvalR_mul, polyEvalR, ih, mul_zero, add_zero]
    ring

/-- Multiply a 1D polynomial by `s^k`. -/
def polyShiftPowI (k : Nat) (p : List Int) : List Int :=
  List.replicate k 0 ++ p

theorem polyEvalR_polyShiftPowI (k : Nat) (p : List Int) (s : ℝ) :
    polyEvalR (polyShiftPowI k p) s = s ^ k * polyEvalR p s := by
  unfold polyShiftPowI
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, polyEvalR, Int.cast_zero, zero_add, ih, pow_succ']
    ring

/-- Exact `num^Ds * p(den * u / num)` when `p.length ≤ Ds + 1` (single linear pass). -/
def polyScaleArgDenomAux (num den Ds : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, c :: rest =>
      (c * ((den ^ k * num ^ (Ds - k) : Nat) : Int)) :: polyScaleArgDenomAux num den Ds (k + 1) rest

def polyScaleArgDenomI (p : List Int) (num den Ds : Nat) : List Int :=
  polyScaleArgDenomAux num den Ds 0 p

private theorem polyEvalR_scaleArgDenomAux (num den Ds : Nat) (hnum : 0 < num) (u : ℝ) :
    ∀ (k : Nat) (p : List Int), k + p.length ≤ Ds + 1 →
      polyEvalR (polyScaleArgDenomAux num den Ds k p) u =
        (num : ℝ) ^ (Ds - k) * (den : ℝ) ^ k * polyEvalR p ((den : ℝ) * u / (num : ℝ))
  | _, [], _ => by simp [polyScaleArgDenomAux, polyEvalR]
  | k, c :: rest, hlen => by
      simp only [List.length_cons] at hlen
      have hkDs : k ≤ Ds := by omega
      have ih := polyEvalR_scaleArgDenomAux num den Ds hnum u (k + 1) rest (by omega)
      simp only [polyScaleArgDenomAux, polyEvalR, ih]
      push_cast
      have hnumR : (num : ℝ) ≠ 0 := by exact_mod_cast hnum.ne'
      cases rest with
      | nil =>
        simp only [polyEvalR, mul_zero, add_zero]
        ring
      | cons c' rs =>
        have hklt : k < Ds := by simp only [List.length_cons] at hlen; omega
        have hpow : (num : ℝ) ^ (Ds - k) = (num : ℝ) ^ (Ds - (k + 1)) * (num : ℝ) := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow, pow_succ]
        field_simp [hnumR]

theorem polyEvalR_scaleArgDenomI (p : List Int) (num den Ds : Nat) (hnum : 0 < num)
    (hlen : p.length ≤ Ds + 1) (u : ℝ) :
    polyEvalR (polyScaleArgDenomI p num den Ds) u =
      (num : ℝ) ^ Ds * polyEvalR p ((den : ℝ) * u / (num : ℝ)) := by
  unfold polyScaleArgDenomI
  have h := polyEvalR_scaleArgDenomAux num den Ds hnum u 0 p (by omega)
  simpa using h

/-! ## Section 2: Exact Integer Gegenbauer `G2_ℓ(S₁, S₂, Z)` and `buildHybridP3I` -/

/-- Newton power sums `p_m(S₁, S₂) = x^m + y^m` directly in `Poly3I`. -/
def powSum2Poly3Pair : Nat → Poly3I × Poly3I
  | 0 => ([(⟨0, 0, 0⟩, 2)], [(⟨1, 0, 0⟩, 1)])
  | m + 1 =>
    let ab := powSum2Poly3Pair m
    (ab.2, poly3Add (poly3MulTerm ⟨1, 0, 0⟩ 1 ab.2) (poly3MulTerm ⟨0, 1, 0⟩ (-1) ab.1))

def powSum2Poly3 (m : Nat) : Poly3I := (powSum2Poly3Pair m).1

private theorem poly3EvalR_powSum2Poly3Pair (m : Nat) (x y t : ℝ) :
    poly3EvalR (powSum2Poly3Pair m).1 (x + y) (x * y) t = x ^ m + y ^ m ∧
    poly3EvalR (powSum2Poly3Pair m).2 (x + y) (x * y) t = x ^ (m + 1) + y ^ (m + 1) := by
  induction m with
  | zero =>
    constructor <;> simp [powSum2Poly3Pair, poly3EvalR, evalExp3] <;> ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [powSum2Poly3Pair, poly3EvalR_add, poly3EvalR_mulTerm, evalExp3, ih.1, ih.2]
    push_cast; ring

theorem poly3EvalR_powSum2Poly3 (m : Nat) (x y t : ℝ) :
    poly3EvalR (powSum2Poly3 m) (x + y) (x * y) t = x ^ m + y ^ m :=
  (poly3EvalR_powSum2Poly3Pair m x y t).1

/-- Exact `4 u v = S₂ + 3 S₁ + 9` in centered coordinates `x = 2u - 3`, `y = 2v - 3`. -/
def polyFourUV : Poly3I :=
  poly3FromTerms [(⟨0, 1, 0⟩, 1), (⟨1, 0, 0⟩, 3), (⟨0, 0, 0⟩, 9)]

private theorem poly3EvalR_polyFourUV (u v t : ℝ) :
    poly3EvalR polyFourUV ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t = 4 * u * v := by
  simp only [polyFourUV, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one,
    one_mul, add_zero]
  push_cast; ring

/-- Exact integer Gegenbauer pair `(G2_m, G2_{m+1})` in `ℤ[S₁, S₂, Z]`. -/
def gegenbauerG2PairI (d : Nat) : Nat → Poly3I × Poly3I
  | 0 => ([(⟨0, 0, 0⟩, 1)], [(⟨0, 0, 1⟩, ((2 * (d - 2) : Nat) : Int))])
  | m + 1 =>
    let ab := gegenbauerG2PairI d m
    let t1 := poly3MulTerm ⟨0, 0, 1⟩ ((2 * (2 * m + d) : Nat) : Int) ab.2
    let t2 := poly3Scale (-(((m + 1) * (m + d - 2) : Nat) : Int)) (poly3Mul polyFourUV ab.1)
    (ab.2, poly3Add t1 t2)

def gegenbauerG2I (d ℓ : Nat) : Poly3I := (gegenbauerG2PairI d ℓ).1

private theorem poly3EvalR_gegenbauerG2PairI (d : Nat) (u v t : ℝ) :
    ∀ m : Nat,
      poly3EvalR (gegenbauerG2PairI d m).1 ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
        gegenbauerHomogInt d m u v t ∧
      poly3EvalR (gegenbauerG2PairI d m).2 ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
        gegenbauerHomogInt d (m + 1) u v t
  | 0 => by
      constructor
      · simp [gegenbauerG2PairI, poly3EvalR, evalExp3, gegenbauerHomogInt]
      · simp [gegenbauerG2PairI, poly3EvalR, evalExp3, gegenbauerHomogInt]
  | m + 1 => by
      have ih := poly3EvalR_gegenbauerG2PairI d u v t m
      refine ⟨ih.2, ?_⟩
      simp only [gegenbauerG2PairI, poly3EvalR_add, poly3EvalR_mulTerm, poly3EvalR_scale,
        poly3EvalR_mul, evalExp3, pow_zero, pow_one, one_mul, poly3EvalR_polyFourUV, ih.1, ih.2,
        gegenbauerHomogInt]
      push_cast; ring

theorem poly3EvalR_gegenbauerG2I (d ℓ : Nat) (u v t : ℝ) :
    poly3EvalR (gegenbauerG2I d ℓ) ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
      gegenbauerHomogInt d ℓ u v t :=
  (poly3EvalR_gegenbauerG2PairI d u v t ℓ).1

/-- Structural symmetric expansion `symVecPoly3 v` evaluating to `polyEvalR v x * polyEvalR v y`. -/
def symVecCross (i : Nat) (c : Int) : Nat → List Int → Poly3I
  | _, [] => []
  | diff, d :: rs =>
      poly3Add (poly3MulTerm ⟨0, i, 0⟩ (c * d) (powSum2Poly3 diff)) (symVecCross i c (diff + 1) rs)

def symVecAux (i : Nat) : List Int → Poly3I
  | [] => []
  | c :: rest =>
      let diag := if intIsZero (c * c) then [] else [(⟨0, i, 0⟩, c * c)]
      poly3Add (poly3Add diag (symVecCross i c 1 rest)) (symVecAux (i + 1) rest)

def symVecPoly3 (v : List Int) : Poly3I := symVecAux 0 v

private theorem poly3EvalR_symVecCross (i : Nat) (c : Int) (x y t : ℝ) :
    ∀ (diff : Nat) (rest : List Int),
      poly3EvalR (symVecCross i c diff rest) (x + y) (x * y) t =
        (c : ℝ) * (x * y) ^ i * (x ^ diff * polyEvalR rest x + y ^ diff * polyEvalR rest y)
  | _, [] => by simp [symVecCross, poly3EvalR, polyEvalR]
  | diff, d :: rs => by
      simp only [symVecCross, poly3EvalR_add, poly3EvalR_mulTerm, evalExp3, pow_zero, one_mul,
        mul_one, poly3EvalR_powSum2Poly3, poly3EvalR_symVecCross i c x y t (diff + 1) rs, polyEvalR]
      push_cast; rw [pow_succ, pow_succ]; ring

private theorem poly3EvalR_symVecAux (x y t : ℝ) :
    ∀ (i : Nat) (v : List Int),
      poly3EvalR (symVecAux i v) (x + y) (x * y) t =
        (x * y) ^ i * polyEvalR v x * polyEvalR v y
  | _, [] => by simp [symVecAux, poly3EvalR, polyEvalR]
  | i, c :: rest => by
      simp only [symVecAux, poly3EvalR_add, poly3EvalR_symVecCross, poly3EvalR_symVecAux x y t (i + 1) rest,
        polyEvalR, pow_one]
      have hdiag : poly3EvalR (if intIsZero (c * c) then [] else [(⟨0, i, 0⟩, c * c)]) (x + y) (x * y) t =
          (c : ℝ) * (c : ℝ) * (x * y) ^ i := by
        split_ifs with hz
        · have h0 : c * c = 0 := (intIsZero_iff _).mp hz
          have hR : (c : ℝ) * (c : ℝ) = 0 := by exact_mod_cast h0
          simp [poly3EvalR, hR]
        · simp [poly3EvalR, evalExp3]
      rw [hdiag, pow_succ]; ring

theorem poly3EvalR_symVecPoly3 (v : List Int) (x y t : ℝ) :
    poly3EvalR (symVecPoly3 v) (x + y) (x * y) t = polyEvalR v x * polyEvalR v y := by
  unfold symVecPoly3
  rw [poly3EvalR_symVecAux]
  simp

/-- Convert integer radial polynomial vectors `aVecs` to real functions `s ↦ polyEvalR v (2*s - 3)`. -/
def aVecsToFuncs (aVecs : List (List (List Int))) : List (List (ℝ → ℝ)) :=
  aVecs.map fun vecs => vecs.map fun v => fun s => polyEvalR v (2 * s - 3)

/-- Build canonical `P₃(S₁, S₂, Z)` directly from `aVecs`. -/
def buildHybridP3I (d : Nat) (aVecs : List (List (List Int))) : Poly3I :=
  (List.range aVecs.length).foldl (fun acc ℓ =>
    let symXY := (aVecs.getD ℓ []).foldl (fun a v => poly3Add a (symVecPoly3 v)) []
    if symXY.isEmpty then acc
    else poly3Add acc (poly3Mul symXY (gegenbauerG2I d ℓ))) []

private theorem foldl_poly3Add_eval {α : Type*} (l : List α) (f : α → Poly3I) (acc : Poly3I) (s1 s2 t : ℝ) :
    poly3EvalR (l.foldl (fun a x => poly3Add a (f x)) acc) s1 s2 t =
      poly3EvalR acc s1 s2 t + (l.map (fun x => poly3EvalR (f x) s1 s2 t)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, poly3EvalR_add]
    ring

private theorem sum_list_range_real {n : Nat} (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem aVecsToFuncs_getD (aVecs : List (List (List Int))) (ℓ : Nat) :
    (aVecsToFuncs aVecs).getD ℓ [] =
      (aVecs.getD ℓ []).map (fun v => fun s => polyEvalR v (2 * s - 3)) := by
  unfold aVecsToFuncs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases aVecs[ℓ]? <;> rfl

theorem poly3EvalR_buildHybridP3I (d : Nat) (aVecs : List (List (List Int))) (u v t : ℝ) :
    poly3EvalR (buildHybridP3I d aVecs) ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
      evalHybridP3 d (aVecsToFuncs aVecs) u v t := by
  unfold buildHybridP3I evalHybridP3
  have hlen : (aVecsToFuncs aVecs).length = aVecs.length := by simp [aVecsToFuncs]
  rw [hlen]
  have hstep : ∀ (l : List Nat) (acc : Poly3I),
      poly3EvalR (l.foldl (fun a ℓ =>
        let symXY := (aVecs.getD ℓ []).foldl (fun b w => poly3Add b (symVecPoly3 w)) []
        if symXY.isEmpty then a
        else poly3Add a (poly3Mul symXY (gegenbauerG2I d ℓ))) acc)
        ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
      poly3EvalR acc ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t +
        (l.map fun ℓ =>
          (((aVecsToFuncs aVecs).getD ℓ []).map fun f => f u * f v).sum *
            gegenbauerHomogInt d ℓ u v t).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons ℓ rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      set symXY := (aVecs.getD ℓ []).foldl (fun b w => poly3Add b (symVecPoly3 w)) []
      have hsym_eval : poly3EvalR symXY ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t =
          (((aVecsToFuncs aVecs).getD ℓ []).map fun f => f u * f v).sum := by
        dsimp only [symXY]
        rw [foldl_poly3Add_eval, poly3EvalR, zero_add, aVecsToFuncs_getD, List.map_map]
        congr 1; refine List.map_congr_left fun w _ => ?_
        exact poly3EvalR_symVecPoly3 w (2 * u - 3) (2 * v - 3) t
      split_ifs with hemp
      · have hem : symXY = [] := List.isEmpty_iff.mp hemp
        rw [hem, poly3EvalR] at hsym_eval
        rw [ih acc, ← hsym_eval, zero_mul, zero_add]
      · rw [ih, poly3EvalR_add, poly3EvalR_mul, hsym_eval, poly3EvalR_gegenbauerG2I]; ring
  rw [hstep, poly3EvalR, zero_add, sum_list_range_real]

/-! ## Section 3: Exact 1D Restrictions of `p₃` (`p3_0`, `p3_x0`, `p3_xx`, `p3_xmx`) -/

def buildP3ZeroI (aVecs : List (List (List Int))) : Int :=
  (aVecs.getD 0 []).foldl (fun acc v => let v0 := polyEvalIntI v (-3); acc + v0 * v0) 0

def buildP3X0I (aVecs : List (List (List Int))) : List Int :=
  polyTrimI ((aVecs.getD 0 []).foldl (fun acc v =>
    let v0 := polyEvalIntI v (-3)
    polyAddI acc (polyScaleI v0 (polyCompLinearI (-3) 2 v))) [])

def buildP3DiagI (d : Nat) (alt : Bool) (aVecs : List (List (List Int))) : List Int :=
  polyTrimI ((List.range aVecs.length).foldl (fun acc ℓ =>
    let vecs := aVecs.getD ℓ []
    if vecs.isEmpty then acc
    else
      let sqSum := vecs.foldl (fun a v =>
        let vs := polyCompLinearI (-3) 2 v
        polyAddI a (polyMulI vs vs)) []
      let sgn : Int := if alt && Nat.beq (ℓ % 2) 1 then -1 else 1
      let coeff : Int := sgn * ((gegenbauerD2 d ℓ : Nat) : Int)
      polyAddI acc (polyShiftPowI ℓ (polyScaleI coeff sqSum))) [])

private theorem foldl_polyAddI_eval {α : Type*} (l : List α) (f : α → List Int) (acc : List Int) (s : ℝ) :
    polyEvalR (l.foldl (fun a x => polyAddI a (f x)) acc) s =
      polyEvalR acc s + (l.map fun x => polyEvalR (f x) s).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyEvalR_add]; ring

theorem eval_buildP3ZeroI (d : Nat) (aVecs : List (List (List Int))) :
    (buildP3ZeroI aVecs : ℝ) = evalHybridP3 d (aVecsToFuncs aVecs) 0 0 0 := by
  unfold buildP3ZeroI evalHybridP3
  have hlen : (aVecsToFuncs aVecs).length = aVecs.length := by simp [aVecsToFuncs]
  rw [hlen]
  cases h0 : aVecs.length with
  | zero =>
    have hem : aVecs = [] := List.eq_nil_of_length_eq_zero h0
    subst hem; simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range n,
        (((aVecsToFuncs aVecs).getD (k + 1) []).map fun f => f 0 * f 0).sum *
          gegenbauerHomogInt d (k + 1) 0 0 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [gegenbauerHomogInt_axis]; simp
    rw [hrest, zero_add, gegenbauerHomogInt_axis]
    simp only [↓reduceIte, mul_one, aVecsToFuncs_getD, List.map_map]
    have hfold : ∀ (l : List (List Int)) (acc : Int),
        ((l.foldl (fun a v => let v0 := polyEvalIntI v (-3); a + v0 * v0) acc : Int) : ℝ) =
        (acc : ℝ) + (l.map fun v => polyEvalR v (2 * (0 : ℝ) - 3) * polyEvalR v (2 * (0 : ℝ) - 3)).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons v rest ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul,
          polyEvalIntI_eq_real]
        norm_num; ring
    rw [hfold, Int.cast_zero, zero_add]
    rfl

theorem polyEvalR_buildP3X0I (d : Nat) (aVecs : List (List (List Int))) (s : ℝ) :
    polyEvalR (buildP3X0I aVecs) s = evalHybridP3 d (aVecsToFuncs aVecs) s 0 0 := by
  unfold buildP3X0I evalHybridP3
  rw [polyEvalR_trim]
  have hlen : (aVecsToFuncs aVecs).length = aVecs.length := by simp [aVecsToFuncs]
  rw [hlen]
  cases h0 : aVecs.length with
  | zero =>
    have hem : aVecs = [] := List.eq_nil_of_length_eq_zero h0
    subst hem; simp [polyEvalR]
  | succ n =>
    rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range n,
        (((aVecsToFuncs aVecs).getD (k + 1) []).map fun f => f s * f 0).sum *
          gegenbauerHomogInt d (k + 1) s 0 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [gegenbauerHomogInt_axis]; simp
    rw [hrest, zero_add, gegenbauerHomogInt_axis]
    simp only [↓reduceIte, mul_one, aVecsToFuncs_getD, List.map_map]
    rw [foldl_polyAddI_eval, polyEvalR, zero_add]
    congr 1; refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply]
    rw [polyEvalR_scale, polyEvalIntI_eq_real, polyEvalR_polyCompLinearI]
    simp only [Int.cast_neg, Int.cast_ofNat, mul_zero, zero_sub]
    have harg : (-3 : ℝ) + 2 * s = 2 * s - 3 := by ring
    rw [harg]; ring

theorem polyEvalR_buildP3DiagI {d : Nat} (hd : 3 ≤ d) (alt : Bool) (aVecs : List (List (List Int))) (s : ℝ) :
    polyEvalR (buildP3DiagI d alt aVecs) s =
      evalHybridP3 d (aVecsToFuncs aVecs) s s (if alt then -s else s) := by
  unfold buildP3DiagI evalHybridP3
  rw [polyEvalR_trim]
  have hlen : (aVecsToFuncs aVecs).length = aVecs.length := by simp [aVecsToFuncs]
  rw [hlen]
  have hstep : ∀ (l : List Nat) (acc : List Int),
      polyEvalR (l.foldl (fun a ℓ =>
        let vecs := aVecs.getD ℓ []
        if vecs.isEmpty then a
        else
          let sqSum := vecs.foldl (fun a2 v =>
            let vs := polyCompLinearI (-3) 2 v
            polyAddI a2 (polyMulI vs vs)) []
          let sgn : Int := if alt && Nat.beq (ℓ % 2) 1 then -1 else 1
          let coeff : Int := sgn * ((gegenbauerD2 d ℓ : Nat) : Int)
          polyAddI a (polyShiftPowI ℓ (polyScaleI coeff sqSum))) acc) s =
      polyEvalR acc s +
        (l.map fun ℓ =>
          (((aVecsToFuncs aVecs).getD ℓ []).map fun f => f s * f s).sum *
            gegenbauerHomogInt d ℓ s s (if alt then -s else s)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons ℓ rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      set vecs := aVecs.getD ℓ []
      have hsq : polyEvalR (vecs.foldl (fun a2 v =>
          let vs := polyCompLinearI (-3) 2 v; polyAddI a2 (polyMulI vs vs)) []) s =
          (((aVecsToFuncs aVecs).getD ℓ []).map fun f => f s * f s).sum := by
        rw [foldl_polyAddI_eval, polyEvalR, zero_add, aVecsToFuncs_getD, List.map_map]
        congr 1; refine List.map_congr_left fun v _ => ?_
        simp only [Function.comp_apply]
        rw [polyEvalR_mul, polyEvalR_polyCompLinearI]
        simp only [Int.cast_neg, Int.cast_ofNat]
        have harg : (-3 : ℝ) + 2 * s = 2 * s - 3 := by ring
        rw [harg]
      have hG : ((if alt && Nat.beq (ℓ % 2) 1 then (-1 : Int) else 1) : ℝ) *
          (gegenbauerD2 d ℓ : ℝ) * s ^ ℓ = gegenbauerHomogInt d ℓ s s (if alt then -s else s) := by
        cases alt
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul]
          rw [gegenbauerHomogInt_diag hd s ℓ]
        · simp only [Bool.true_and, ↓reduceIte]
          rw [gegenbauerHomogInt_anti hd s ℓ]
          rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
          · have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
            have hb : Nat.beq ((2 * k) % 2) 1 = false := by rw [hmod]; decide
            rw [hb]; simp [pow_mul]
          · have hmod : (2 * k + 1) % 2 = 1 := by omega
            have hb : Nat.beq ((2 * k + 1) % 2) 1 = true := by rw [hmod]; decide
            rw [hb]; simp [pow_succ, pow_mul]
      by_cases hemp : vecs.isEmpty = true
      · rw [if_pos hemp]
        have hem : vecs = [] := List.isEmpty_iff.mp hemp
        rw [ih acc, aVecsToFuncs_getD]
        change polyEvalR acc s + _ = polyEvalR acc s + (((vecs.map _).map _).sum * _ + _)
        rw [hem]; simp
      · rw [ite_eq_right hemp]
        rw [ih, polyEvalR_add, polyEvalR_polyShiftPowI, polyEvalR_scale, hsq]
        simp only [Int.cast_mul, Int.cast_natCast]
        rw [← hG]; split_ifs <;> push_cast <;> ring
  rw [hstep, polyEvalR, zero_add, sum_list_range_real]

/-! ## Section 4: Exact 9-Weight Archimedean Putinar Module in Centered `(S₁, S₂, Z)` -/

def hybPart1 : Poly3I := poly3FromTerms [(⟨2, 0, 0⟩, 1), (⟨0, 1, 0⟩, -4)]
def hybW2 : Poly3I := poly3FromTerms [(⟨0, 1, 0⟩, 1), (⟨1, 0, 0⟩, 1), (⟨0, 0, 0⟩, 1)]
def hybW3 : Poly3I := poly3FromTerms [(⟨1, 0, 0⟩, 1), (⟨0, 0, 0⟩, 2)]
def hybW4 : Poly3I := poly3FromTerms [(⟨0, 1, 0⟩, 1), (⟨1, 0, 0⟩, 3), (⟨0, 0, 0⟩, 9), (⟨0, 0, 2⟩, -4)]
def hybW5 : Poly3I := poly3FromTerms [(⟨1, 0, 0⟩, 1), (⟨0, 0, 1⟩, -4), (⟨0, 0, 0⟩, 4)]

def hybW6 (r2Num r2Den : Nat) : Poly3I :=
  let aR : Int := 2 * (r2Num : Int) - 3 * (r2Den : Int)
  poly3FromTerms [(⟨0, 1, 0⟩, (r2Den : Int) * (r2Den : Int)), (⟨1, 0, 0⟩, -(aR * (r2Den : Int))), (⟨0, 0, 0⟩, aR * aR)]

def hybW7 (r2Num r2Den : Nat) : Poly3I :=
  let aR : Int := 2 * (r2Num : Int) - 3 * (r2Den : Int)
  poly3FromTerms [(⟨0, 0, 0⟩, 2 * aR), (⟨1, 0, 0⟩, -(r2Den : Int))]

def hybW8 : Poly3I := poly3FromTerms [(⟨1, 0, 0⟩, 1), (⟨0, 0, 1⟩, 4), (⟨0, 0, 0⟩, 4)]

def hybW9 (r2Num r2Den : Nat) : Poly3I :=
  let aR : Int := 2 * (r2Num : Int) - 3 * (r2Den : Int)
  poly3FromTerms [(⟨2, 0, 0⟩, -(r2Den : Int)), (⟨0, 1, 0⟩, 2 * (r2Den : Int)),
    (⟨1, 0, 0⟩, aR - (r2Den : Int)), (⟨0, 0, 0⟩, 2 * aR)]

/-! ## Section 5: Degree-4 Taylor Envelopes `Q_plus4`, `Q_minus4` and Analytical Bounds -/

/-- Exact integer polynomial `Q_{±4}(u) = 384 tDen⁴ (1 ± w + w²/2 ± w³/6 + w⁴/24)`
where `w = (u - lo/tDen)/2 = (tDen * u - lo) / (2 * tDen)`. -/
def polyQpm4I (lo tDen : Nat) (plus : Bool) : List Int :=
  let z1 : List Int := [-(lo : Int), (tDen : Int)]
  let z2 := polyMulI z1 z1
  let z3 := polyMulI z2 z1
  let z4 := polyMulI z2 z2
  let s : Int := if plus then 1 else -1
  let c0 : Int := ((384 * tDen ^ 4 : Nat) : Int)
  let c1 : Int := s * ((192 * tDen ^ 3 : Nat) : Int)
  let c2 : Int := ((48 * tDen ^ 2 : Nat) : Int)
  let c3 : Int := s * ((8 * tDen : Nat) : Int)
  polyAddI [c0] (polyAddI (polyScaleI c1 z1) (polyAddI (polyScaleI c2 z2) (polyAddI (polyScaleI c3 z3) z4)))

theorem polyEvalR_polyQpm4I (lo tDen : Nat) (htDen : 0 < tDen) (plus : Bool) (u : ℝ) :
    let w : ℝ := (u - (lo : ℝ) / (tDen : ℝ)) / 2
    polyEvalR (polyQpm4I lo tDen plus) u =
      384 * (tDen : ℝ) ^ 4 *
        (if plus then 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
         else 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24) := by
  have htDenR : (tDen : ℝ) ≠ 0 := by exact_mod_cast htDen.ne'
  have hz1 : polyEvalR [-(lo : Int), (tDen : Int)] u = (tDen : ℝ) * u - (lo : ℝ) := by
    simp only [polyEvalR, Int.cast_neg, Int.cast_natCast, mul_zero, add_zero]; ring
  dsimp only [polyQpm4I]
  simp only [polyEvalR_add, polyEvalR_scale, polyEvalR_mul, hz1, polyEvalR, mul_zero, add_zero]
  cases plus <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
    field_simp [htDenR] <;> ring

private theorem nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ f w := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        have hx0 : 0 < x := by simpa [interior_Ici] using hx
        exact hnn x hx0.le)
  exact h0.trans (hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hw hw)

theorem taylor4_le_exp {w : ℝ} (hw : 0 ≤ w) :
    1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ Real.exp w := by
  have h := Real.sum_le_exp_of_nonneg hw 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.cast_one, div_one, pow_one, Nat.factorial, Nat.cast_mul] at h
  linarith

theorem exp_neg_le_taylor4 {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 := by
  have hd_exp : ∀ x : ℝ, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    simpa using h1.exp
  have hf0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Real.exp (-x) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => 1 - Real.exp (-t)) (fun t => Real.exp (-t)) (by simp)
      (fun t => by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hd_exp t)
        convert h using 1; ring)
      (fun t _ => (Real.exp_pos (-t)).le) hx
  have hf1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - 1 + Real.exp (-x) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => t - 1 + Real.exp (-t)) (fun t => 1 - Real.exp (-t)) (by simp)
      (fun t => by
        have h := ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_add (hd_exp t)
        convert h using 1; ring)
      (fun t ht => hf0 t ht) hx
  have hf2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - Real.exp (-x) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (fun t => t - 1 + Real.exp (-t)) (by simp)
      (fun t => by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          convert this using 1; ring
        have h := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add hsq).fun_sub (hd_exp t)
        convert h using 1; ring)
      (fun t ht => hf1 t ht) hx
  have hf3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 6 - 1 + Real.exp (-x) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => t - t ^ 2 / 2 + t ^ 3 / 6 - 1 + Real.exp (-t))
      (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (by simp)
      (fun t => by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2; convert this using 1; ring
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          have := (hasDerivAt_pow 3 t).div_const 6; convert this using 1; ring
        have h := ((((hasDerivAt_id' t).fun_sub h2).fun_add h3).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_add (hd_exp t)
        convert h using 1; ring)
      (fun t ht => hf2 t ht) hx
  have hf4 : 0 ≤ 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - Real.exp (-w) :=
    nonneg_of_hasDerivAt_nonneg (fun t => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t))
      (fun t => t - t ^ 2 / 2 + t ^ 3 / 6 - 1 + Real.exp (-t)) (by simp)
      (fun t => by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2; convert this using 1; ring
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          have := (hasDerivAt_pow 3 t).div_const 6; convert this using 1; ring
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
          have := (hasDerivAt_pow 4 t).div_const 24; convert this using 1; ring
        have h := (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add h2).fun_sub h3).fun_add h4).fun_sub (hd_exp t)
        convert h using 1; ring)
      (fun t ht => hf3 t ht) hw
  linarith

/-! ## Section 6: `HybridCertI` Structure & Modular Kernel-Checkable Entry Point -/

structure HybridCertI where
  d : Nat
  d3 : Nat
  tau0Num : Nat
  tau0Den : Nat
  eDen : Nat
  eNums : List Nat         -- length M + 1, eNums[0] = eDen, eNums[rIdx] = eR, eNums[J] = 2*eDen
  rIdx : Nat               -- 0 < rIdx ≤ M
  J : Nat                  -- 0 < J < M
  r2Num : Nat              -- reduced R² = r2Num / r2Den = eNums[rIdx] / eDen
  r2Den : Nat
  scP : Nat
  scQ : Nat
  a : List Int             -- 1D Laguerre coefficients for P₂, Q₂
  p3Mul : Nat              -- positive integer scale coupling P₂ and p₃
  prMult : Nat             -- positive integer multiplier on -prMult * P₃ = SOS
  aVecs : List (List (List Int))
  hasS2Gram : Bool
  Ms1 : List (List Int)
  Vs1 : List (List Int)
  Ms2 : List (List Int)
  Vs2 : List (List Int)
  s1p1 : List (List Int)
  s2p0 : List (List Int)
  s2p1 : List (List Int)
  s3p0 : List (List Int)
  s3p1 : List (List Int)
  s4p0 : List (List Int)
  s4p1 : List (List Int)
  s5p0 : List (List Int)
  s5p1 : List (List Int)
  s6p0 : List (List Int)
  s6p1 : List (List Int)
  s7p0 : List (List Int)
  s7p1 : List (List Int)
  s8p0 : List (List Int)
  s8p1 : List (List Int)
  s9p0 : List (List Int)
  s9p1 : List (List Int)
  gamDen : Nat
  gamNums : List Nat       -- length M
  ubDen : Nat
  ubNums : List Nat        -- length M
  rDen : Nat
  rNums : List Nat         -- length M
  expSplit : Nat
  expTerms : Nat
  bCaps : List Nat         -- length M - J
  aCaps : List (List Nat)  -- J rows of length M - J
  kappaNum : Nat
  wXmx : SosWitnessI
  wP : SosWitnessI
  wQR : SosWitnessI
  wQL : SosWitnessI
  wBins : List SosWitnessI -- length M

/-- Exact degree-4 Taylor bin polynomial `H_b(u)` for bin `b`. -/
def hybridBinPolyI (c : HybridCertI) (P2 p3X0u p3XXu : List Int) (b : Nat) : List Int :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let gamNum := c.gamNums.getD b 0
  let Qp4 := polyQpm4I lo tDen true
  let c384 : Int := ((384 * tDen ^ 4 * c.gamDen : Nat) : Int)
  if Nat.blt b c.rIdx then
    let Ds := 2 * c.d3 - 1
    let tau0NDs : Int := ((c.tau0Num ^ Ds : Nat) : Int)
    let ubNum := c.ubNums.getD b 0
    let Qm4 := polyQpm4I lo tDen false
    let combLin := polyAddI (polyScaleI tau0NDs P2) (polyScaleI (2 * (c.p3Mul : Int)) p3X0u)
    let t1 := polyScaleI ((gamNum : Int) * (c.ubDen : Int) * tau0NDs) Qp4
    let t2 := polyScaleI (-(c384 * (c.ubDen : Int))) combLin
    let t3 := polyScaleI (-((c.gamDen : Int) * (c.p3Mul : Int) * (ubNum : Int))) (polyMulI p3XXu Qm4)
    polyAddI t1 (polyAddI t2 t3)
  else
    polyAddI (polyScaleI (gamNum : Int) Qp4) (polyScaleI (-c384) P2)

/-- Modular Checker 1: Metadata, partition, caps, exp upper/lower bounds, and final Hermite bound. -/
def checkHybridMeta (c : HybridCertI) (gSqNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (3 ≤ c.d) && decide (1 ≤ c.d3) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.rIdx) && decide (c.rIdx ≤ M) &&
     decide (0 < c.J) && decide (c.J < M) &&
     decide (0 < c.r2Num) && decide (0 < c.r2Den) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.p3Mul) && decide (0 < c.prMult) &&
     decide (0 < c.gamDen) && decide (0 < c.ubDen) && decide (0 < c.rDen) &&
     decide (0 < gDen) && decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) &&
     (c.eNums.length == M + 1) && (c.ubNums.length == M) &&
     (c.rNums.length == M) && (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) && (c.aCaps.length == c.J) then
    let eM := c.eNums.getD M 0
    let eR := c.eNums.getD c.rIdx 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       (c.r2Num * c.eDen == eR * c.r2Den) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      let P2 := buildLaguerreComb c.d false c.a
      let Q2 := buildLaguerreComb c.d true c.a
      let P0 := P2.headD 0
      let Q0 := Q2.headD 0
      let p30 := buildP3ZeroI c.aVecs
      let p3X0 := buildP3X0I c.aVecs
      let p3XX := buildP3DiagI c.d false c.aVecs
      let Ds := 2 * c.d3 - 1
      if decide (0 < P0) && decide (0 < Q0) && decide (0 ≤ p30) &&
         decide (p3X0.length ≤ Ds + 1) && decide (p3XX.length ≤ Ds + 1) then
        let tDen := c.tau0Den * c.eDen
        let okExps := allRange M fun b =>
          let lo := c.tau0Num * c.eNums.getD b 0
          let gamNum := c.gamNums.getD b 0
          let ubNum := c.ubNums.getD b 0
          let rNum := c.rNums.getD b 0
          let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
          decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit) &&
          decide (c.ubDen * eD ^ c.expSplit ≤ ubNum * eN ^ c.expSplit)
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
        let pEff := (P0.toNat + c.p3Mul * p30.toNat) * c.rDen + 2 * (2 ^ c.d - 1) * c.kappaNum
        let qEff := Q0.toNat * c.rDen
        okExps && okBCaps && okACaps &&
        decide (kappaEmptyNum ≤ c.kappaNum) && okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gSqNum ^ c.d)
      else false
    else false
  else false

/-- Modular Checker 2: 3-variable Archimedean Putinar SOS identity `-prMult * P₃ = SOS` in `Poly3T`. -/
def checkHybridSos3 (c : HybridCertI) (P3 : Poly3I) : Bool :=
  let b0 := bmonsHyb c.d3
  let b1 := bmonsHyb (c.d3 - 1)
  let b2 := bmonsHyb (c.d3 - 2)
  let w6 := hybW6 c.r2Num c.r2Den
  let w7 := hybW7 c.r2Num c.r2Den
  let w9 := hybW9 c.r2Num c.r2Den
  let lhs := poly3TFromPoly (poly3Scale (-(c.prMult : Int)) P3)
  let tS2p0 := if c.hasS2Gram then gramToTrie b1 c.Ms2 else sumSqColsTrie b1 c.s2p0
  let rhs :=
    poly3TMerge (gramToTrie b0 c.Ms1)
    (poly3TMerge (poly3TMulPoly hybPart1 (sumSqColsTrie b1 c.s1p1))
    (poly3TMerge (poly3TMulPoly hybW2 tS2p0)
    (poly3TMerge (poly3TMulPoly (poly3Mul hybW2 hybPart1) (sumSqColsTrie b2 c.s2p1))
    (poly3TMerge (poly3TMulPoly hybW3 (sumSqColsTrie b1 c.s3p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul hybW3 hybPart1) (sumSqColsTrie b2 c.s3p1))
    (poly3TMerge (poly3TMulPoly hybW4 (sumSqColsTrie b1 c.s4p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul hybW4 hybPart1) (sumSqColsTrie b2 c.s4p1))
    (poly3TMerge (poly3TMulPoly hybW5 (sumSqColsTrie b1 c.s5p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul hybW5 hybPart1) (sumSqColsTrie b2 c.s5p1))
    (poly3TMerge (poly3TMulPoly w6 (sumSqColsTrie b1 c.s6p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul w6 hybPart1) (sumSqColsTrie b2 c.s6p1))
    (poly3TMerge (poly3TMulPoly w7 (sumSqColsTrie b1 c.s7p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul w7 hybPart1) (sumSqColsTrie b2 c.s7p1))
    (poly3TMerge (poly3TMulPoly hybW8 (sumSqColsTrie b1 c.s8p0))
    (poly3TMerge (poly3TMulPoly (poly3Mul hybW8 hybPart1) (sumSqColsTrie b2 c.s8p1))
    (poly3TMerge (poly3TMulPoly w9 (sumSqColsTrie b1 c.s9p0))
                 (poly3TMulPoly (poly3Mul w9 hybPart1) (sumSqColsTrie b2 c.s9p1))))))))))))))))))
  poly3TEq lhs rhs

/-- Modular Checker 3: Antipodal 1D nonpositivity `-p3(s, s, -s) ≥ 0` on `s ∈ [1, R²]`. -/
def checkHybridXmx (c : HybridCertI) : Bool :=
  let p3Xmx := buildP3DiagI c.d true c.aVecs
  let eR := c.eNums.getD c.rIdx 0
  let fXmx := polyMobiusIntervalI (polyScaleI (-1) p3Xmx) c.eDen eR c.eDen
  checkSosI fXmx c.wXmx

/-- Modular Checker 4: 1D Laguerre tail nonpositivity (`wP`) and dual nonnegativity (`wQR`, `wQL`). -/
def checkHybrid2Pt (c : HybridCertI) : Bool :=
  let M := c.gamNums.length
  let eM := c.eNums.getD M 0
  let tDen := c.tau0Den * c.eDen
  let tauMNum := c.tau0Num * eM
  let P2 := buildLaguerreComb c.d false c.a
  let Q2 := buildLaguerreComb c.d true c.a
  let FP := polyScaleI (-1) (polyShiftScaleI P2 tauMNum tDen c.scP)
  let FQR := polyShiftScaleI Q2 tauMNum tDen c.scQ
  let FQL := polyMobiusLeftI Q2 tauMNum tDen
  checkSosI FP c.wP && checkSosI FQR c.wQR && checkSosI FQL c.wQL

/-- Modular Checker 5: Per-bin Taylor SOS check for a single bin `b`. -/
def checkHybridBin (c : HybridCertI) (P2 p3X0u p3XXu : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let Hb := hybridBinPolyI c P2 p3X0u p3XXu b
  let Fb := polyMobiusIntervalI Hb lo hi tDen
  checkSosI Fb (c.wBins.getD b ⟨0, [], [], [], []⟩)

/-- Range wrapper allowing bin checks to be split cleanly across parallel `decide` theorems. -/
def checkHybridBinsRange (c : HybridCertI) (start count : Nat) : Bool :=
  let P2 := buildLaguerreComb c.d false c.a
  let Ds := 2 * c.d3 - 1
  let p3X0u := polyScaleArgDenomI (buildP3X0I c.aVecs) c.tau0Num c.tau0Den Ds
  let p3XXu := polyScaleArgDenomI (buildP3DiagI c.d false c.aVecs) c.tau0Num c.tau0Den Ds
  allRange count fun off => checkHybridBin c P2 p3X0u p3XXu (start + off)

theorem checkHybridBinsRange_sound (c : HybridCertI) (start count : Nat)
    (h : checkHybridBinsRange c start count = true) :
    let P2 := buildLaguerreComb c.d false c.a
    let Ds := 2 * c.d3 - 1
    let p3X0u := polyScaleArgDenomI (buildP3X0I c.aVecs) c.tau0Num c.tau0Den Ds
    let p3XXu := polyScaleArgDenomI (buildP3DiagI c.d false c.aVecs) c.tau0Num c.tau0Den Ds
    ∀ b : Nat, start ≤ b → b < start + count → checkHybridBin c P2 p3X0u p3XXu b = true := by
  intro P2 Ds p3X0u p3XXu b hb1 hb2
  have h1 := allRange_true h (b - start) (by omega)
  rwa [Nat.add_sub_cancel' hb1] at h1

private theorem pi_gt_hyb : ((15707963 : ℝ) / 5000000) < Real.pi := by
  linarith [Real.pi_gt_d20]

/-- Helper: extend `polyEvalR H ≥ 0` from `[lo/den, hi/den)` via `polyMobiusIntervalI` to `[lo/den, hi/den]`. -/
private theorem polyEvalR_nonneg_on_interval_of_mobius (H : List Int) (lo hi den : Nat)
    (hden : 0 < den) (hlo_lt : lo < hi) (w : SosWitnessI)
    (hchk : checkSosI (polyMobiusIntervalI H lo hi den) w = true) :
    ∀ u : ℝ, (lo : ℝ) / (den : ℝ) ≤ u → u ≤ (hi : ℝ) / (den : ℝ) → 0 ≤ polyEvalR H u := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hlo_lt_hi : (lo : ℝ) / (den : ℝ) < (hi : ℝ) / (den : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlo_lt) hdenR
  have hhalf : ∀ t : ℝ, (lo : ℝ) / (den : ℝ) ≤ t → t < (hi : ℝ) / (den : ℝ) → 0 ≤ polyEvalR H t := by
    intro t htlo hthi
    let y : ℝ := (t - (lo : ℝ) / (den : ℝ)) / ((hi : ℝ) / (den : ℝ) - t)
    have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have hsos := checkSosI_sound _ w hchk y hy_nn
    rw [polyEvalR_mobiusIntervalI H lo hi den hden hy_nn] at hsos
    have ht_eq : ((lo : ℝ) + (hi : ℝ) * y) / ((den : ℝ) * (1 + y)) = t := by
      have h1y : 1 + y ≠ 0 := by linarith
      have hsub : (hi : ℝ) / (den : ℝ) - t ≠ 0 := by linarith
      have hsub2 : (hi : ℝ) - t * (den : ℝ) ≠ 0 := by
        have := (lt_div_iff₀ hdenR).mp hthi; linarith
      rw [div_eq_iff (mul_ne_zero hdenR.ne' h1y)]
      dsimp only [y]; field_simp [hdenR.ne', hsub, hsub2, h1y]; ring
    rw [ht_eq] at hsos
    exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos hdenR (by linarith)) _)
  intro u hlo hhi
  by_cases hlt : u < (hi : ℝ) / (den : ℝ)
  · exact hhalf u hlo hlt
  · have hueq : u = (hi : ℝ) / (den : ℝ) := le_antisymm hhi (not_lt.mp hlt)
    by_contra hneg; push Not at hneg
    have hcont := (continuous_polyEvalR H).continuousAt (x := u)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-polyEvalR H u) (by linarith)
    let step : ℝ := min (δ / 2) (((hi : ℝ) / (den : ℝ) - (lo : ℝ) / (den : ℝ)) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
    have hstep_ltδ : step < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hstep_le : step ≤ (hi : ℝ) / (den : ℝ) - (lo : ℝ) / (den : ℝ) :=
      (min_le_right _ _).trans (by linarith)
    let u' : ℝ := u - step
    have hdist : dist u' u < δ := by
      rw [Real.dist_eq, show u' - u = -step by dsimp only [u']; ring, abs_neg, abs_of_pos hstep_pos]
      exact hstep_ltδ
    have hu'_neg : polyEvalR H u' < 0 := by have := (abs_lt.mp (hδ hdist)).2; linarith
    have hu'_nn : 0 ≤ polyEvalR H u' :=
      hhalf u' (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
    linarith

/-- **Master Modular Soundness Theorem (`hybridCert_sound_modular`)**:
Any pure-integer `HybridTrunc3Pt` certificate passing the modular `decide` checks yields a formal
upper-triangular Hermite bound `γ_d² ≤ gSqNum / gDen` with the exact same matrix signature as
`CohnElkiesCert.checkCeCertI_sound` and `ThreePointCert.threePointCert_sound_modular`. -/
theorem hybridCert_sound_modular (c : HybridCertI) (P3 : Poly3I) (gSqNum gDen : Nat)
    (hmeta : checkHybridMeta c gSqNum gDen = true)
    (hP3_eq : poly3Eq (buildHybridP3I c.d c.aVecs) P3 = true)
    (hdd1 : checkDiagDomFastI (bmonsHyb c.d3).length c.Ms1 c.Vs1 = true)
    (hdd2 : (if c.hasS2Gram then checkDiagDomFastI (bmonsHyb (c.d3 - 1)).length c.Ms2 c.Vs2 else true) = true)
    (hsos3 : checkHybridSos3 c P3 = true)
    (hxmx : checkHybridXmx c = true)
    (h2pt : checkHybrid2Pt c = true)
    (hbins : ∀ b : Nat, b < c.gamNums.length →
      checkHybridBin c (buildLaguerreComb c.d false c.a)
        (polyScaleArgDenomI (buildP3X0I c.aVecs) c.tau0Num c.tau0Den (2 * c.d3 - 1))
        (polyScaleArgDenomI (buildP3DiagI c.d false c.aVecs) c.tau0Num c.tau0Den (2 * c.d3 - 1))
        b = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gSqNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkHybridMeta at hmeta
  simp only [] at hmeta
  set M := c.gamNums.length
  split at hmeta
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd3, hd3_1⟩, htau0N⟩, htau0D⟩, heDen⟩, hrIdxPos⟩, hrIdxM⟩,
        hJpos⟩, hJM⟩, hr2N⟩, hr2D⟩, hscP⟩, hscQ⟩, hp3Mul⟩, hprMult⟩, hgamDen⟩, hubDen⟩, hrDen⟩,
        hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩,
        heNumsLen⟩, hubNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hbCapsLen⟩, haCapsLen⟩
    have hd2 : 2 ≤ c.d := by omega
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    set eM := c.eNums.getD M 0
    set eR := c.eNums.getD c.rIdx 0
    split at hmeta
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨⟨⟨⟨he0, heJ⟩, hr2Eq⟩, heM_lt4⟩, heInc⟩, hrAnti⟩, heM_welchN⟩
      set P2 := buildLaguerreComb c.d false c.a
      set Q2 := buildLaguerreComb c.d true c.a
      set P0 := P2.headD 0
      set Q0 := Q2.headD 0
      set p30 := buildP3ZeroI c.aVecs
      set p3X0 := buildP3X0I c.aVecs
      set p3XX := buildP3DiagI c.d false c.aVecs
      set Ds := 2 * c.d3 - 1
      split at hmeta
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0 hmeta
        rcases hPQ0 with ⟨⟨⟨⟨hP0_pos, hQ0_pos⟩, hp30_nn⟩, hp3X0_len⟩, hp3XX_len⟩
        rcases hmeta with ⟨⟨⟨⟨⟨hokExps, hokBCaps⟩, hokACaps⟩, hkapEmptyN⟩, hokKapShort⟩, hboundNat⟩
        -- Unpack modular 2pt, P3, SOS3 checks
        have hP3_def : buildHybridP3I c.d c.aVecs = P3 := (poly3Eq_iff _ _).mp hP3_eq
        unfold checkHybridSos3 at hsos3
        have hsos3Eq := poly3TEq_sound hsos3
        unfold checkHybrid2Pt at h2pt
        simp only [Bool.and_eq_true] at h2pt
        rcases h2pt with ⟨⟨hchkP, hchkQR⟩, hchkQL⟩
        -- Basic positive casts in ℝ
        have htau0NR : (0 : ℝ) < (c.tau0Num : ℝ) := by exact_mod_cast htau0N
        have htau0DR : (0 : ℝ) < (c.tau0Den : ℝ) := by exact_mod_cast htau0D
        have heDenR : (0 : ℝ) < (c.eDen : ℝ) := by exact_mod_cast heDen
        have hr2DR : (0 : ℝ) < (c.r2Den : ℝ) := by exact_mod_cast hr2D
        have hgamDenR : (0 : ℝ) < (c.gamDen : ℝ) := by exact_mod_cast hgamDen
        have hubDenR : (0 : ℝ) < (c.ubDen : ℝ) := by exact_mod_cast hubDen
        have hrDenR : (0 : ℝ) < (c.rDen : ℝ) := by exact_mod_cast hrDen
        have hprMultR : (0 : ℝ) < (c.prMult : ℝ) := by exact_mod_cast hprMult
        have hp3MulR : (0 : ℝ) < (c.p3Mul : ℝ) := by exact_mod_cast hp3Mul
        set tDen : Nat := c.tau0Den * c.eDen
        have htDen : 0 < tDen := Nat.mul_pos htau0D heDen
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        let τ0 : ℝ := (c.tau0Num : ℝ) / (c.tau0Den : ℝ)
        have hτ0_pos : 0 < τ0 := div_pos htau0NR htau0DR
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
        have hE_mono : StrictMono E := fun i j hij =>
          div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by
          dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEJ : E ⟨c.J, by omega⟩ = 2 := by
          dsimp only [E]; rw [heJ]; push_cast; field_simp [heDenR.ne']
        have hEr_eq : E ⟨c.rIdx, by omega⟩ = (c.r2Num : ℝ) / (c.r2Den : ℝ) := by
          dsimp only [E]
          rw [div_eq_div_iff heDenR.ne' hr2DR.ne']
          have hcast : ((c.r2Num * c.eDen : Nat) : ℝ) = ((eR * c.r2Den : Nat) : ℝ) := by exact_mod_cast hr2Eq
          push_cast at hcast; linarith
        have heR_gt : c.eDen < eR := by
          have := heNums_lt 0 c.rIdx hrIdxPos (by omega); rw [he0] at this; exact this
        have hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4 := by
          dsimp only [E]; rw [div_lt_iff₀ heDenR]
          have : (eM : ℝ) < ((4 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_lt4
          push_cast at this; linarith
        have hEM_welch : (c.d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1 := by
          dsimp only [E, zubC]
          have heM_gt2 : 2 * c.eDen < eM := by
            have := heNums_lt c.J M hJM (Nat.lt_succ_self M); rw [heJ] at this; exact this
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
        -- Step heights `g`, budget `κ`, and Zubrilina cap bounds
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, c.J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hb₁ hle; dsimp only [g]
          refine div_le_div_of_nonneg_right ?_ hrDenR.le
          have hdrop := isAntitoneList_le hrAnti (i := b₁.val - c.J) (j := b₂.val - c.J)
            (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
          rw [getD_drop, getD_drop, Nat.add_sub_cancel' hb₁, Nat.add_sub_cancel' (hb₁.trans hle)] at hdrop
          exact_mod_cast hdrop
        let κ : ℝ := (c.kappaNum : ℝ) / (c.rDen : ℝ)
        have hκ_nn : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_diff_eq : ∀ b : Fin M, c.J ≤ b.val →
            g b - gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b hbJ; dsimp only [g, gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 := by
              have hdrop := isAntitoneList_le hrAnti (i := b.val - c.J) (j := b.val + 1 - c.J)
                (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
              rw [getD_drop, getD_drop, Nat.add_sub_cancel' hbJ, Nat.add_sub_cancel' (by omega)] at hdrop
              exact hdrop
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        have hBCap_le : ∀ (idx : Nat) (_hidx : idx < M - c.J),
            zubB c.d (E ⟨c.J + idx + 1, by omega⟩) ≤ c.bCaps.getD idx 0 := by
          intro idx hidx
          have hchkB := allRange_true hokBCaps idx hidx
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkBCap_sound hd1 heDen hs_gt2 hchkB
        have hACap_le : ∀ (j : Nat) (_hj : j < c.J) (idx : Nat) (_hidx : idx < M - c.J),
            zubA c.d (E ⟨j + 1, by omega⟩) (E ⟨c.J + idx + 1, by omega⟩) ≤
              (c.aCaps.getD j []).getD idx 0 := by
          intro j hj idx hidx
          have hrow := allRange_true hokACaps j hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hrow
          have hchkA := allRange_true hrow.2 idx hidx
          have ha_pos : 0 < c.eNums.getD (j + 1) 0 := by
            have := heNums_lt 0 (j + 1) (by omega) (by omega); rw [he0] at this; omega
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkACap_sound hd2 heDen ha_pos hs_gt2 (hBCap_le idx hidx) hchkA
        have hreindex_tail : ∀ (F : Fin M → ℝ),
            (∑ b : Fin M, if c.J ≤ b.val then F b else 0) =
              ∑ idx : Fin (M - c.J), F ⟨c.J + idx.val, by omega⟩ := by
          intro F; rw [← Finset.sum_filter]
          refine Finset.sum_bij'
            (fun (b : Fin M) hb => ⟨b.val - c.J, by have := (Finset.mem_filter.mp hb).2; omega⟩)
            (fun idx _ => ⟨c.J + idx.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro idx _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          · intro b hb; have := (Finset.mem_filter.mp hb).2; ext; dsimp; omega
          · intro idx _; ext; dsimp; omega
          · intro b hb; have := (Finset.mem_filter.mp hb).2; congr 1; ext; dsimp; omega
        have hκ_empty : zubKappaEmpty c.d c.J E g ≤ κ := by
          unfold zubKappaEmpty; rw [hreindex_tail]
          have hstep :
              (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - gExt g (c.J + idx.val + 1)) *
                    (zubB c.d (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hBCap_le idx.val idx.isLt)
              (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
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
          rw [hsum_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hkapEmptyN) hrDenR.le
        have hκ_short : ∀ j : Fin M, j.val < c.J → zubKappaShort c.d c.J E g j ≤ κ := by
          intro j hj
          have hkapJ := allRange_true hokKapShort j.val hj
          simp only [decide_eq_true_eq] at hkapJ
          unfold zubKappaShort; rw [hreindex_tail]
          have hstep :
              g j + (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - gExt g (c.J + idx.val + 1)) *
                    (zubA c.d (E j.succ) (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                g j + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) := by
            refine add_le_add (le_refl (g j)) (Finset.sum_le_sum fun idx _ => ?_)
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hACap_le j.val hj idx.val idx.isLt)
              (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
          refine hstep.trans ?_
          have hsum_eq :
              g j + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) =
                ((c.rNums.getD j.val 0 + sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) *
                      (c.aCaps.getD j.val []).getD idx 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [g]
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hkapJ) hrDenR.le
        -- 1D Laguerre polynomial setup
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P2 u := fun u => by
          rw [polyEvalR_buildLaguerreComb hd1 false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q2 u := fun u => by
          rw [polyEvalR_buildLaguerreComb hd1 true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P2 0 = (P0 : ℝ) := polyEvalR_zero P2
        have hQ0_val : polyEvalR Q2 0 = (Q0 : ℝ) := polyEvalR_zero Q2
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        let tauM : ℝ := τ0 * E ⟨M, Nat.lt_succ_self M⟩
        have htauM_eq : tauM = ((c.tau0Num * eM : Nat) : ℝ) / (tDen : ℝ) := by
          dsimp only [tauM, τ0, E, tDen]; push_cast; field_simp [htau0DR.ne', heDenR.ne']; ring
        -- 1D Tail `P₂(u) ≤ 0` for `u ≥ tauM`
        have hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu; rw [hP_eq u]
          let y : ℝ := (u - tauM) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleI P2 (c.tau0Num * eM) tDen c.scP htDen y] at hsos
          have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scP : ℝ) * y) / (tDen : ℝ) = u := by
            dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hneg : 0 ≤ -(polyEvalR P2 u) := by
            have : 0 ≤ (tDen : ℝ) ^ (P2.length - 1) * (-polyEvalR P2 u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this (pow_pos htDenR _)
          linarith
        -- 1D Dual `Q₂(u) ≥ 0` for `u ≥ 0`
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu; rw [hQ_eq u]
          by_cases hu_ge : tauM ≤ u
          · let y : ℝ := (u - tauM) / (c.scQ : ℝ)
            have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleI Q2 (c.tau0Num * eM) tDen c.scQ htDen y] at hsos
            have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scQ : ℝ) * y) / (tDen : ℝ) = u := by
              dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htDenR _)
          · have hu_lt : u < tauM := not_le.mp hu_ge
            let t : ℝ := u / (tauM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusLeftI Q2 (c.tau0Num * eM) tDen htDen ht_nn] at hsos
            have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) * t) / ((tDen : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have h1 : (((c.tau0Num * eM : Nat) : ℝ) * t) / ((tDen : ℝ) * (1 + t)) = tauM * t / (1 + t) := by
                rw [htauM_eq]; field_simp [htDenR.ne', h1t]
              rw [h1, div_eq_iff h1t]; dsimp only [t]; field_simp [show tauM - u ≠ 0 by linarith]; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDenR (by linarith)) _)
        -- 3-point nonpositivity `h3_off` from `hsos3Eq` + `hdd1` + `hdd2`
        let aFuncs := aVecsToFuncs c.aVecs
        have h3_off : ∀ u v t : ℝ,
            1 ≤ u → u ≤ E ⟨c.rIdx, by omega⟩ →
            1 ≤ v → v ≤ E ⟨c.rIdx, by omega⟩ →
            t ^ 2 ≤ u * v → 1 ≤ u + v - 2 * t → 1 ≤ u + v + 2 * t →
            evalHybridP3 c.d aFuncs u v t ≤ 0 := by
          intro u v t hu1 huR hv1 hvR hcs hsub hadd
          rw [hEr_eq] at huR hvR
          have hP3_eval : evalHybridP3 c.d aFuncs u v t =
              poly3EvalR P3 ((2 * u - 3) + (2 * v - 3)) ((2 * u - 3) * (2 * v - 3)) t := by
            rw [← hP3_def]; exact (poly3EvalR_buildHybridP3I c.d c.aVecs u v t).symm
          rw [hP3_eval]
          set x : ℝ := 2 * u - 3
          set y : ℝ := 2 * v - 3
          set s1 : ℝ := x + y
          set s2 : ℝ := x * y
          have heval := congrArg (fun p => poly3TEvalR p s1 s2 t) hsos3Eq
          rw [poly3TEvalR_fromPoly, poly3EvalR_scale] at heval
          have hu_r : (c.r2Den : ℝ) * u ≤ (c.r2Num : ℝ) := by linarith [(le_div_iff₀ hr2DR).mp huR]
          have hv_r : (c.r2Den : ℝ) * v ≤ (c.r2Num : ℝ) := by linarith [(le_div_iff₀ hr2DR).mp hvR]
          have hpart1_nn : 0 ≤ poly3EvalR hybPart1 s1 s2 t := by
            simp only [hybPart1, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, s2, x, y]; nlinarith [sq_nonneg (x - y)]
          have hw2_nn : 0 ≤ poly3EvalR hybW2 s1 s2 t := by
            simp only [hybW2, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, s2, x, y]; nlinarith [mul_nonneg (show 0 ≤ u - 1 by linarith) (show 0 ≤ v - 1 by linarith)]
          have hw3_nn : 0 ≤ poly3EvalR hybW3 s1 s2 t := by
            simp only [hybW3, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, x, y]; linarith
          have hw4_nn : 0 ≤ poly3EvalR hybW4 s1 s2 t := by
            simp only [hybW4, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, s2, x, y]; nlinarith
          have hw5_nn : 0 ≤ poly3EvalR hybW5 s1 s2 t := by
            simp only [hybW5, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, x, y]; linarith
          have hw6_nn : 0 ≤ poly3EvalR (hybW6 c.r2Num c.r2Den) s1 s2 t := by
            simp only [hybW6, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, s2, x, y]
            nlinarith [mul_nonneg (show 0 ≤ (c.r2Num : ℝ) - (c.r2Den : ℝ) * u by linarith)
              (show 0 ≤ (c.r2Num : ℝ) - (c.r2Den : ℝ) * v by linarith)]
          have hw7_nn : 0 ≤ poly3EvalR (hybW7 c.r2Num c.r2Den) s1 s2 t := by
            simp only [hybW7, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, x, y]; linarith
          have hw8_nn : 0 ≤ poly3EvalR hybW8 s1 s2 t := by
            simp only [hybW8, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, x, y]; linarith
          have hw9_nn : 0 ≤ poly3EvalR (hybW9 c.r2Num c.r2Den) s1 s2 t := by
            simp only [hybW9, poly3EvalR_fromTerms, poly3EvalR, evalExp3, pow_zero, pow_one, mul_one, one_mul, add_zero]
            push_cast; dsimp only [s1, s2, x, y]
            have h1 : 0 ≤ (u - 1) * ((c.r2Num : ℝ) - (c.r2Den : ℝ) * u) :=
              mul_nonneg (by linarith) (by linarith)
            have h2 : 0 ≤ (v - 1) * ((c.r2Num : ℝ) - (c.r2Den : ℝ) * v) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith
          have hm1_nn : 0 ≤ poly3TEvalR (gramToTrie (bmonsHyb c.d3) c.Ms1) s1 s2 t := by
            rw [(gramToTrie_props (bmonsHyb c.d3) c.Ms1 s1 s2 t).2]
            exact checkDiagDomFastI_sound _ c.Ms1 c.Vs1 hdd1
              (fun i => evalExp3 ((bmonsHyb c.d3).getD i.val ⟨0, 0, 0⟩) s1 s2 t)
          have htS2p0_nn : 0 ≤ poly3TEvalR (if c.hasS2Gram then gramToTrie (bmonsHyb (c.d3 - 1)) c.Ms2
              else sumSqColsTrie (bmonsHyb (c.d3 - 1)) c.s2p0) s1 s2 t := by
            cases hflag : c.hasS2Gram
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t
            · simp only [↓reduceIte]
              rw [hflag] at hdd2; simp only [↓reduceIte] at hdd2
              rw [(gramToTrie_props (bmonsHyb (c.d3 - 1)) c.Ms2 s1 s2 t).2]
              exact checkDiagDomFastI_sound _ c.Ms2 c.Vs2 hdd2
                (fun i => evalExp3 ((bmonsHyb (c.d3 - 1)).getD i.val ⟨0, 0, 0⟩) s1 s2 t)
          have hrhs_nn : 0 ≤ (((-(c.prMult : Int) : Int) : ℝ)) * poly3EvalR P3 s1 s2 t := by
            rw [heval]
            have hwf_m1 : (gramToTrie (bmonsHyb c.d3) c.Ms1).wf :=
              (gramToTrie_props (bmonsHyb c.d3) c.Ms1 0 0 0).1
            have hstep : ∀ {a b : Poly3T}, a.wf → 0 ≤ poly3TEvalR a s1 s2 t →
                b.wf ∧ 0 ≤ poly3TEvalR b s1 s2 t →
                (poly3TMerge a b).wf ∧ 0 ≤ poly3TEvalR (poly3TMerge a b) s1 s2 t :=
              fun ha h1 ⟨hb, h2⟩ =>
                ⟨poly3TMerge_wf ha hb, by rw [poly3TEvalR_merge ha hb]; exact add_nonneg h1 h2⟩
            have hmul1 : ∀ {w : Poly3I} {p : Poly3T},
                0 ≤ poly3EvalR w s1 s2 t → 0 ≤ poly3TEvalR p s1 s2 t →
                0 ≤ poly3TEvalR (poly3TMulPoly w p) s1 s2 t := fun hw hp => by
              rw [poly3TEvalR_mulPoly]; exact mul_nonneg hw hp
            have hmul2 : ∀ {w1 w2 : Poly3I} {p : Poly3T},
                0 ≤ poly3EvalR w1 s1 s2 t → 0 ≤ poly3EvalR w2 s1 s2 t → 0 ≤ poly3TEvalR p s1 s2 t →
                0 ≤ poly3TEvalR (poly3TMulPoly (poly3Mul w1 w2) p) s1 s2 t := fun hw1 hw2 hp => by
              rw [poly3TEvalR_mulPoly, poly3EvalR_mul]; exact mul_nonneg (mul_nonneg hw1 hw2) hp
            exact (
              hstep hwf_m1 hm1_nn <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw2_nn htS2p0_nn) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw2_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw3_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw3_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw4_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw4_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw5_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw5_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw6_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw6_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw7_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw7_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw8_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul2 hw8_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)) <|
              hstep (poly3TMulPoly_wf _ _) (hmul1 hw9_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t))
                ⟨poly3TMulPoly_wf _ _, hmul2 hw9_nn hpart1_nn (poly3TEvalR_sumSqColsTrie_nonneg _ _ s1 s2 t)⟩).2
          have hneg : 0 ≤ -poly3EvalR P3 s1 s2 t := by
            have : 0 ≤ (c.prMult : ℝ) * (-poly3EvalR P3 s1 s2 t) := by
              push_cast at hrhs_nn; linarith
            exact nonneg_of_mul_nonneg_right this hprMultR
          linarith
        -- Antipodal nonpositivity `h3_xmx` from `hxmx`
        have h3_xmx : ∀ s : ℝ, 1 ≤ s → s ≤ E ⟨c.rIdx, by omega⟩ →
            evalHybridP3 c.d aFuncs s s (-s) ≤ 0 := by
          intro s hs1 hsR
          unfold checkHybridXmx at hxmx
          have hnn := polyEvalR_nonneg_on_interval_of_mobius
            (polyScaleI (-1) (buildP3DiagI c.d true c.aVecs)) c.eDen eR c.eDen heDen heR_gt c.wXmx hxmx s
            (by rw [div_self heDenR.ne']; exact hs1) hsR
          rw [polyEvalR_scale, polyEvalR_buildP3DiagI hd3 true c.aVecs s] at hnn
          simp only [↓reduceIte, Int.cast_neg, Int.cast_one] at hnn
          linarith
        -- Shared per-bin exponential helper
        have hexp_bin : ∀ (b : Fin M),
            let lo := c.tau0Num * c.eNums.getD b.val 0
            Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) ≤ (c.ubNums.getD b.val 0 : ℝ) / (c.ubDen : ℝ) ∧
            ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) ≤ g b := by
          intro b lo
          have hexp_b := allRange_true hokExps b.val b.isLt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp_b
          rcases hexp_b with ⟨hbinR, hbinUb⟩
          set xDen : Nat := 2 * tDen * c.expSplit
          have hxDen : 0 < xDen := Nat.mul_pos (Nat.mul_pos (by norm_num) htDen) hexpSplit
          have hexpSpec := expSeriesNumDen_le_exp lo xDen c.expTerms hxDen hexpTerms
          set eN : Nat := (expSeriesNumDen lo xDen c.expTerms).1
          set eD : Nat := (expSeriesNumDen lo xDen c.expTerms).2
          have heD_pos : (0 : ℝ) < (eD : ℝ) := by exact_mod_cast hexpSpec.1
          have hpow_exp : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ Real.exp (((lo : ℝ) / (tDen : ℝ)) / 2) := by
            have h1 : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ (Real.exp ((lo : ℝ) / (xDen : ℝ))) ^ c.expSplit :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) heD_pos.le) hexpSpec.2 c.expSplit
            refine h1.trans_eq ?_
            rw [← Real.exp_nat_mul]; congr 1
            dsimp only [xDen]
            have hexpSplitR : (c.expSplit : ℝ) ≠ 0 := by exact_mod_cast hexpSplit.ne'
            push_cast; field_simp [htDenR.ne', hexpSplitR]
          have hinv_exp : ∀ (A B : ℝ), 0 ≤ A → 0 < B →
              A * (eD : ℝ) ^ c.expSplit ≤ B * (eN : ℝ) ^ c.expSplit →
              (A / B) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) ≤ 1 := by
            intro A B hA hB hAB
            have hdiv : A / B ≤ ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
              rw [div_pow, div_le_div_iff₀ hB (pow_pos heD_pos _)]; linarith
            have hmul := mul_le_mul_of_nonneg_right (hdiv.trans hpow_exp)
              (Real.exp_pos (-((lo : ℝ) / (tDen : ℝ)) / 2)).le
            refine hmul.trans_eq ?_
            rw [← Real.exp_add]; have : ((lo : ℝ) / (tDen : ℝ)) / 2 + -((lo : ℝ) / (tDen : ℝ)) / 2 = 0 := by ring
            rw [this, Real.exp_zero]
          constructor
          · have hcast : (c.ubDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤ (c.ubNums.getD b.val 0 : ℝ) * (eN : ℝ) ^ c.expSplit := by
              have h' : ((c.ubDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                  ((c.ubNums.getD b.val 0 * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinUb
              push_cast at h'; exact h'
            by_cases hub0 : c.ubNums.getD b.val 0 = 0
            · have heDpow : 0 < (eD : ℝ) ^ c.expSplit := pow_pos heD_pos _
              rw [hub0] at hcast; simp only [Nat.cast_zero, zero_mul] at hcast
              nlinarith
            · have hubPos : (0 : ℝ) < (c.ubNums.getD b.val 0 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hub0)
              have h1 := hinv_exp (c.ubDen : ℝ) (c.ubNums.getD b.val 0 : ℝ) hubDenR.le hubPos hcast
              rw [div_mul_eq_mul_div, div_le_one hubPos] at h1
              rw [le_div_iff₀ hubDenR]; linarith
          · dsimp only [g]
            have hcast :
                (c.gamNums.getD b.val 0 : ℝ) * (c.rDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤
                  (c.rNums.getD b.val 0 : ℝ) * (c.gamDen : ℝ) * (eN : ℝ) ^ c.expSplit := by
              have h' : ((c.gamNums.getD b.val 0 * c.rDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                  ((c.rNums.getD b.val 0 * c.gamDen * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinR
              push_cast at h'; exact h'
            have hdiv : (c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ) ≤
                ((c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)) * ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
              rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hgamDenR (mul_pos hrDenR (pow_pos heD_pos _))]
              linarith
            have hmul := mul_le_mul_of_nonneg_right
              (hdiv.trans (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)))
              (Real.exp_pos (-((lo : ℝ) / (tDen : ℝ)) / 2)).le
            refine hmul.trans_eq ?_
            rw [mul_assoc, ← Real.exp_add]
            have : ((lo : ℝ) / (tDen : ℝ)) / 2 + -((lo : ℝ) / (tDen : ℝ)) / 2 = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        -- Helper: common bin setup
        set p3X0u := polyScaleArgDenomI p3X0 c.tau0Num c.tau0Den Ds
        set p3XXu := polyScaleArgDenomI p3XX c.tau0Num c.tau0Den Ds
        have hbin_Hb_nn : ∀ (b : Fin M) (s : ℝ), E b.castSucc ≤ s → s ≤ E b.succ →
            0 ≤ polyEvalR (hybridBinPolyI c P2 p3X0u p3XXu b.val) (τ0 * s) := by
          intro b s hlo hhi
          have hchkB := hbins b.val b.isLt
          unfold checkHybridBin at hchkB
          have hlo_lt_hi : c.tau0Num * c.eNums.getD b.val 0 < c.tau0Num * c.eNums.getD (b.val + 1) 0 :=
            Nat.mul_lt_mul_of_pos_left (heNums_lt b.val (b.val + 1) (by omega) (by omega)) htau0N
          have htauLo : τ0 * E b.castSucc = ((c.tau0Num * c.eNums.getD b.val 0 : Nat) : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have htauHi : τ0 * E b.succ = ((c.tau0Num * c.eNums.getD (b.val + 1) 0 : Nat) : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, tDen, Fin.succ]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          exact polyEvalR_nonneg_on_interval_of_mobius _ _ _ tDen htDen hlo_lt_hi _ hchkB (τ0 * s)
            (by rw [← htauLo]; exact mul_le_mul_of_nonneg_left hlo hτ0_pos.le)
            (by rw [← htauHi]; exact mul_le_mul_of_nonneg_left hhi hτ0_pos.le)
        -- Inner bins `b < rIdx`
        have hH_in : ∀ (b : Fin M), b.val < c.rIdx → ∀ s : ℝ, E b.castSucc ≤ s → s ≤ E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val (τ0 * s)) *
                Real.exp (-(τ0 * s) / 2) +
              2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 * Real.exp (-(τ0 * s) / 2) +
              (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * Real.exp (-(τ0 * s)) ≤ g b := by
          intro b hbr s hlo hhi
          rw [hP_eq (τ0 * s)]
          have hHb := hbin_Hb_nn b s hlo hhi
          unfold hybridBinPolyI at hHb
          have hblt : Nat.blt b.val c.rIdx = true := Nat.blt_eq.mpr hbr
          simp only [hblt, ↓reduceIte] at hHb
          set lo : Nat := c.tau0Num * c.eNums.getD b.val 0
          set u : ℝ := τ0 * s
          let w : ℝ := (u - (lo : ℝ) / (tDen : ℝ)) / 2
          have htauLo : τ0 * E b.castSucc = (lo : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, lo, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have hw_nn : 0 ≤ w := by
            dsimp only [w, u]; rw [← htauLo]
            have := mul_le_mul_of_nonneg_left hlo hτ0_pos.le; linarith
          have hs_nn : 0 ≤ s := by
            have h1 : (1 : ℝ) ≤ E b.castSucc := by
              rw [← hE0]; exact hE_mono.monotone (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) ≤ b.castSucc from Nat.zero_le _)
            linarith
          have hs_arg : (c.tau0Den : ℝ) * u / (c.tau0Num : ℝ) = s := by
            dsimp only [u, τ0]; field_simp [htau0NR.ne', htau0DR.ne']
          have hp3X0u_eval : polyEvalR p3X0u u = (c.tau0Num : ℝ) ^ Ds * evalHybridP3 c.d aFuncs s 0 0 := by
            rw [polyEvalR_scaleArgDenomI p3X0 c.tau0Num c.tau0Den Ds htau0N hp3X0_len u, hs_arg,
              polyEvalR_buildP3X0I c.d c.aVecs s]
          have hp3XXu_eval : polyEvalR p3XXu u = (c.tau0Num : ℝ) ^ Ds * evalHybridP3 c.d aFuncs s s s := by
            rw [polyEvalR_scaleArgDenomI p3XX c.tau0Num c.tau0Den Ds htau0N hp3XX_len u, hs_arg,
              polyEvalR_buildP3DiagI hd3 false c.aVecs s]
            simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          rw [polyEvalR_add, polyEvalR_add, polyEvalR_scale, polyEvalR_scale, polyEvalR_scale,
            polyEvalR_add, polyEvalR_scale, polyEvalR_scale, polyEvalR_mul,
            polyEvalR_polyQpm4I lo tDen htDen true u, polyEvalR_polyQpm4I lo tDen htDen false u,
            hp3X0u_eval, hp3XXu_eval] at hHb
          simp only [↓reduceIte, Bool.false_eq_true] at hHb
          set tp4 : ℝ := 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
          set tm4 : ℝ := 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24
          have hfac_pos : (0 : ℝ) < 384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ) * (c.ubDen : ℝ) * (c.tau0Num : ℝ) ^ Ds := by
            positivity
          have hHb_fac :
              (384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ) * (c.ubDen : ℝ) * (c.tau0Num : ℝ) ^ Ds) *
                (((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * tp4 -
                  (polyEvalR P2 u + 2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 +
                    (c.p3Mul : ℝ) * ((c.ubNums.getD b.val 0 : ℝ) / (c.ubDen : ℝ)) *
                      evalHybridP3 c.d aFuncs s s s * tm4)) ≥ 0 := by
            push_cast at hHb
            have htDen_cast : ((c.tau0Den : ℝ) * (c.eDen : ℝ)) = (tDen : ℝ) := by dsimp only [tDen]; push_cast; rfl
            rw [htDen_cast] at hHb
            have hDs_eq : (c.tau0Num : ℝ) ^ (2 * c.d3 - 1) = (c.tau0Num : ℝ) ^ Ds := rfl
            rw [hDs_eq] at hHb
            have heq :
                (384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ) * (c.ubDen : ℝ) * (c.tau0Num : ℝ) ^ Ds) *
                  (((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * tp4 -
                    (polyEvalR P2 u + 2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 +
                      (c.p3Mul : ℝ) * ((c.ubNums.getD b.val 0 : ℝ) / (c.ubDen : ℝ)) *
                        evalHybridP3 c.d aFuncs s s s * tm4)) =
                (c.gamNums.getD b.val 0 : ℝ) * (c.ubDen : ℝ) * (c.tau0Num : ℝ) ^ Ds * (384 * (tDen : ℝ) ^ 4 * tp4) +
                (-(384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ) * (c.ubDen : ℝ)) *
                  ((c.tau0Num : ℝ) ^ Ds * polyEvalR P2 u +
                    2 * (c.p3Mul : ℝ) * ((c.tau0Num : ℝ) ^ Ds * evalHybridP3 c.d aFuncs s 0 0)) +
                  -((c.gamDen : ℝ) * (c.p3Mul : ℝ) * (c.ubNums.getD b.val 0 : ℝ)) *
                    ((c.tau0Num : ℝ) ^ Ds * evalHybridP3 c.d aFuncs s s s * (384 * (tDen : ℝ) ^ 4 * tm4))) := by
              field_simp [hgamDenR.ne', hubDenR.ne']; ring
            rw [heq]; exact hHb
          have hinner := nonneg_of_mul_nonneg_right hHb_fac hfac_pos
          have hdiag_nn : 0 ≤ evalHybridP3 c.d aFuncs s s s := evalHybridP3_diag_nonneg hd3 aFuncs hs_nn
          have hexp_u_le : Real.exp (-u / 2) ≤ ((c.ubNums.getD b.val 0 : ℝ) / (c.ubDen : ℝ)) * tm4 := by
            have hsplit : Real.exp (-u / 2) = Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) * Real.exp (-w) := by
              rw [← Real.exp_add]; congr 1; dsimp only [w]; ring
            rw [hsplit]
            exact mul_le_mul (hexp_bin b).1 (exp_neg_le_taylor4 hw_nn) (Real.exp_pos _).le
              (div_nonneg (Nat.cast_nonneg _) hubDenR.le)
          have hterm3_le : (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * Real.exp (-u / 2) ≤
              (c.p3Mul : ℝ) * ((c.ubNums.getD b.val 0 : ℝ) / (c.ubDen : ℝ)) * evalHybridP3 c.d aFuncs s s s * tm4 := by
            have h1 := mul_le_mul_of_nonneg_left hexp_u_le (mul_nonneg hp3MulR.le hdiag_nn)
            linarith
          have htp4_le : ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * tp4 ≤
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp w :=
            mul_le_mul_of_nonneg_left (taylor4_le_exp hw_nn) (div_nonneg (Nat.cast_nonneg _) hgamDenR.le)
          have hcomb_le :
              polyEvalR P2 u + 2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 +
                (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * Real.exp (-u / 2) ≤
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp w := by linarith
          have hmul := mul_le_mul_of_nonneg_right hcomb_le (Real.exp_pos (-u / 2)).le
          have hlhs_eq :
              (polyEvalR P2 u + 2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 +
                (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * Real.exp (-u / 2)) * Real.exp (-u / 2) =
              polyEvalR P2 u * Real.exp (-u / 2) +
                2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 * Real.exp (-u / 2) +
                (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * Real.exp (-u) := by
            have hexp2 : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
              rw [← Real.exp_add]; congr 1; ring
            calc _ = polyEvalR P2 u * Real.exp (-u / 2) +
                    2 * (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s 0 0 * Real.exp (-u / 2) +
                    (c.p3Mul : ℝ) * evalHybridP3 c.d aFuncs s s s * (Real.exp (-u / 2) * Real.exp (-u / 2)) := by ring
              _ = _ := by rw [hexp2]
          have hrhs_eq :
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp w * Real.exp (-u / 2) =
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [w]; ring
          rw [hlhs_eq, hrhs_eq] at hmul
          exact hmul.trans (hexp_bin b).2
        -- Outer bins `rIdx ≤ b`
        have hH_out : ∀ (b : Fin M), c.rIdx ≤ b.val → ∀ s : ℝ, E b.castSucc ≤ s → s ≤ E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val (τ0 * s)) *
              Real.exp (-(τ0 * s) / 2) ≤ g b := by
          intro b hbr s hlo hhi
          rw [hP_eq (τ0 * s)]
          have hHb := hbin_Hb_nn b s hlo hhi
          unfold hybridBinPolyI at hHb
          have hblt : Nat.blt b.val c.rIdx = false := by
            cases h : Nat.blt b.val c.rIdx
            · rfl
            · exact absurd (Nat.blt_eq.mp h) (by omega)
          simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hHb
          set lo : Nat := c.tau0Num * c.eNums.getD b.val 0
          set u : ℝ := τ0 * s
          let w : ℝ := (u - (lo : ℝ) / (tDen : ℝ)) / 2
          have htauLo : τ0 * E b.castSucc = (lo : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, lo, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have hw_nn : 0 ≤ w := by
            dsimp only [w, u]; rw [← htauLo]
            have := mul_le_mul_of_nonneg_left hlo hτ0_pos.le; linarith
          rw [polyEvalR_add, polyEvalR_scale, polyEvalR_scale, polyEvalR_polyQpm4I lo tDen htDen true u] at hHb
          simp only [↓reduceIte] at hHb
          set tp4 : ℝ := 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
          have hfac_pos : (0 : ℝ) < 384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ) := by positivity
          have hHb_fac :
              (384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ)) *
                (((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * tp4 - polyEvalR P2 u) ≥ 0 := by
            push_cast at hHb
            have htDen_cast : ((c.tau0Den : ℝ) * (c.eDen : ℝ)) = (tDen : ℝ) := by dsimp only [tDen]; push_cast; rfl
            rw [htDen_cast] at hHb
            have heq : (384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ)) *
                  (((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * tp4 - polyEvalR P2 u) =
                (c.gamNums.getD b.val 0 : ℝ) * (384 * (tDen : ℝ) ^ 4 * tp4) +
                -(384 * (tDen : ℝ) ^ 4 * (c.gamDen : ℝ)) * polyEvalR P2 u := by
              field_simp [hgamDenR.ne']; ring
            rw [heq]; exact hHb
          have hinner := nonneg_of_mul_nonneg_right hHb_fac hfac_pos
          have hP_le : polyEvalR P2 u ≤ ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp w := by
            have h1 := mul_le_mul_of_nonneg_left (taylor4_le_exp hw_nn)
              (div_nonneg (Nat.cast_nonneg (c.gamNums.getD b.val 0)) hgamDenR.le)
            dsimp only [tp4] at hinner
            linarith
          have hmul := mul_le_mul_of_nonneg_right hP_le (Real.exp_pos (-u / 2)).le
          have hrhs_eq :
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp w * Real.exp (-u / 2) =
              ((c.gamNums.getD b.val 0 : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [w]; ring
          rw [hrhs_eq] at hmul
          exact hmul.trans (hexp_bin b).2
        -- Invoke master theorem `hybridTrunc3Pt_upperTriangular`!
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := hybridTrunc3Pt_upperTriangular hd3 R hR_upper' hdiag coeffs hτ0_pos
          aFuncs hp3MulR.le hrIdxPos hrIdxM hJpos hJM E hE0 hE_mono hEJ hEM_lt hEM_welch
          g hg_nn hg_anti hκ_nn hκ_empty hκ_short
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hQ_ge h3_off h3_xmx hH_in hH_out hP_tail
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val, ← eval_buildP3ZeroI c.d c.aVecs] at hv_le
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        -- Certify final Hermite bound from `hboundNat`
        set pEff : Nat := (P0.toNat + c.p3Mul * p30.toNat) * c.rDen + 2 * (2 ^ c.d - 1) * c.kappaNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le; exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le; exact_mod_cast this
        have hp30_toNat : ((p30.toNat : Nat) : ℝ) = (p30 : ℝ) := by
          have : (p30.toNat : Int) = p30 := Int.toNat_of_nonneg hp30_nn; exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + (c.p3Mul : ℝ) * (p30 : ℝ) + 2 * ((2 ^ c.d - 1 : Nat) : ℝ) * κ) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          dsimp only [pEff, qEff, κ]; push_cast
          rw [hP0_toNat, hQ0_toNat, hp30_toNat]; field_simp [hrDenR.ne', hQ0R.ne']
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + (c.p3Mul : ℝ) * (p30 : ℝ) + 2 * ((2 ^ c.d - 1 : Nat) : ℝ) * κ) / (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gSqNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by linarith [pi_gt_hyb]
          have htau0_pi_le : τ0 / (2 * Real.pi) ≤
              ((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) := by
            dsimp only [τ0]
            have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (c.tau0Num : ℝ) / (c.tau0Den : ℝ))
              (by norm_num : (0 : ℝ) < (31415926 : ℝ) / 5000000) hpi2.le
            refine h1.trans_eq ?_; field_simp [htau0DR.ne']
          have hnatR :
              (c.tau0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (pEff : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
              (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (qEff : ℝ) ^ 2 * (gSqNum : ℝ) ^ c.d := by
            have hcast :
                ((c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gSqNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hboundNat
            push_cast at hcast; exact hcast
          have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
            dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
          have hpow_le :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gSqNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
            have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
            rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden2 : (0 : ℝ) < (qEff : ℝ) ^ 2 := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]; linarith
          have hstep1 :
              (τ0 / (2 * Real.pi)) * ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right htau0_pi_le (by positivity)
          have hstep2 :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (gSqNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd0); linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hmeta
    · simp at hmeta
  · simp at hmeta

#print axioms hybridCert_sound_modular

end HermiteSVP.Bkz.HybridTrunc3PtCert
