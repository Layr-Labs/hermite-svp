module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Multi-Cycle Nested `F_2^k` Flag Sublattice Tower (`S12` `GF(2^k)^×` + Single-Markov `B7`)

Implements the frozen Draft-2 + `S12` flag sublattice tower for the `dim-65` Randomized DGS
Hermite-SVP submission (`40 ≤ k ≤ 65`):

1. **Multi-Cycle Tower Schedules:** Light (`L_f = 11`, `[5, 6]`, `r_rand = [4, 1]`) and Heavy
   (`L_f = 13`, `[4, 4, 5]`, `r_rand = [3, 1, 1]`), with exact cycle-end divisor `levelDivExact`.
2. **`S12` Kernel-Certified Irreducible `F_2[X]` Polynomials (`40 ≤ k ≤ 65`):** All 26 polynomials
   `f_k = X^k + low_u32` from `docs/s12_gf2k_polys.json`, certified irreducible in Lean's kernel
   via Rabin's Irreducibility Criterion (`rabin_irreducible`, `s12_poly_irreducible`, ZERO
   `native_decide`).
3. **`S12` Multiplication Matrix `P_α` & Exact 4-Line Dual Universality:** Invertibility of
   `s12MatrixF2 k low α` for all `α ≠ 0`, exact dual-subspace hit probability
   `(2^{C_m} - 1) / (2^k - 1) ≤ 2^{C_m - k}` (`s12_dual_universality`), and bit-sliced `mod 4`
   equivalence (`bitsliced_mod4_eq`) matching `FlagHashCode.lean`.
4. **Exact Flag Homomorphism `φ_m : M_m → F_2^{a_m}`:** Proves `ker φ_m = 2 M_{m-1}`
   (`flag_hom_ker_eq`), surjectivity (`flagPhi_surjective`), and `(w_1 + w_2)/2 ∈ M_{m-1} ↔
   φ_m(w_1) = φ_m(w_2)` (`flag_hom_eq_iff_half_sum_mem`) across all cycles.
5. **Deterministic Dual-Gaussian Monotonicity (`B7`) & `5 · δ_m` Single-Markov Union Bound:**
   Proves `ρ_{1/r}(M^* \ {0}) ≤ (ρ_{1/r₀}(M^* \ {0}))^{(r/r₀)^2}` (`rho_dual_mono_rpow`),
   the `√2` specialization `rho_dual_sqrt2_le_sq`, expected dual mass under `S12`, and the
   5-subspace union bound `5 · δ_m = 2.5 × 10^{-3}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] public section

namespace Submission.Math.FlagHom

open scoped BigOperators
open Polynomial Matrix

/-! ## Section 1: Multi-Cycle Tower Parameters (`Light` & `Heavy`) -/

/-- Light tower cycle lengths: 2 cycles, `L_f = 11` (`M_5 = 2 M_0`, `M_{11} = 4 M_0`). -/
def lightCycleLens : List Nat := [5, 6]

/-- Light tower random-subspace counts per cycle (`4 + 1 = 5` random subspaces). -/
def lightRRands : List Nat := [4, 1]

/-- Heavy tower cycle lengths: 3 cycles, `L_f = 13` (`M_4 = 2 M_0`, `M_8 = 4 M_0`, `M_{13} = 8 M_0`). -/
def heavyCycleLens : List Nat := [4, 4, 5]

/-- Heavy tower random-subspace counts per cycle (`3 + 1 + 1 = 5` random subspaces). -/
def heavyRRands : List Nat := [3, 1, 1]

/-- Exact cycle-1 codimension steps `c_1` for the Light tower (`40 ≤ k ≤ 65`, OPT-5C `#283`). -/
def lightC1 (k : Nat) : List Nat :=
  if k = 65 then [9, 16, 14, 13, 13]
  else if k = 64 then [8, 15, 14, 14, 13]
  else if k = 63 then [7, 13, 15, 14, 14]
  else if k = 62 then [6, 14, 15, 14, 13]
  else
    let c0 := max (k - 53) 5
    let c1 := max (k - 48) 6
    let c2 := max (k - 48) 6
    let rem := k - (c0 + c1 + c2)
    [c0, c1, c2, rem / 2, rem - rem / 2]

/-- Exact cycle-2 codimension steps `c_2` for the Light tower (`40 ≤ k ≤ 65`). -/
def lightC2 (k : Nat) : List Nat :=
  if k = 65 then [11, 11, 11, 11, 11, 10]
  else if k = 64 then [11, 11, 11, 11, 10, 10]
  else
    let q := k / 6
    let r := k % 6
    List.ofFn (fun i : Fin 6 => if i.val < r then q + 1 else q)

/-- Exact Light coset bit-lengths `a_1..a_{11}` (`a_m = k - c_m`). -/
def buildLightAList (k : Nat) : List Nat :=
  (lightC1 k ++ lightC2 k).map (fun c => k - c)

/-- Exact cycle-1 codimension steps `c_1` for the Heavy tower (`40 ≤ k ≤ 65`, OPT-5C `#283`). -/
def heavyC1 (k : Nat) : List Nat :=
  if k = 65 then [11, 19, 16, 19]
  else
    let c0 := max (k - 53) 6
    let c1 := max (k - 48) 7
    let c2 := max (k - 48) 7
    [c0, c1, c2, k - (c0 + c1 + c2)]

/-- Exact cycle-2 codimension steps `c_2` for the Heavy tower (`40 ≤ k ≤ 65`). -/
def heavyC2 (k : Nat) : List Nat :=
  if k = 65 then [16, 16, 16, 17]
  else
    let q := k / 4
    let r := k % 4
    List.ofFn (fun i : Fin 4 => if i.val < r then q + 1 else q)

/-- Exact cycle-3 codimension steps `c_3` for the Heavy tower (`40 ≤ k ≤ 65`). -/
def heavyC3 (k : Nat) : List Nat :=
  if k = 65 then [13, 13, 13, 13, 13]
  else
    let q := k / 5
    let r := k % 5
    List.ofFn (fun i : Fin 5 => if i.val < r then q + 1 else q)

/-- Exact Heavy coset bit-lengths `a_1..a_{13}` (`a_m = k - c_m`). -/
def buildHeavyAList (k : Nat) : List Nat :=
  (heavyC1 k ++ heavyC2 k ++ heavyC3 k).map (fun c => k - c)

/-- Exact power-of-2 divisor `2^c` at level `m` (doubles at exact cycle ends `M_5 = 2 M_0` Light,
`M_4 = 2 M_0`, `M_8 = 4 M_0` Heavy). -/
def levelDivExact (m : Nat) (cycLens : List Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, ci => 2 ^ ci
    | Lc :: rest, acc, ci =>
      if m < acc + Lc then 2 ^ ci else go rest (acc + Lc) (ci + 1)
  go cycLens 0 0

theorem lightRRands_sum : lightRRands.sum = 5 := rfl
theorem heavyRRands_sum : heavyRRands.sum = 5 := rfl
theorem lightCycleLens_sum : lightCycleLens.sum = 11 := rfl
theorem heavyCycleLens_sum : heavyCycleLens.sum = 13 := rfl

theorem light_cycles_valid (k : Nat) (hk1 : 40 ≤ k) (hk2 : k ≤ 65) :
    (lightC1 k).length = 5 ∧ (lightC2 k).length = 6 ∧
    (lightC1 k).sum = k ∧ (lightC2 k).sum = k ∧
    (∀ c ∈ lightC1 k, 1 ≤ c) ∧ (∀ c ∈ lightC2 k, 1 ≤ c) := by
  have hk : k ∈ List.range' 40 26 := List.mem_range'_1.mpr ⟨hk1, by omega⟩
  revert k hk
  decide

theorem heavy_cycles_valid (k : Nat) (hk1 : 40 ≤ k) (hk2 : k ≤ 65) :
    (heavyC1 k).length = 4 ∧ (heavyC2 k).length = 4 ∧ (heavyC3 k).length = 5 ∧
    (heavyC1 k).sum = k ∧ (heavyC2 k).sum = k ∧ (heavyC3 k).sum = k ∧
    (∀ c ∈ heavyC1 k, 1 ≤ c) ∧ (∀ c ∈ heavyC2 k, 1 ≤ c) ∧ (∀ c ∈ heavyC3 k, 1 ≤ c) := by
  have hk : k ∈ List.range' 40 26 := List.mem_range'_1.mpr ⟨hk1, by omega⟩
  revert k hk
  decide

/-! ## Section 2: `S12` Bit-Packed `F_2[X]` Arithmetic & Rabin Irreducibility (`40 ≤ k ≤ 65`) -/

/-- Interpret the lowest `d` bits of `a : Nat` as a polynomial in `(ZMod 2)[X]`. -/
noncomputable def natToPolyAux (d : Nat) (a : Nat) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range d, if a.testBit i then (X : Polynomial (ZMod 2)) ^ i else 0

/-- Target monic polynomial `f_k = X^k + low` in `(ZMod 2)[X]`. -/
noncomputable def gf2Poly (k low : Nat) : Polynomial (ZMod 2) :=
  (X : Polynomial (ZMod 2)) ^ k + natToPolyAux k low

/-- Multiply by `X` modulo `f_k = X^k + low` on bit-packed degree-`< k` polynomials. -/
def gf2StepMod (k low a : Nat) : Nat :=
  let x := a <<< 1
  if x.testBit k then x ^^^ ((1 <<< k) ||| low) else x

/-- Structural-recursion Horner loop for `a * b mod f_k`. -/
def gf2MulModLoop (k low a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc1 := gf2StepMod k low acc
    let acc2 := if a.testBit i then acc1 ^^^ b else acc1
    gf2MulModLoop k low a b i acc2

/-- Carry-less multiplication `a * b mod f_k` for `a, b < 2^k`. -/
def gf2MulMod (k low a b : Nat) : Nat :=
  gf2MulModLoop k low a b k 0

/-- Squaring `a^2 mod f_k`. -/
def gf2SqMod (k low a : Nat) : Nat :=
  gf2MulMod k low a a

/-- Iterated Frobenius `a^(2^steps) mod f_k`. -/
def gf2Pow2Mod (k low a : Nat) : Nat → Nat
  | 0 => a
  | s + 1 => gf2SqMod k low (gf2Pow2Mod k low a s)

/-- Structural-recursion Horner loop for unreduced carry-less multiplication `a * b` in `F_2[X]`. -/
def gf2MulLoop (a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc1 := acc <<< 1
    let acc2 := if a.testBit i then acc1 ^^^ b else acc1
    gf2MulLoop a b i acc2

/-- Unreduced carry-less product `a * b` in `F_2[X]` for `a < 2^fuel`. -/
def gf2Mul (fuel a b : Nat) : Nat :=
  gf2MulLoop a b fuel 0

/-- Helper: coefficient of a `Finset.sum` of polynomials. -/
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (i : Nat) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem natToPolyAux_zero (d : Nat) : natToPolyAux d 0 = 0 := by
  simp [natToPolyAux]

theorem natToPolyAux_coeff (d a i : Nat) :
    (natToPolyAux d a).coeff i = if i < d ∧ a.testBit i then 1 else 0 := by
  unfold natToPolyAux
  rw [coeff_finset_sum]
  have hterm : ∀ j ∈ Finset.range d,
      (if a.testBit j then (X : Polynomial (ZMod 2)) ^ j else 0).coeff i =
        if j = i then (if a.testBit i then 1 else 0) else 0 := by
    intro j _
    by_cases hji : j = i
    · subst hji; by_cases hb : a.testBit j <;> simp [hb]
    · by_cases hb : a.testBit j <;> simp [hb, Polynomial.coeff_X_pow, hji, Ne.symm hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hi : i < d
  · simp [hi]
  · simp [hi]

theorem natToPolyAux_eq_of_lt {d1 d2 a : Nat} (hd : d1 ≤ d2) (ha : a < 2 ^ d1) :
    natToPolyAux d2 a = natToPolyAux d1 a := by
  ext i
  rw [natToPolyAux_coeff, natToPolyAux_coeff]
  by_cases hi : i < d1
  · have hi2 : i < d2 := lt_of_lt_of_le hi hd
    simp [hi, hi2]
  · have hbit : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hbit]

theorem natToPolyAux_xor (d a b : Nat) :
    natToPolyAux d (a ^^^ b) = natToPolyAux d a + natToPolyAux d b := by
  ext i
  rw [Polynomial.coeff_add, natToPolyAux_coeff, natToPolyAux_coeff, natToPolyAux_coeff,
    Nat.testBit_xor]
  by_cases hi : i < d
  · cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [hi]
    decide
  · simp [hi]

theorem natToPolyAux_shiftLeft_one (d a : Nat) :
    natToPolyAux (d + 1) (a <<< 1) = X * natToPolyAux d a := by
  ext i
  rw [natToPolyAux_coeff]
  cases i with
  | zero =>
    simp
  | succ j =>
    rw [Polynomial.coeff_X_mul, natToPolyAux_coeff]
    have hbit : (a <<< 1).testBit (j + 1) = a.testBit j := by
      simp [Nat.testBit_shiftLeft]
    simp [hbit]

theorem natToPolyAux_one {d : Nat} (hd : 1 ≤ d) : natToPolyAux d 1 = 1 := by
  ext i
  rw [natToPolyAux_coeff, Polynomial.coeff_one]
  cases i with
  | zero => simp [show 0 < d by omega]
  | succ j =>
    have hbit : (1 : Nat).testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    simp [hbit]

theorem natToPolyAux_two {d : Nat} (hd : 2 ≤ d) : natToPolyAux d 2 = X := by
  ext i
  rw [natToPolyAux_coeff, Polynomial.coeff_X]
  match i with
  | 0 => simp
  | 1 => simp [show (1 : Nat) < d by omega]; decide
  | j + 2 =>
    have hbit : (2 : Nat).testBit (j + 2) = false :=
      Nat.testBit_lt_two_pow (by
        have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    simp [hbit]

theorem natToPolyAux_degree_lt (d a : Nat) : (natToPolyAux d a).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [natToPolyAux_coeff]
  have : ¬ m < d := not_lt.mpr hm
  simp [this]

theorem gf2Poly_monic {k low : Nat} : (gf2Poly k low).Monic := by
  unfold gf2Poly
  refine (Polynomial.monic_X_pow k).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact natToPolyAux_degree_lt k low

theorem gf2Poly_natDegree {k low : Nat} : (gf2Poly k low).natDegree = k := by
  unfold gf2Poly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow k
  · rw [Polynomial.degree_X_pow]
    exact natToPolyAux_degree_lt k low

theorem natToPolyAux_fk {k low : Nat} (hlow : low < 2 ^ k) :
    natToPolyAux (k + 1) ((1 <<< k) ||| low) = gf2Poly k low := by
  ext i
  rw [natToPolyAux_coeff, gf2Poly, Polynomial.coeff_add, Polynomial.coeff_X_pow, natToPolyAux_coeff,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i = k
  · subst hik
    have hlo : low.testBit i = false := Nat.testBit_lt_two_pow hlow
    simp [hlo]
  · by_cases hilt : i < k
    · have hlt1 : i < k + 1 := by omega
      have hnot : ¬ k ≤ i := not_le.mpr hilt
      simp [hilt, hlt1, hnot, hik]
    · have hge : k + 1 ≤ i := by omega
      have hnot : ¬ i < k + 1 := not_lt.mpr hge
      have hnot2 : ¬ i < k := not_lt.mpr (by omega)
      simp [hnot, hnot2, hik]

private lemma gf2_sub_eq_add (p q : Polynomial (ZMod 2)) : p - q = p + q := by
  ext i
  rw [Polynomial.coeff_sub, Polynomial.coeff_add]
  have h : ∀ x y : ZMod 2, x - y = x + y := by decide
  exact h _ _

private lemma lt_two_pow_xor {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ^^^ b) < 2 ^ k := by
  exact Nat.xor_lt_two_pow ha hb

theorem gf2StepMod_lt {k low a : Nat} (hlow : low < 2 ^ k) (ha : a < 2 ^ k) :
    gf2StepMod k low a < 2 ^ k := by
  unfold gf2StepMod
  have hxlt : a <<< 1 < 2 ^ (k + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
  by_cases hb : (a <<< 1).testBit k = true
  · simp only [hb, ↓reduceIte]
    have hfk_lt : ((1 <<< k) ||| low) < 2 ^ (k + 1) := by
      apply Nat.or_lt_two_pow
      · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      · exact lt_trans hlow (by rw [Nat.pow_succ]; omega)
    have hxor_lt : (a <<< 1 ^^^ ((1 <<< k) ||| low)) < 2 ^ (k + 1) :=
      Nat.xor_lt_two_pow hxlt hfk_lt
    have hk_false : (a <<< 1 ^^^ ((1 <<< k) ||| low)).testBit k = false := by
      rw [Nat.testBit_xor, hb, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    set q := (a <<< 1 ^^^ ((1 <<< k) ||| low)) / 2 ^ k
    have hdiv : q < 2 :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hxor_lt)
    have hbit_eq : q % 2 = 0 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hk_false
      have : q &&& 1 = 0 := by simpa [q, Nat.and_one_is_mod] using hk_false
      simpa [Nat.and_one_is_mod] using this
    have hq0 : q = 0 := by
      have hd0 : q / 2 = 0 := Nat.div_eq_of_lt hdiv
      have := Nat.div_add_mod q 2
      omega
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hq0
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    set q := (a <<< 1) / 2 ^ k
    have hdiv : q < 2 :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hxlt)
    have hbit_eq : q % 2 = 0 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hb
      have : q &&& 1 = 0 := by simpa [q, Nat.and_one_is_mod] using hb
      simpa [Nat.and_one_is_mod] using this
    have hq0 : q = 0 := by
      have hd0 : q / 2 = 0 := Nat.div_eq_of_lt hdiv
      have := Nat.div_add_mod q 2
      omega
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hq0

theorem gf2StepMod_dvd {k low a : Nat} (hlow : low < 2 ^ k) (ha : a < 2 ^ k) :
    gf2Poly k low ∣ natToPolyAux k (gf2StepMod k low a) - X * natToPolyAux k a := by
  have hlt := gf2StepMod_lt hlow ha
  have h1 : natToPolyAux k (gf2StepMod k low a) = natToPolyAux (k + 1) (gf2StepMod k low a) :=
    (natToPolyAux_eq_of_lt (Nat.le_succ k) hlt).symm
  rw [h1, gf2_sub_eq_add]
  unfold gf2StepMod
  by_cases hb : (a <<< 1).testBit k = true
  · simp only [hb, ↓reduceIte]
    rw [natToPolyAux_xor, natToPolyAux_shiftLeft_one, natToPolyAux_fk hlow]
    have hcancel : X * natToPolyAux k a + gf2Poly k low + X * natToPolyAux k a = gf2Poly k low := by
      have h2 : X * natToPolyAux k a + X * natToPolyAux k a = 0 := by
        rw [← gf2_sub_eq_add, sub_self]
      calc X * natToPolyAux k a + gf2Poly k low + X * natToPolyAux k a
          = gf2Poly k low + (X * natToPolyAux k a + X * natToPolyAux k a) := by ring
        _ = gf2Poly k low := by rw [h2, add_zero]
    rw [hcancel]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [natToPolyAux_shiftLeft_one, ← gf2_sub_eq_add, sub_self]
    exact dvd_zero _

theorem gf2MulModLoop_spec {k low a b : Nat} (hlow : low < 2 ^ k) (hb : b < 2 ^ k) :
    ∀ i acc, acc < 2 ^ k →
      gf2MulModLoop k low a b i acc < 2 ^ k ∧
      gf2Poly k low ∣
        natToPolyAux k (gf2MulModLoop k low a b i acc) -
          (X ^ i * natToPolyAux k acc + natToPolyAux i a * natToPolyAux k b) := by
  intro i
  induction i with
  | zero =>
    intro acc hacc
    refine ⟨hacc, ?_⟩
    have h0 : natToPolyAux 0 a = 0 := by simp [natToPolyAux]
    simp only [gf2MulModLoop, pow_zero, one_mul, h0, zero_mul, add_zero, sub_self, dvd_zero]
  | succ i ih =>
    intro acc hacc
    dsimp only [gf2MulModLoop]
    have h1lt : gf2StepMod k low acc < 2 ^ k := gf2StepMod_lt hlow hacc
    set acc1 := gf2StepMod k low acc
    set acc2 := if a.testBit i then acc1 ^^^ b else acc1
    have h2lt : acc2 < 2 ^ k := by
      dsimp only [acc2]; split
      · exact lt_two_pow_xor h1lt hb
      · exact h1lt
    obtain ⟨hres_lt, hres_dvd⟩ := ih acc2 h2lt
    refine ⟨hres_lt, ?_⟩
    have hstep_dvd : gf2Poly k low ∣ natToPolyAux k acc1 - X * natToPolyAux k acc :=
      gf2StepMod_dvd hlow hacc
    have hacc2_eq : natToPolyAux k acc2 =
        natToPolyAux k acc1 + (if a.testBit i then natToPolyAux k b else 0) := by
      dsimp only [acc2]; split
      · exact natToPolyAux_xor k acc1 b
      · simp
    have hna : natToPolyAux (i + 1) a =
        natToPolyAux i a + (if a.testBit i then X ^ i else 0) := by
      simp [natToPolyAux, Finset.sum_range_succ]
    have hdiff_eq :
        natToPolyAux k (gf2MulModLoop k low a b i acc2) -
          (X ^ (i + 1) * natToPolyAux k acc + natToPolyAux (i + 1) a * natToPolyAux k b) =
        (natToPolyAux k (gf2MulModLoop k low a b i acc2) -
          (X ^ i * natToPolyAux k acc2 + natToPolyAux i a * natToPolyAux k b)) +
        X ^ i * (natToPolyAux k acc1 - X * natToPolyAux k acc) := by
      rw [hacc2_eq, hna]
      by_cases hbi : a.testBit i <;> simp [hbi] <;> ring
    rw [hdiff_eq]
    exact dvd_add hres_dvd (dvd_mul_of_dvd_right hstep_dvd _)

theorem gf2MulMod_lt {k low a b : Nat} (hlow : low < 2 ^ k) (hb : b < 2 ^ k) :
    gf2MulMod k low a b < 2 ^ k :=
  (gf2MulModLoop_spec hlow hb k 0 (Nat.two_pow_pos k)).1

theorem gf2MulMod_dvd {k low a b : Nat} (hlow : low < 2 ^ k) (hb : b < 2 ^ k) :
    gf2Poly k low ∣ natToPolyAux k (gf2MulMod k low a b) - natToPolyAux k a * natToPolyAux k b := by
  have h := (gf2MulModLoop_spec hlow hb (a := a) k 0 (Nat.two_pow_pos k)).2
  simpa [gf2MulMod, natToPolyAux_zero] using h

theorem gf2Pow2Mod_spec {k low : Nat} (hk : 2 ≤ k) (hlow : low < 2 ^ k) (s : Nat) :
    gf2Pow2Mod k low 2 s < 2 ^ k ∧
    gf2Poly k low ∣ natToPolyAux k (gf2Pow2Mod k low 2 s) - (X : Polynomial (ZMod 2)) ^ (2 ^ s) := by
  induction s with
  | zero =>
    have h2lt : 2 < 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    refine ⟨h2lt, ?_⟩
    simp [gf2Pow2Mod, natToPolyAux_two hk]
  | succ s ih =>
    obtain ⟨hlt, hdvd⟩ := ih
    dsimp only [gf2Pow2Mod, gf2SqMod]
    refine ⟨gf2MulMod_lt hlow hlt, ?_⟩
    have hsq := gf2MulMod_dvd hlow hlt (a := gf2Pow2Mod k low 2 s)
    set p := natToPolyAux k (gf2Pow2Mod k low 2 s)
    set q := (X : Polynomial (ZMod 2)) ^ (2 ^ s)
    have hpow : (X : Polynomial (ZMod 2)) ^ (2 ^ (s + 1)) = q * q := by
      dsimp only [q]; rw [← pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]
    have hdiff : natToPolyAux k (gf2MulMod k low (gf2Pow2Mod k low 2 s) (gf2Pow2Mod k low 2 s)) - q * q =
        (natToPolyAux k (gf2MulMod k low (gf2Pow2Mod k low 2 s) (gf2Pow2Mod k low 2 s)) - p * p) +
        (p + q) * (p - q) := by ring
    rw [hpow, hdiff]
    exact dvd_add hsq (dvd_mul_of_dvd_right hdvd _)

theorem gf2MulLoop_spec {a b : Nat} :
    ∀ i D acc, b < 2 ^ D → acc < 2 ^ D →
      gf2MulLoop a b i acc < 2 ^ (D + i) ∧
      natToPolyAux (D + i) (gf2MulLoop a b i acc) =
        X ^ i * natToPolyAux D acc + natToPolyAux i a * natToPolyAux D b := by
  intro i
  induction i with
  | zero =>
    intro D acc _ hacc
    have h0 : natToPolyAux 0 a = 0 := by simp [natToPolyAux]
    exact ⟨hacc, by simp only [gf2MulLoop, pow_zero, one_mul, h0, zero_mul, add_zero]⟩
  | succ i ih =>
    intro D acc hb hacc
    dsimp only [gf2MulLoop]
    have h1lt : acc <<< 1 < 2 ^ (D + 1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    have hblt1 : b < 2 ^ (D + 1) := lt_trans hb (by rw [Nat.pow_succ]; omega)
    set acc2 := if a.testBit i then (acc <<< 1) ^^^ b else acc <<< 1
    have h2lt : acc2 < 2 ^ (D + 1) := by
      dsimp only [acc2]; split
      · exact lt_two_pow_xor h1lt hblt1
      · exact h1lt
    have hih := ih (D + 1) acc2 hblt1 h2lt
    have heq_exp : D + (i + 1) = (D + 1) + i := by omega
    rw [heq_exp]
    refine ⟨hih.1, ?_⟩
    rw [hih.2]
    have hacc2_poly : natToPolyAux (D + 1) acc2 =
        X * natToPolyAux D acc + (if a.testBit i then natToPolyAux D b else 0) := by
      dsimp only [acc2]; split
      · rw [natToPolyAux_xor, natToPolyAux_shiftLeft_one, natToPolyAux_eq_of_lt (Nat.le_succ D) hb]
      · rw [natToPolyAux_shiftLeft_one, add_zero]
    have hb_eq : natToPolyAux (D + 1) b = natToPolyAux D b :=
      natToPolyAux_eq_of_lt (Nat.le_succ D) hb
    have hna : natToPolyAux (i + 1) a =
        natToPolyAux i a + (if a.testBit i then X ^ i else 0) := by
      simp [natToPolyAux, Finset.sum_range_succ]
    rw [hacc2_poly, hb_eq, hna]
    by_cases hbi : a.testBit i <;> simp [hbi] <;> ring

/-! ### Rabin Irreducibility Criterion over `F_2[X]` -/

private lemma nat_dvd_of_two_pow_sub_one_dvd {d k : Nat} (hd : 1 ≤ d)
    (hdvd : 2 ^ d - 1 ∣ 2 ^ k - 1) : d ∣ k := by
  have hmod : ∀ n : Nat, 2 ^ n % (2 ^ d - 1) = 2 ^ (n % d) % (2 ^ d - 1) := by
    intro n
    have h2d : 2 ^ d ≡ 1 [MOD 2 ^ d - 1] := by
      have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [Nat.ModEq]
      have hsub : 2 ^ d = (2 ^ d - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hsub]
      rw [Nat.add_mod_left]
    have hdiv := (Nat.div_add_mod n d).symm
    have hpow : 2 ^ n ≡ 2 ^ (n % d) [MOD 2 ^ d - 1] := by
      conv_lhs => rw [hdiv, Nat.pow_add, Nat.pow_mul]
      have h1 : (2 ^ d) ^ (n / d) ≡ 1 ^ (n / d) [MOD 2 ^ d - 1] := h2d.pow (n / d)
      rw [one_pow] at h1
      simpa using h1.mul_right (2 ^ (n % d))
    exact hpow
  have h1 : 2 ^ k % (2 ^ d - 1) = 1 % (2 ^ d - 1) := by
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ := hdvd
    have hsub : 2 ^ k = (2 ^ d - 1) * m + 1 := by omega
    rw [hsub, Nat.mul_add_mod]
  rw [hmod k] at h1
  by_cases hd1 : d = 1
  · subst hd1; exact one_dvd k
  · have h2d_gt : 1 < 2 ^ d - 1 := by
      have : 4 ≤ 2 ^ d := by
        have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        exact this
      omega
    have hr_lt : k % d < d := Nat.mod_lt k (by omega)
    have hpow_lt : 2 ^ (k % d) < 2 ^ d - 1 := by
      have : 2 ^ (k % d + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_succ] at this
      have : 1 ≤ 2 ^ (k % d) := Nat.one_le_two_pow
      omega
    rw [Nat.mod_eq_of_lt hpow_lt, Nat.mod_eq_of_lt h2d_gt] at h1
    have hr0 : k % d = 0 := by
      by_contra hne
      have : 2 ^ 1 ≤ 2 ^ (k % d) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero hr0

private lemma two_pow_sub_one_dvd_of_dvd {d m : Nat} (hdvd : d ∣ m) :
    2 ^ d - 1 ∣ 2 ^ m - 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  have h2d : 2 ^ d ≡ 1 [MOD 2 ^ d - 1] := by
    have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.ModEq]
    have hsub : 2 ^ d = (2 ^ d - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hsub]
    rw [Nat.add_mod_left]
  have hpow : (2 ^ d) ^ c ≡ 1 [MOD 2 ^ d - 1] := by
    simpa [one_pow] using h2d.pow c
  rw [← Nat.pow_mul] at hpow
  have hge : 1 ≤ 2 ^ (d * c) := Nat.one_le_two_pow
  exact (Nat.modEq_iff_dvd' hge).mp hpow.symm

private lemma exists_irreducible_factor_of_not_irreducible {f : Polynomial (ZMod 2)}
    (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) (hnot : ¬ Irreducible f) :
    ∃ g : Polynomial (ZMod 2), Irreducible g ∧ g ∣ f ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree := by
  have hsplit : ∃ a b : Polynomial (ZMod 2), f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨hfu, fun a b hab => ?_⟩
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · exact Or.inr (h a b hab ha)
  obtain ⟨a, b, rfl, hau, hbu⟩ := hsplit
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hf0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hf0
  have hda : 1 ≤ a.natDegree := by
    by_contra hlt
    have hd0 : a.natDegree = 0 := by omega
    have hunit : IsUnit a := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact (Polynomial.degree_eq_natDegree ha0).trans (by simp [hd0])
    exact hau hunit
  have hdb : 1 ≤ b.natDegree := by
    by_contra hlt
    have hd0 : b.natDegree = 0 := by omega
    have hunit : IsUnit b := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact (Polynomial.degree_eq_natDegree hb0).trans (by simp [hd0])
    exact hbu hunit
  have hsub : ∀ n : Nat, ∀ p : Polynomial (ZMod 2), p.natDegree ≤ n → p ≠ 0 → ¬ IsUnit p →
      ∃ g : Polynomial (ZMod 2), Irreducible g ∧ g ∣ p ∧ 1 ≤ g.natDegree ∧ g.natDegree ≤ p.natDegree := by
    intro n
    induction n with
    | zero =>
      intro p hdeg hp0 hpu
      exfalso
      have hd0 : p.natDegree = 0 := by omega
      exact hpu ((Polynomial.isUnit_iff_degree_eq_zero).mpr ((Polynomial.degree_eq_natDegree hp0).trans (by simp [hd0])))
    | succ n ih =>
      intro p hdeg hp0 hpu
      by_cases hirr : Irreducible p
      · have hdp : 1 ≤ p.natDegree := by
          by_contra hlt
          have hd0 : p.natDegree = 0 := by omega
          exact hpu ((Polynomial.isUnit_iff_degree_eq_zero).mpr ((Polynomial.degree_eq_natDegree hp0).trans (by simp [hd0])))
        exact ⟨p, hirr, dvd_refl p, hdp, le_rfl⟩
      · have hsp : ∃ u v : Polynomial (ZMod 2), p = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
          by_contra h; push Not at h
          apply hirr; refine ⟨hpu, fun u v huv => ?_⟩
          by_cases hu : IsUnit u
          · exact Or.inl hu
          · exact Or.inr (h u v huv hu)
        obtain ⟨u, v, rfl, huu, hvu⟩ := hsp
        have hu0 : u ≠ 0 := left_ne_zero_of_mul hp0
        have hv0 : v ≠ 0 := right_ne_zero_of_mul hp0
        have hdv : 1 ≤ v.natDegree := by
          by_contra hlt
          have hd0 : v.natDegree = 0 := by omega
          exact hvu ((Polynomial.isUnit_iff_degree_eq_zero).mpr ((Polynomial.degree_eq_natDegree hv0).trans (by simp [hd0])))
        have hdu_lt : u.natDegree < (u * v).natDegree := by
          rw [Polynomial.natDegree_mul hu0 hv0]; omega
        obtain ⟨g, hgirr, hgdvd, hg1, hgle⟩ := ih u (by omega) hu0 huu
        exact ⟨g, hgirr, dvd_mul_of_dvd_left hgdvd v, hg1, le_trans hgle (le_of_lt hdu_lt)⟩
  obtain ⟨g, hgirr, hgdvd, hg1, hgle⟩ := hsub a.natDegree a le_rfl ha0 hau
  have hlt : a.natDegree < (a * b).natDegree := by
    rw [Polynomial.natDegree_mul ha0 hb0]; omega
  exact ⟨g, hgirr, dvd_mul_of_dvd_left hgdvd b, hg1, lt_of_le_of_lt hgle hlt⟩

private lemma char2_add_pow_two_pow {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (x y : K) (m : Nat) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, pow_mul, pow_mul, pow_mul, ih, pow_two, pow_two, pow_two]
    have hcross : x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m = 0 := by
      calc x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m
          = (2 : K) * (x ^ 2 ^ m * y ^ 2 ^ m) := by ring
        _ = 0 := by rw [h2, zero_mul]
    calc (x ^ 2 ^ m + y ^ 2 ^ m) * (x ^ 2 ^ m + y ^ 2 ^ m)
        = x ^ 2 ^ m * x ^ 2 ^ m + y ^ 2 ^ m * y ^ 2 ^ m +
            (x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m) := by ring
      _ = x ^ 2 ^ m * x ^ 2 ^ m + y ^ 2 ^ m * y ^ 2 ^ m := by rw [hcross, add_zero]

/-- **Rabin Irreducibility Theorem over `F_2[X]`** (certified via bit-packed witnesses). -/
theorem rabin_irreducible {k low : Nat} (hk : 2 ≤ k) (hlow : low < 2 ^ k)
    (hfrob : gf2Pow2Mod k low 2 k = 2)
    (hwits : ∀ q : Nat, Nat.Prime q → q ∣ k →
      ∃ r_q v_q u_q : Nat,
        r_q < 2 ^ k ∧
        gf2Pow2Mod k low 2 (k / q) ^^^ 2 = r_q ∧
        gf2Mul k u_q ((1 <<< k) ||| low) ^^^ gf2Mul k v_q r_q = 1) :
    Irreducible (gf2Poly k low) := by
  set f := gf2Poly k low
  have hf_monic : f.Monic := gf2Poly_monic
  have hf_deg : f.natDegree = k := gf2Poly_natDegree
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hfu : ¬ IsUnit f := by
    intro hu
    have hd0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot
  obtain ⟨g, hgirr, hgdvd, hg1, hglt⟩ := exists_irreducible_factor_of_not_irreducible hf0 hfu hnot
  let _ : Fact (Irreducible g) := ⟨hgirr⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  let pb := AdjoinRoot.powerBasis hgirr.ne_zero
  let _ : Fintype K := Fintype.ofEquiv (Fin g.natDegree → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv]
    simp [ZMod.card, pb, AdjoinRoot.powerBasis_dim]
  have h2K : (2 : K) = 0 := by
    have hmap : AdjoinRoot.of g (2 : ZMod 2) = (2 : K) := map_ofNat (AdjoinRoot.of g) 2
    have hz : (2 : ZMod 2) = 0 := rfl
    rw [← hmap, hz, map_zero]
  -- Step 1: `f ∣ X^(2^k) - X`, so `α^(2^k) = α` in `K`
  have hf_dvd_frob : f ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ k) - X := by
    have hspec := (gf2Pow2Mod_spec hk hlow k).2
    rw [hfrob, natToPolyAux_two hk] at hspec
    simpa [gf2_sub_eq_add, add_comm] using hspec
  have hα_frob : α ^ (2 ^ k) = α := by
    have hg_dvd : g ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ k) - X := dvd_trans hgdvd hf_dvd_frob
    have hzero : AdjoinRoot.mk g ((X : Polynomial (ZMod 2)) ^ (2 ^ k) - X) = 0 :=
      (AdjoinRoot.mk_eq_zero).mpr hg_dvd
    have heval : AdjoinRoot.mk g ((X : Polynomial (ZMod 2)) ^ (2 ^ k) - X) = α ^ (2 ^ k) - α := by
      simp [α, AdjoinRoot.mk_X]
    exact sub_eq_zero.mp (heval.symm.trans hzero)
  -- Step 2: Every element `z : K` satisfies `z^(2^k) = z`
  have hall_frob : ∀ z : K, z ^ (2 ^ k) = z := by
    intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    refine Polynomial.induction_on' p (fun p1 p2 ih1 ih2 => ?_) (fun n c => ?_)
    · rw [map_add, char2_add_pow_two_pow h2K, ih1, ih2]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, mul_pow]
      have hc : (AdjoinRoot.mk g (C c)) ^ (2 ^ k) = AdjoinRoot.mk g (C c) := by
        have hcases : c = 0 ∨ c = 1 := by
          have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact this c
        rcases hcases with rfl | rfl
        · simp [zero_pow (Nat.two_pow_pos k).ne']
        · simp
      have hαn : (α ^ n) ^ (2 ^ k) = α ^ n := by
        rw [← pow_mul, mul_comm n (2 ^ k), pow_mul, hα_frob]
      rw [hc, hαn]
  -- Step 3: `Kˣ` is cyclic of order `2^d - 1`, so `d ∣ k`
  have hcardU : Fintype.card Kˣ = 2 ^ g.natDegree - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ζ = 2 ^ g.natDegree - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hζ]
  have hζ_pow : ζ ^ (2 ^ k - 1) = 1 := by
    apply Units.ext
    have hval : (ζ : K) ^ (2 ^ k) = (ζ : K) := hall_frob (ζ : K)
    have hsplit : (ζ : K) ^ (2 ^ k - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hval, one_mul]
    have hval' := mul_right_cancel₀ ζ.ne_zero hsplit
    simpa using hval'
  have hdvd_pow : 2 ^ g.natDegree - 1 ∣ 2 ^ k - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_k : g.natDegree ∣ k := nat_dvd_of_two_pow_sub_one_dvd hg1 hdvd_pow
  -- Step 4: Pick a prime divisor `q` of `k / g.natDegree`
  have hk_div_gt : 1 < k / g.natDegree := by
    rw [hf_deg] at hglt
    exact (Nat.lt_div_iff_mul_lt' hd_dvd_k 1).mpr (by omega)
  let q := (k / g.natDegree).minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd_div : q ∣ k / g.natDegree := Nat.minFac_dvd _
  have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_div (Nat.div_dvd_of_dvd hd_dvd_k)
  have hd_dvd_m : g.natDegree ∣ k / q := by
    obtain ⟨t, ht⟩ := hq_dvd_div
    have hkt : k = g.natDegree * (q * t) := by
      have := Nat.mul_div_cancel' hd_dvd_k
      rw [ht] at this; exact this.symm
    refine ⟨t, ?_⟩
    have hq_pos : 0 < q := hq_prime.pos
    have : k = q * (g.natDegree * t) := by rw [hkt]; ring
    rw [this, Nat.mul_div_cancel_left _ hq_pos]
  -- Step 5: `α^(2^(k/q)) = α` in `K`, hence `g ∣ X^(2^(k/q)) - X`
  have hα_m : α ^ (2 ^ (k / q)) = α := by
    by_cases hα0 : α = 0
    · rw [hα0, zero_pow (Nat.two_pow_pos _).ne']
    · let uα : Kˣ := Units.mk0 α hα0
      have hu1 : uα ^ (2 ^ g.natDegree - 1) = 1 := by
        rw [← hcardU]; exact pow_card_eq_one
      obtain ⟨c, hc⟩ := two_pow_sub_one_dvd_of_dvd hd_dvd_m
      have hu2 : uα ^ (2 ^ (k / q) - 1) = 1 := by
        rw [hc, pow_mul, hu1, one_pow]
      have hval2 : α ^ (2 ^ (k / q) - 1) = 1 := by
        have := congrArg Units.val hu2
        simpa [uα] using this
      calc α ^ (2 ^ (k / q))
          = α ^ (2 ^ (k / q) - 1 + 1) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        _ = α ^ (2 ^ (k / q) - 1) * α := by rw [pow_succ]
        _ = α := by rw [hval2, one_mul]
  have hg_dvd_m : g ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ (k / q)) - X := by
    rw [← AdjoinRoot.mk_eq_zero]
    simp [α, AdjoinRoot.mk_X, hα_m]
  -- Step 6: Contradict Bezout witness `u_q * f + v_q * r_q = 1`
  obtain ⟨r_q, v_q, u_q, hr_lt, hr_eq, hbz⟩ := hwits q hq_prime hq_dvd_k
  have hf_dvd_r : f ∣ natToPolyAux k r_q - ((X : Polynomial (ZMod 2)) ^ (2 ^ (k / q)) - X) := by
    have hsp := (gf2Pow2Mod_spec hk hlow (k / q)).2
    rw [← hr_eq, natToPolyAux_xor, natToPolyAux_two hk]
    have : natToPolyAux k (gf2Pow2Mod k low 2 (k / q)) + X - (X ^ 2 ^ (k / q) - X) =
        natToPolyAux k (gf2Pow2Mod k low 2 (k / q)) - X ^ 2 ^ (k / q) := by
      rw [gf2_sub_eq_add, gf2_sub_eq_add, gf2_sub_eq_add]
      have hxx : (X : Polynomial (ZMod 2)) + X = 0 := by rw [← gf2_sub_eq_add, sub_self]
      calc natToPolyAux k (gf2Pow2Mod k low 2 (k / q)) + X + (X ^ 2 ^ (k / q) + X)
          = natToPolyAux k (gf2Pow2Mod k low 2 (k / q)) + X ^ 2 ^ (k / q) + (X + X) := by ring
        _ = natToPolyAux k (gf2Pow2Mod k low 2 (k / q)) + X ^ 2 ^ (k / q) := by rw [hxx, add_zero]
    rw [this]
    exact hsp
  have hg_dvd_r : g ∣ natToPolyAux k r_q := by
    have h1 := dvd_trans hgdvd hf_dvd_r
    have := dvd_add h1 hg_dvd_m
    simpa using this
  have hfk_lt : ((1 <<< k) ||| low) < 2 ^ (k + 1) := by
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    · exact lt_trans hlow (by rw [Nat.pow_succ]; omega)
  have hru_lt : r_q < 2 ^ (k + 1) := lt_trans hr_lt (by rw [Nat.pow_succ]; omega)
  have hmul_u := (gf2MulLoop_spec (a := u_q) (b := (1 <<< k) ||| low) k (k + 1) 0 hfk_lt (Nat.two_pow_pos _)).2
  have hmul_v := (gf2MulLoop_spec (a := v_q) (b := r_q) k (k + 1) 0 hru_lt (Nat.two_pow_pos _)).2
  have hbz_poly : natToPolyAux k u_q * f + natToPolyAux k v_q * natToPolyAux k r_q = 1 := by
    have h1 : natToPolyAux (k + 1 + k) (gf2Mul k u_q ((1 <<< k) ||| low) ^^^ gf2Mul k v_q r_q) = 1 := by
      rw [hbz]; exact natToPolyAux_one (by omega)
    rw [natToPolyAux_xor] at h1
    dsimp only [gf2Mul] at h1
    rw [hmul_u, hmul_v, natToPolyAux_zero, mul_zero, zero_add, zero_add,
      natToPolyAux_fk hlow, natToPolyAux_eq_of_lt (Nat.le_succ k) hr_lt] at h1
    exact h1
  have hg_dvd_1 : g ∣ (1 : Polynomial (ZMod 2)) := by
    rw [← hbz_poly]
    exact dvd_add (dvd_mul_of_dvd_right hgdvd _) (dvd_mul_of_dvd_right hg_dvd_r _)
  exact hgirr.not_isUnit (isUnit_of_dvd_one hg_dvd_1)

/-- Certified Rabin witness record for `f_k = X^k + low_u32`. -/
structure S12Entry where
  k : Nat
  low : Nat
  wits : List (Nat × Nat × Nat × Nat × Nat)  -- (q, k/q, r_q, v_q, u_q)
  deriving DecidableEq

/-- All 26 `S12` irreducible `F_2[X]` polynomials (`40 ≤ k ≤ 65`) from `docs/s12_gf2k_polys.json`. -/
def s12Table : List S12Entry := [
  ⟨40, 0x39,       [(2, 20, 271189784908, 187227636196, 26844449353),
                    (5, 8, 21831421419, 489000205827, 7248218780)]⟩,
  ⟨41, 0x9,        [(41, 1, 6, 1099511627772, 1)]⟩,
  ⟨42, 0x81,       [(2, 21, 541097986, 2216337350720, 268451841),
                    (3, 14, 4328521730, 3017833296462, 2935384605),
                    (7, 6, 541065218, 2199024312320, 270532737)]⟩,
  ⟨43, 0x59,       [(43, 1, 6, 4398046511076, 1)]⟩,
  ⟨44, 0x21,       [(2, 22, 182106788870, 2336139390632, 23611538897),
                    (11, 4, 65538, 4068800376522, 15157)]⟩,
  ⟨45, 0x1b,       [(3, 15, 436754606224, 15324668846222, 103036020327),
                    (5, 9, 15648000249879, 23370341372308, 7383171244163)]⟩,
  ⟨46, 0x3,        [(2, 23, 2479767071967, 23179231358478, 815875886569),
                    (23, 2, 18, 5026338869833, 1)]⟩,
  ⟨47, 0x21,       [(47, 1, 6, 70368744177648, 1)]⟩,
  ⟨48, 0x2d,       [(2, 24, 278937250287037, 1701762674901, 581518097528),
                    (3, 16, 88795279122347, 140834579765787, 44418018888740)]⟩,
  ⟨49, 0x201,      [(7, 7, 281476050452482, 150348376285896, 75173937047441)]⟩,
  ⟨50, 0x1d,       [(2, 25, 317719541463053, 101619392464613, 24145272313336),
                    (5, 10, 916315190809374, 1080796063869667, 320489181655927)]⟩,
  ⟨51, 0x4b,       [(3, 17, 1452182361707965, 613866392845345, 378551628081812),
                    (17, 3, 258, 1852858901811862, 211)]⟩,
  ⟨52, 0x9,        [(2, 26, 2491835228709301, 3499770198749372, 1810509937796389),
                    (13, 4, 65538, 378037378309962, 5501)]⟩,
  ⟨53, 0x47,       [(53, 1, 6, 4503599627370465, 1)]⟩,
  ⟨54, 0x201,      [(2, 27, 34359869698, 1149071089670845, 2191687291),
                    (3, 18, 70506451567616, 9024825867632640, 35184506569217)]⟩,
  ⟨55, 0x81,       [(5, 11, 283678313160706, 14111586248548082, 110553513742181),
                    (11, 5, 4294967298, 16042011147762695, 1912356751)]⟩,
  ⟨56, 0x95,       [(2, 28, 5823882532184976, 45171797444463680, 2471837090229701),
                    (7, 8, 282578783308114, 33565592050270086, 131155196316569)]⟩,
  ⟨57, 0x11,       [(3, 19, 17783967716392805, 21279468040434781, 2030877602780744),
                    (19, 3, 258, 60709941433529837, 107)]⟩,
  ⟨58, 0x80001,    [(2, 29, 155908550511312022, 13549571675751487, 7309942126170355),
                    (29, 2, 18, 20587884010799104, 1)]⟩,
  ⟨59, 0x95,       [(59, 1, 6, 288230376151711686, 1)]⟩,
  ⟨60, 0x3,        [(2, 30, 110075828909538995, 21040360500669665, 1940683399977102),
                    (3, 20, 54254575426793977, 1075742743929388993, 21556493266674664),
                    (5, 12, 52494338, 525225003326104634, 9652179)]⟩,
  ⟨61, 0x27,       [(61, 1, 6, 1152921504606846961, 1)]⟩,
  ⟨62, 0x20000001, [(2, 31, 650874053283253343, 2352111906524045606, 329368556205776163),
                    (31, 2, 18, 329406144135036928, 1)]⟩,
  ⟨63, 0x3,        [(3, 21, 4295033092, 9189447037223960851, 4279110971),
                    (7, 9, 65794, 4650117903532338649, 33169)]⟩,
  ⟨64, 0x1b,       [(2, 32, 6656922126492271879, 6037868468195985863, 1297391186506848428)]⟩,
  ⟨65, 0x40001,    [(5, 13, 11818052698522059270, 18461082511955267063, 5912912801470267955),
                    (13, 5, 4294967298, 9127920078033598652, 1062629753)]⟩
]

/-- Lookup `low_u32` for `f_k = X^k + low_u32` (`40 ≤ k ≤ 65`). -/
def s12LowU32 (k : Nat) : Nat :=
  match s12Table.find? (fun e => e.k == k) with
  | some e => e.low
  | none => 0

/-- Boolean kernel checker for one `S12Entry` (Frobenius + all prime-divisor Bezout witnesses). -/
def checkS12Entry (e : S12Entry) : Bool :=
  let fk := (1 <<< e.k) ||| e.low
  (2 ≤ e.k) &&
  (e.low < 2 ^ e.k) &&
  (gf2Pow2Mod e.k e.low 2 e.k == 2) &&
  (e.wits.all fun (q, m, rq, vq, uq) =>
    (m == e.k / q) &&
    (rq < 2 ^ e.k) &&
    ((gf2Pow2Mod e.k e.low 2 m ^^^ 2) == rq) &&
    ((gf2Mul e.k uq fk ^^^ gf2Mul e.k vq rq) == 1)) &&
  ((List.range' 2 e.k).all fun q =>
    if e.k % q == 0 && (List.range' 2 (q - 2)).all (fun d => q % d != 0) then
      e.wits.any (fun w => w.1 == q)
    else true)

set_option maxRecDepth 16384 in
private theorem s12Table_check_part1 : (s12Table.take 9).all checkS12Entry = true := by decide

set_option maxRecDepth 16384 in
private theorem s12Table_check_part2 : ((s12Table.drop 9).take 9).all checkS12Entry = true := by decide

set_option maxRecDepth 16384 in
private theorem s12Table_check_part3 : (s12Table.drop 18).all checkS12Entry = true := by decide

private theorem s12Table_all_checked : s12Table.all checkS12Entry = true := by
  have hsplit : s12Table = s12Table.take 9 ++ (s12Table.drop 9).take 9 ++ s12Table.drop 18 := by
    decide
  rw [hsplit, List.all_append, List.all_append]
  simp [s12Table_check_part1, s12Table_check_part2, s12Table_check_part3]

private theorem checkS12Entry_irreducible {e : S12Entry} (h : checkS12Entry e = true) :
    Irreducible (gf2Poly e.k e.low) := by
  unfold checkS12Entry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk2, hlow⟩, hfrob⟩, hwits_ok⟩, hprimes_ok⟩ := h
  refine rabin_irreducible hk2 hlow hfrob ?_
  intro q hqp hqdvd
  have hq_mem : q ∈ List.range' 2 e.k := by
    rw [List.mem_range'_1]
    have hq2 := hqp.two_le
    have hqle : q ≤ e.k := Nat.le_of_dvd (by omega) hqdvd
    omega
  have hp_check := hprimes_ok q hq_mem
  have hcond : e.k % q = 0 ∧ ∀ d ∈ List.range' 2 (q - 2), (q % d != 0) = true := by
    refine ⟨Nat.mod_eq_zero_of_dvd hqdvd, fun d hd => ?_⟩
    rw [List.mem_range'_1] at hd
    simp only [bne_iff_ne, ne_eq]
    intro hdiv0
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdiv0
    rcases hqp.eq_one_or_self_of_dvd d hdvd with h1 | hq' <;> omega
  have hp_any : (e.wits.any fun w => w.1 == q) = true := by
    split_ifs at hp_check
    exact hp_check
  rw [List.any_eq_true] at hp_any
  obtain ⟨⟨q', m, rq, vq, uq⟩, hmem, hqq⟩ := hp_any
  have hqq' : q' = q := beq_iff_eq.mp hqq
  subst hqq'
  have hw := hwits_ok (q', m, rq, vq, uq) hmem
  dsimp only at hw
  obtain ⟨⟨⟨hm, hrq_lt⟩, hrq_eq⟩, hbz⟩ := hw
  subst hm
  exact ⟨rq, vq, uq, hrq_lt, hrq_eq, hbz⟩

/-- Every `S12` polynomial `f_k = X^k + s12LowU32 k` (`40 ≤ k ≤ 65`) is certified irreducible! -/
theorem s12_poly_irreducible (k : Nat) (hk1 : 40 ≤ k) (hk2 : k ≤ 65) :
    Irreducible (gf2Poly k (s12LowU32 k)) ∧ s12LowU32 k < 2 ^ k := by
  have hmem : ∃ e ∈ s12Table, e.k = k ∧ e.low = s12LowU32 k ∧ e.low < 2 ^ k := by
    have hk : k ∈ List.range' 40 26 := List.mem_range'_1.mpr ⟨hk1, by omega⟩
    revert k hk
    decide
  obtain ⟨e, he_mem, rfl, hlow_eq, hlow_lt⟩ := hmem
  rw [← hlow_eq]
  have hchk : checkS12Entry e = true := (List.all_eq_true.mp s12Table_all_checked) e he_mem
  exact ⟨checkS12Entry_irreducible hchk, hlow_lt⟩

/-! ## Section 3: `S12` Column Matrix `P_α`, Invertibility & 4-Line Dual Universality -/

/-- Column `j` of the `S12` multiplication table `T_α[j] = α · X^j mod f_k`. -/
def s12Col (k low α : Nat) : Nat → Nat
  | 0 => α
  | j + 1 => gf2StepMod k low (s12Col k low α j)

/-- Integer `{0, 1}` matrix `P_α` whose `j`-th column is the bit-expansion of `T_α[j]`. -/
def s12MatrixZ (k low α : Nat) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if (s12Col k low α j.val).testBit i.val then 1 else 0

/-- Reduction of `P_α` to `Matrix (Fin k) (Fin k) (ZMod 2)`. -/
def s12MatrixF2 (k low α : Nat) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (s12MatrixZ k low α).map Int.cast

theorem s12Col_lt {k low α : Nat} (hlow : low < 2 ^ k) (hα : α < 2 ^ k) :
    ∀ j, s12Col k low α j < 2 ^ k
  | 0 => hα
  | j + 1 => gf2StepMod_lt hlow (s12Col_lt hlow hα j)

theorem s12Col_dvd {k low α : Nat} (hlow : low < 2 ^ k) (hα : α < 2 ^ k) (j : Nat) :
    gf2Poly k low ∣ natToPolyAux k (s12Col k low α j) - X ^ j * natToPolyAux k α := by
  induction j with
  | zero => simp [s12Col]
  | succ j ih =>
    dsimp only [s12Col]
    have hstep := gf2StepMod_dvd hlow (s12Col_lt hlow hα j)
    have hdiff : natToPolyAux k (gf2StepMod k low (s12Col k low α j)) -
        X ^ (j + 1) * natToPolyAux k α =
        (natToPolyAux k (gf2StepMod k low (s12Col k low α j)) - X * natToPolyAux k (s12Col k low α j)) +
        X * (natToPolyAux k (s12Col k low α j) - X ^ j * natToPolyAux k α) := by ring
    rw [hdiff]
    exact dvd_add hstep (dvd_mul_of_dvd_right ih X)

/-- Map a coordinate vector `v : Fin k → ZMod 2` to its polynomial `∑ i, C (v i) * X^i`. -/
noncomputable def vecToPoly {k : Nat} (v : Fin k → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin k, C (v i) * (X : Polynomial (ZMod 2)) ^ i.val

theorem vecToPoly_add {k : Nat} (u v : Fin k → ZMod 2) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  simp only [vecToPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem vecToPoly_coeff {k : Nat} (v : Fin k → ZMod 2) (i : Fin k) :
    (vecToPoly v).coeff i.val = v i := by
  unfold vecToPoly
  rw [coeff_finset_sum]
  have hterm : ∀ j : Fin k, (C (v j) * (X : Polynomial (ZMod 2)) ^ j.val).coeff i.val =
      if j = i then v i else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hji, Ne.symm this]
  simp [hterm]

theorem vecToPoly_degree_lt {k : Nat} (v : Fin k → ZMod 2) : (vecToPoly v).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  unfold vecToPoly
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : m ≠ j.val := by omega
  simp [hne]

theorem vecToPoly_natToPolyAux {k a : Nat} :
    vecToPoly (fun i : Fin k => if a.testBit i.val then (1 : ZMod 2) else 0) = natToPolyAux k a := by
  ext m
  rw [natToPolyAux_coeff]
  by_cases hm : m < k
  · have h := vecToPoly_coeff (fun i : Fin k => if a.testBit i.val then (1 : ZMod 2) else 0) ⟨m, hm⟩
    simpa [hm] using h
  · have hdeg : (vecToPoly (fun i : Fin k => if a.testBit i.val then (1 : ZMod 2) else 0)).degree < k :=
      vecToPoly_degree_lt _
    have hc0 := (Polynomial.degree_lt_iff_coeff_zero _ k).mp hdeg m (by omega)
    simp [hm, hc0]

/-- Key `S12` bridge: `vecToPoly (P_α *ᵥ v)` is congruent to `natToPolyAux k α * vecToPoly v` mod `f_k`. -/
theorem s12MatrixF2_mulVec_modEq {k low α : Nat} (hlow : low < 2 ^ k) (hα : α < 2 ^ k)
    (v : Fin k → ZMod 2) :
    gf2Poly k low ∣
      vecToPoly (s12MatrixF2 k low α *ᵥ v) - natToPolyAux k α * vecToPoly v := by
  have hlhs : vecToPoly (s12MatrixF2 k low α *ᵥ v) =
      ∑ j : Fin k, C (v j) * natToPolyAux k (s12Col k low α j.val) := by
    ext m
    rw [coeff_finset_sum]
    by_cases hm : m < k
    · have h1 := vecToPoly_coeff (s12MatrixF2 k low α *ᵥ v) ⟨m, hm⟩
      rw [h1, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.coeff_C_mul, natToPolyAux_coeff]
      simp only [s12MatrixF2, s12MatrixZ, Matrix.map_apply, Matrix.of_apply, hm, true_and]
      cases hbit : (s12Col k low α j.val).testBit m <;> simp
    · have hdeg := (Polynomial.degree_lt_iff_coeff_zero _ k).mp
        (vecToPoly_degree_lt (s12MatrixF2 k low α *ᵥ v)) m (by omega)
      rw [hdeg]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_C_mul, natToPolyAux_coeff]
      simp [hm]
  rw [hlhs]
  have hrhs : natToPolyAux k α * vecToPoly v =
      ∑ j : Fin k, C (v j) * (X ^ j.val * natToPolyAux k α) := by
    unfold vecToPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [hrhs, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (s12Col_dvd hlow hα j.val) _

/-- `S12` matrix `P_α` is invertible over `F_2` for every nonzero `α < 2^k` when `f_k` is irreducible. -/
theorem s12MatrixF2_mulVec_injective {k low α : Nat}
    (hf : Irreducible (gf2Poly k low)) (hlow : low < 2 ^ k) (hα0 : α ≠ 0) (hα : α < 2 ^ k) :
    Function.Injective (s12MatrixF2 k low α).mulVec := by
  let _ : Fact (Irreducible (gf2Poly k low)) := ⟨hf⟩
  have hα_poly_ne : AdjoinRoot.mk (gf2Poly k low) (natToPolyAux k α) ≠ 0 := by
    intro h0
    have hdvd : gf2Poly k low ∣ natToPolyAux k α := AdjoinRoot.mk_eq_zero.mp h0
    have hdeg_f : (gf2Poly k low).natDegree = k := gf2Poly_natDegree
    have hne : natToPolyAux k α ≠ 0 := by
      intro hzero
      have hex : ∃ i < k, α.testBit i = true := by
        by_contra hall; push Not at hall
        apply hα0
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < k
        · simp [hall i hi]
        · have hge : k ≤ i := by omega
          have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
          simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hα hpow)]
      obtain ⟨i, hi, hbit⟩ := hex
      have hc := congrArg (fun p => p.coeff i) hzero
      rw [natToPolyAux_coeff] at hc
      simp [hi, hbit] at hc
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := natToPolyAux_degree_lt k α
    have hnat_lt : (natToPolyAux k α).natDegree < k := by
      rw [Polynomial.degree_eq_natDegree hne] at hlt
      exact_mod_cast hlt
    omega
  intro v1 v2 heq
  have hsub : s12MatrixF2 k low α *ᵥ (v1 - v2) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have hdvd := s12MatrixF2_mulVec_modEq hlow hα (v1 - v2)
  rw [hsub] at hdvd
  have hv0 : vecToPoly (0 : Fin k → ZMod 2) = 0 := by simp [vecToPoly]
  rw [hv0, zero_sub, dvd_neg] at hdvd
  have hmk : AdjoinRoot.mk (gf2Poly k low) (natToPolyAux k α) *
      AdjoinRoot.mk (gf2Poly k low) (vecToPoly (v1 - v2)) = 0 := by
    rw [← map_mul, AdjoinRoot.mk_eq_zero]
    exact hdvd
  have hmk_v : AdjoinRoot.mk (gf2Poly k low) (vecToPoly (v1 - v2)) = 0 :=
    (mul_eq_zero.mp hmk).resolve_left hα_poly_ne
  have hdvd_v : gf2Poly k low ∣ vecToPoly (v1 - v2) := AdjoinRoot.mk_eq_zero.mp hmk_v
  have hvp0 : vecToPoly (v1 - v2) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_v hne
    have hlt := vecToPoly_degree_lt (v1 - v2)
    have hnat_lt : (vecToPoly (v1 - v2)).natDegree < k := by
      rw [Polynomial.degree_eq_natDegree hne] at hlt
      exact_mod_cast hlt
    have hdeg_f : (gf2Poly k low).natDegree = k := gf2Poly_natDegree
    omega
  funext i
  have hc := congrArg (fun p => p.coeff i.val) hvp0
  rw [vecToPoly_coeff, Polynomial.coeff_zero, Pi.sub_apply] at hc
  exact sub_eq_zero.mp hc

theorem s12MatrixF2_invertible {k low α : Nat}
    (hf : Irreducible (gf2Poly k low)) (hlow : low < 2 ^ k) (hα0 : α ≠ 0) (hα : α < 2 ^ k) :
    ∃ Q : Matrix (Fin k) (Fin k) (ZMod 2), s12MatrixF2 k low α * Q = 1 ∧ Q * s12MatrixF2 k low α = 1 := by
  have hinj := s12MatrixF2_mulVec_injective hf hlow hα0 hα
  have hsurj : Function.Surjective (s12MatrixF2 k low α).mulVec :=
    Finite.injective_iff_surjective.mp hinj
  let e : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  let Q : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hQmul : ∀ v, Q *ᵥ v = e.symm v := by
    intro v
    have hmul : s12MatrixF2 k low α *ᵥ (Q *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec]
      have hcol : ∀ j, (s12MatrixF2 k low α * Q) *ᵥ (Pi.single j 1) = Pi.single j 1 := by
        intro j
        rw [← Matrix.mulVec_mulVec]
        have hQj : Q *ᵥ Pi.single j 1 = e.symm (Pi.single j 1) := by
          ext i; simp [Q, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hQj]
        exact e.apply_symm_apply _
      have hv_eq : v = ∑ j : Fin k, v j • Pi.single j (1 : ZMod 2) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [Matrix.mulVec_sum]
      conv_rhs => rw [hv_eq]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mulVec_smul, hcol j]
    exact hinj (by rw [hmul]; exact (e.apply_symm_apply v).symm)
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    have h2 : (s12MatrixF2 k low α * Q) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hQmul]; exact e.apply_symm_apply _
    have h3 := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h3
  · ext i j
    have h2 : (Q * s12MatrixF2 k low α) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hQmul]; exact e.symm_apply_apply _
    have h3 := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h3

/-- Helper: `P_α` is linear in `α` (under bitwise XOR). -/
theorem s12MatrixF2_xor {k low α1 α2 : Nat} (_hlow : low < 2 ^ k) (_h1 : α1 < 2 ^ k) (_h2 : α2 < 2 ^ k) :
    s12MatrixF2 k low (α1 ^^^ α2) = s12MatrixF2 k low α1 + s12MatrixF2 k low α2 := by
  have hcol : ∀ j, s12Col k low (α1 ^^^ α2) j = s12Col k low α1 j ^^^ s12Col k low α2 j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [s12Col, gf2StepMod]
      rw [ih]
      have hsh : (s12Col k low α1 j ^^^ s12Col k low α2 j) <<< 1 =
          (s12Col k low α1 j <<< 1) ^^^ (s12Col k low α2 j <<< 1) := by
        apply Nat.eq_of_testBit_eq; intro t
        simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]
        by_cases ht : 1 ≤ t
        · simp [ht]
        · simp [ht]
      rw [hsh, Nat.testBit_xor]
      cases hb1 : (s12Col k low α1 j <<< 1).testBit k <;>
        cases hb2 : (s12Col k low α2 j <<< 1).testBit k <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
          ↓reduceIte, Bool.false_eq_true]
      all_goals
        apply Nat.eq_of_testBit_eq; intro t
        simp only [Nat.testBit_xor]
        cases ((s12Col k low α1 j <<< 1).testBit t) <;>
          cases ((s12Col k low α2 j <<< 1).testBit t) <;>
          cases (((1 <<< k) ||| low).testBit t) <;> rfl
  ext i j
  simp only [s12MatrixF2, s12MatrixZ, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
    hcol j.val, Nat.testBit_xor]
  cases ((s12Col k low α1 j.val).testBit i.val) <;>
    cases ((s12Col k low α2 j.val).testBit i.val) <;> decide

/-- Standard codimension-`C` dual subspace `S_C = { u ∈ F_2^k | u_i = 0 for i < k - C }`. -/
def dualSubspace (k C : Nat) : Finset (Fin k → ZMod 2) :=
  Finset.univ.filter (fun u => ∀ i : Fin k, i.val < k - C → u i = 0)

theorem card_dualSubspace {k C : Nat} (hC : C ≤ k) :
    (dualSubspace k C).card = 2 ^ C := by
  let e : { u : Fin k → ZMod 2 // u ∈ dualSubspace k C } ≃ (Fin C → ZMod 2) := {
    toFun := fun u j => u.1 ⟨k - C + j.val, by omega⟩
    invFun := fun w =>
      ⟨fun i => if h : i.val < k - C then 0 else w ⟨i.val - (k - C), by omega⟩, by
        simp only [dualSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [hi]⟩
    left_inv := fun u => by
      apply Subtype.ext
      funext i
      have hu := (Finset.mem_filter.mp u.2).2
      by_cases hi : i.val < k - C
      · simp [hi, hu i hi]
      · simp only [hi, ↓reduceDIte]
        exact congrArg u.1 (Fin.ext (by dsimp; omega))
    right_inv := fun w => by
      funext j
      have hnot : ¬ (k - C + j.val < k - C) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe] at hc
  simpa [ZMod.card] using hc

/-- **Exact 4-Line `S12` Dual Universality (`#113`/`#114`/`#115`):**
For any fixed nonzero `y ∈ F_2^k \ {0}` and codimension `C ≤ k`, as `α` ranges over the `2^k - 1`
nonzero elements of `GF(2^k)^×`, the number of `α ≠ 0` such that `y ∈ P_α^T (S_C)` is EXACTLY
`2^C - 1`, giving hit probability `(2^C - 1)/(2^k - 1) ≤ 2^{C - k}`! -/
theorem s12_dual_universality_card {k low C : Nat}
    (hf : Irreducible (gf2Poly k low)) (hlow : low < 2 ^ k) (hC : C ≤ k)
    (y : Fin k → ZMod 2) (hy : y ≠ 0) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun α => α.val ≠ 0 ∧ ∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = y)).card =
      2 ^ C - 1 := by
  -- Step 1: For every nonzero `u`, `α ↦ P_α^T *ᵥ u` is a bijection `Fin (2^k) → (Fin k → ZMod 2)`
  have hbij : ∀ u : Fin k → ZMod 2, u ≠ 0 →
      Function.Bijective (fun α : Fin (2 ^ k) => (s12MatrixF2 k low α.val)ᵀ *ᵥ u) := by
    intro u hu
    have hinj : Function.Injective (fun α : Fin (2 ^ k) => (s12MatrixF2 k low α.val)ᵀ *ᵥ u) := by
      intro α1 α2 heq
      by_contra hne
      have hxor_ne : α1.val ^^^ α2.val ≠ 0 := by
        intro h0
        apply hne
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro t
        have ht := congrArg (fun n => n.testBit t) h0
        rw [Nat.testBit_xor, Nat.zero_testBit] at ht
        cases h1 : α1.val.testBit t <;> cases h2 : α2.val.testBit t <;> simp_all
      have hxor_lt : α1.val ^^^ α2.val < 2 ^ k := lt_two_pow_xor α1.isLt α2.isLt
      have hker : (s12MatrixF2 k low (α1.val ^^^ α2.val))ᵀ *ᵥ u = 0 := by
        dsimp only at heq
        rw [s12MatrixF2_xor hlow α1.isLt α2.isLt, Matrix.transpose_add, Matrix.add_mulVec, heq]
        ext i; simp only [Pi.add_apply, Pi.zero_apply]
        have hadd0 : ∀ x : ZMod 2, x + x = 0 := by decide
        exact hadd0 _
      obtain ⟨Q, hPQ, _⟩ := s12MatrixF2_invertible hf hlow hxor_ne hxor_lt
      have hQT : Qᵀ * (s12MatrixF2 k low (α1.val ^^^ α2.val))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
      have hu0 : u = 0 := by
        calc u = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ u := (Matrix.one_mulVec u).symm
          _ = (Qᵀ * (s12MatrixF2 k low (α1.val ^^^ α2.val))ᵀ) *ᵥ u := by rw [hQT]
          _ = Qᵀ *ᵥ ((s12MatrixF2 k low (α1.val ^^^ α2.val))ᵀ *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Qᵀ *ᵥ 0 := by rw [hker]
          _ = 0 := Matrix.mulVec_zero _
      exact hu hu0
    have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → ZMod 2) := by
      simp [ZMod.card]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  -- Step 2: For each `α ≠ 0`, `P_α^T` is injective, so `u ∈ S_C \ {0}` with `P_α^T u = y` is unique!
  have hT_inj : ∀ α : Fin (2 ^ k), α.val ≠ 0 →
      Function.Injective ((s12MatrixF2 k low α.val)ᵀ).mulVec := by
    intro α hα0 u1 u2 heq
    obtain ⟨Q, hPQ, _⟩ := s12MatrixF2_invertible hf hlow hα0 α.isLt
    have hQT : Qᵀ * (s12MatrixF2 k low α.val)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    calc u1 = (Qᵀ * (s12MatrixF2 k low α.val)ᵀ) *ᵥ u1 := by rw [hQT, Matrix.one_mulVec]
      _ = Qᵀ *ᵥ ((s12MatrixF2 k low α.val)ᵀ *ᵥ u1) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Qᵀ *ᵥ ((s12MatrixF2 k low α.val)ᵀ *ᵥ u2) := by rw [heq]
      _ = (Qᵀ * (s12MatrixF2 k low α.val)ᵀ) *ᵥ u2 := Matrix.mulVec_mulVec _ _ _
      _ = u2 := by rw [hQT, Matrix.one_mulVec]
  -- Step 3: Explicit bijection between `{ α ≠ 0 | ∃ u ∈ S_C, P_α^T u = y }` and `S_C \ {0}`!
  let S_nz := (dualSubspace k C).erase 0
  let LHS := (Finset.univ : Finset (Fin (2 ^ k))).filter
    (fun α => α.val ≠ 0 ∧ ∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = y)
  have h0_zero : ∀ u : Fin k → ZMod 2, (s12MatrixF2 k low 0)ᵀ *ᵥ u = 0 := by
    have hcol0 : ∀ j, s12Col k low 0 j = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => simp [s12Col, ih, gf2StepMod]
    intro u; ext i
    simp [Matrix.mulVec, dotProduct, s12MatrixF2, s12MatrixZ, hcol0]
  have hcard_eq : LHS.card = S_nz.card := by
    refine Finset.card_bij (fun α hα => Classical.choose (Finset.mem_filter.mp hα).2.2) ?_ ?_ ?_
    · intro α hα
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hα).2.2
      refine Finset.mem_erase.mpr ⟨?_, hspec.1⟩
      intro hu0
      rw [hu0, Matrix.mulVec_zero] at hspec
      exact hy hspec.2.symm
    · intro α1 hα1 α2 hα2 heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hα1).2.2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hα2).2.2
      set u := Classical.choose (Finset.mem_filter.mp hα1).2.2
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, Matrix.mulVec_zero] at h1; exact hy h1.2.symm
      rw [← heq] at h2
      exact (hbij u hu0).1 (h1.2.trans h2.2.symm)
    · intro u hu
      obtain ⟨hu0, huS⟩ := Finset.mem_erase.mp hu
      obtain ⟨α, hαeq⟩ := (hbij u hu0).2 y
      dsimp only at hαeq
      have hα0 : α.val ≠ 0 := by
        intro h0
        rw [h0, h0_zero] at hαeq
        exact hy hαeq.symm
      have hα_mem : α ∈ LHS :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα0, u, huS, hαeq⟩
      refine ⟨α, hα_mem, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hα_mem).2.2
      exact hT_inj α hα0 (hspec.2.trans hαeq.symm)
  rw [hcard_eq]
  have h0_mem : (0 : Fin k → ZMod 2) ∈ dualSubspace k C := by
    simp [dualSubspace]
  rw [Finset.card_erase_of_mem h0_mem, card_dualSubspace hC]

/-- Real probability form of `S12` dual universality: `(2^C - 1) / (2^k - 1) ≤ 2^C / 2^k = 2^{-(k - C)}`. -/
theorem s12_dual_universality_prob {k C : Nat} (hC : C ≤ k) :
    ((2 ^ C - 1 : Nat) : ℝ) / ((2 ^ k - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ C / (2 : ℝ) ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hC0 : C = 0 := by omega
    subst hC0; norm_num
  · have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.pos_of_ne_zero hk0)
        simpa using this
      exact_mod_cast (by omega : 1 < 2 ^ k)
    have h2C_le : (2 : ℝ) ^ C ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) hC
    have h2C_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast Nat.one_le_two_pow
    have hcastC : ((2 ^ C - 1 : Nat) : ℝ) = (2 : ℝ) ^ C - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    have hcastk : ((2 ^ k - 1 : Nat) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    rw [hcastC, hcastk, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

/-! ## Section 4: Exact Multi-Cycle Flag Sublattice Tower & Homomorphism `φ_m` (`flag_hom_ker_eq`) -/

/-- A single-cycle invertible-mod-2 integer matrix `P : Matrix (Fin k) (Fin k) ℤ`. -/
structure InvMod2Matrix (k : Nat) where
  P : Matrix (Fin k) (Fin k) ℤ
  Q : Matrix (Fin k) (Fin k) (ZMod 2)
  hPQ : P.map Int.cast * Q = 1
  hQP : Q * P.map Int.cast = 1

/-- Construct an `InvMod2Matrix k` from any nonzero `α < 2^k` and irreducible `f_k`. -/
noncomputable def s12InvMod2Matrix {k low α : Nat}
    (hf : Irreducible (gf2Poly k low)) (hlow : low < 2 ^ k) (hα0 : α ≠ 0) (hα : α < 2 ^ k) :
    InvMod2Matrix k :=
  let h := s12MatrixF2_invertible hf hlow hα0 hα
  ⟨s12MatrixZ k low α, Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- Single-cycle flag sublattice `M_j = { w ∈ ℤ^k | ∀ i ≥ k - C, 2 ∣ (P *ᵥ w)_i }`. -/
def cycleSublattice {k : Nat} (M : InvMod2Matrix k) (C : Nat) : AddSubgroup (Fin k → ℤ) where
  carrier := { w | ∀ i : Fin k, k - C ≤ i.val → (2 : ℤ) ∣ (M.P *ᵥ w) i }
  add_mem' := fun ha hb i hi => by
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact dvd_add (ha i hi) (hb i hi)
  zero_mem' := fun i _ => by simp [Matrix.mulVec_zero]
  neg_mem' := fun ha i hi => by
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    exact dvd_neg.mpr (ha i hi)

theorem cycleSublattice_zero {k : Nat} (M : InvMod2Matrix k) :
    cycleSublattice M 0 = ⊤ := by
  ext w
  simp only [cycleSublattice, AddSubgroup.mem_mk, AddSubgroup.mem_top, iff_true]
  intro i hi; omega

theorem cycleSublattice_mono {k : Nat} (M : InvMod2Matrix k) {C1 C2 : Nat} (h : C1 ≤ C2) :
    cycleSublattice M C2 ≤ cycleSublattice M C1 :=
  fun _ hw i hi => hw i (by omega)

private lemma int_dvd_two_iff_zmod2 {x : ℤ} : (2 : ℤ) ∣ x ↔ (x : ZMod 2) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    rw [Int.cast_mul, h2, zero_mul]
  · intro h
    have h2 : ((2 : ℕ) : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h
    simpa using h2

private lemma mulVec_map_intCast {k : Nat} (P : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) (i : Fin k) :
    ((P *ᵥ w) i : ZMod 2) = (P.map Int.cast *ᵥ (fun j => (w j : ZMod 2))) i := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply]

/-- At full codimension `C = k`, `cycleSublattice M k = 2 ℤ^k`. -/
theorem cycleSublattice_full {k : Nat} (M : InvMod2Matrix k) (w : Fin k → ℤ) :
    w ∈ cycleSublattice M k ↔ ∃ v : Fin k → ℤ, w = 2 • v := by
  constructor
  · intro hw
    have h0 : M.P.map Int.cast *ᵥ (fun j => (w j : ZMod 2)) = 0 := by
      ext i
      rw [← mulVec_map_intCast, Pi.zero_apply]
      exact int_dvd_two_iff_zmod2.mp (hw i (by omega))
    have hw0 : (fun j => (w j : ZMod 2)) = 0 := by
      calc (fun j => (w j : ZMod 2))
          = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ _ := (Matrix.one_mulVec _).symm
        _ = (M.Q * M.P.map Int.cast) *ᵥ _ := by rw [M.hQP]
        _ = M.Q *ᵥ (M.P.map Int.cast *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    refine ⟨fun j => w j / 2, ?_⟩
    funext j
    have hj : (2 : ℤ) ∣ w j := int_dvd_two_iff_zmod2.mpr (congrFun hw0 j)
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact (Int.mul_ediv_cancel' hj).symm
  · rintro ⟨v, rfl⟩ i _
    have hmul : M.P *ᵥ (2 • v) = 2 • (M.P *ᵥ v) := Matrix.mulVec_smul M.P 2 v
    rw [hmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact dvd_mul_right 2 _

/-- Single-cycle coset homomorphism `φ : M_{cur} → F_2^{k - C_cur + C_prev}`:
- Low `k - C_cur` bits: `(u_i : ZMod 2)` for `i < k - C_cur`.
- High `C_prev` bits: `((u_i / 2 : ℤ) : ZMod 2)` for `i ≥ k - C_prev`. -/
def cyclePhi {k : Nat} (M : InvMod2Matrix k) (C_prev C_cur : Nat)
    (hC : C_prev ≤ C_cur) (hCk : C_cur ≤ k) :
    cycleSublattice M C_cur →+ (Fin ((k - C_cur) + C_prev) → ZMod 2) where
  toFun := fun w idx =>
    if h : idx.val < k - C_cur then
      ((M.P *ᵥ w.1) ⟨idx.val, by omega⟩ : ZMod 2)
    else
      (((M.P *ᵥ w.1) ⟨k - C_prev + (idx.val - (k - C_cur)), by omega⟩ / 2 : ℤ) : ZMod 2)
  map_zero' := by
    ext idx
    split <;> simp [Matrix.mulVec_zero]
  map_add' := fun w1 w2 => by
    ext idx
    simp only [AddSubgroup.coe_add, Matrix.mulVec_add, Pi.add_apply]
    split
    · push_cast; rfl
    · rename_i hnot
      set j : Fin k := ⟨k - C_prev + (idx.val - (k - C_cur)), by omega⟩
      have hge : k - C_cur ≤ j.val := by dsimp [j]; omega
      have h1 : (2 : ℤ) ∣ (M.P *ᵥ w1.1) j := w1.2 j hge
      have h2 : (2 : ℤ) ∣ (M.P *ᵥ w2.1) j := w2.2 j hge
      obtain ⟨q1, hq1⟩ := h1
      obtain ⟨q2, hq2⟩ := h2
      rw [hq1, hq2, ← mul_add]
      have hd1 : (2 * (q1 + q2)) / 2 = q1 + q2 := Int.mul_ediv_cancel_left _ (by omega)
      have hd2 : (2 * q1) / 2 = q1 := Int.mul_ediv_cancel_left _ (by omega)
      have hd3 : (2 * q2) / 2 = q2 := Int.mul_ediv_cancel_left _ (by omega)
      rw [hd1, hd2, hd3]
      push_cast; rfl

/-- Exact kernel characterization for a single cycle: `ker(cyclePhi) = 2 M_{prev}`. -/
theorem cyclePhi_ker_eq {k : Nat} (M : InvMod2Matrix k) (C_prev C_cur : Nat)
    (hC : C_prev ≤ C_cur) (hCk : C_cur ≤ k) (w : cycleSublattice M C_cur) :
    cyclePhi M C_prev C_cur hC hCk w = 0 ↔ ∃ v ∈ cycleSublattice M C_prev, w.1 = 2 • v := by
  constructor
  · intro h0
    have hw_full : w.1 ∈ cycleSublattice M k := by
      intro i _
      by_cases hi : i.val < k - C_cur
      · have hidx := congrFun h0 ⟨i.val, by omega⟩
        simp only [cyclePhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceDIte,
          Pi.zero_apply] at hidx
        exact int_dvd_two_iff_zmod2.mpr hidx
      · exact w.2 i (by omega)
    obtain ⟨v, hv⟩ := (cycleSublattice_full M w.1).mp hw_full
    refine ⟨v, ?_, hv⟩
    intro i hi
    have hidx := congrFun h0 ⟨(k - C_cur) + (i.val - (k - C_prev)), by omega⟩
    have hnot : ¬ ((k - C_cur) + (i.val - (k - C_prev)) < k - C_cur) := by omega
    simp only [cyclePhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hnot, ↓reduceDIte,
      Pi.zero_apply] at hidx
    have hi_eq : (⟨k - C_prev + ((k - C_cur) + (i.val - (k - C_prev)) - (k - C_cur)), by omega⟩ : Fin k) = i := by
      ext; dsimp; omega
    rw [hi_eq, hv, Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Int.mul_ediv_cancel_left _ (by omega)] at hidx
    exact int_dvd_two_iff_zmod2.mpr hidx
  · rintro ⟨v, hv, hw⟩
    ext idx
    simp only [cyclePhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    rw [hw, Matrix.mulVec_smul]
    split
    · simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      exact int_dvd_two_iff_zmod2.mp (dvd_mul_right 2 _)
    · simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [Int.mul_ediv_cancel_left _ (by omega)]
      exact int_dvd_two_iff_zmod2.mp (hv ⟨k - C_prev + (idx.val - (k - C_cur)), by omega⟩ (by dsimp; omega))

/-- Surjectivity of `cyclePhi` onto `F_2^{a_m}` (constructive lift). -/
theorem cyclePhi_surjective {k : Nat} (M : InvMod2Matrix k) (C_prev C_cur : Nat)
    (hC : C_prev ≤ C_cur) (hCk : C_cur ≤ k) :
    Function.Surjective (cyclePhi M C_prev C_cur hC hCk) := by
  intro target
  let QZ : Matrix (Fin k) (Fin k) ℤ := M.Q.map (fun x => (ZMod.val x : ℤ))
  have hlift : ∀ u : Fin k → ZMod 2,
      ∃ w : Fin k → ℤ, ∀ i : Fin k, ((M.P *ᵥ w) i : ZMod 2) = u i := by
    intro u
    refine ⟨QZ *ᵥ (fun j => (ZMod.val (u j) : ℤ)), fun i => ?_⟩
    rw [mulVec_map_intCast]
    have hQZ : (fun j => ((QZ *ᵥ (fun r => (ZMod.val (u r) : ℤ))) j : ZMod 2)) = M.Q *ᵥ u := by
      ext j
      rw [mulVec_map_intCast]
      have hQm : QZ.map Int.cast = M.Q := by
        ext r s; simp [QZ]
      have hum : (fun r => ((ZMod.val (u r) : ℤ) : ZMod 2)) = u := by
        ext r; simp
      rw [hQm, hum]
    rw [hQZ, Matrix.mulVec_mulVec, M.hPQ, Matrix.one_mulVec]
  -- Step 1: Lift the low `k - C_cur` bits (`b0`)
  let u0 : Fin k → ZMod 2 := fun i =>
    if h : i.val < k - C_cur then target ⟨i.val, by omega⟩ else 0
  obtain ⟨w0, hw0⟩ := hlift u0
  have hw0_mem : w0 ∈ cycleSublattice M C_cur := by
    intro i hi
    apply int_dvd_two_iff_zmod2.mpr
    rw [hw0 i]
    have hnot : ¬ i.val < k - C_cur := by omega
    simp [u0, hnot]
  -- Step 2: Adjust the high `C_prev` bits (`b1`) by `2 • w1`
  let u1 : Fin k → ZMod 2 := fun i =>
    if h : k - C_prev ≤ i.val then
      target ⟨(k - C_cur) + (i.val - (k - C_prev)), by omega⟩ - (((M.P *ᵥ w0) i / 2 : ℤ) : ZMod 2)
    else 0
  obtain ⟨w1, hw1⟩ := hlift u1
  have hw_mem : w0 + 2 • w1 ∈ cycleSublattice M C_cur := by
    apply (cycleSublattice M C_cur).add_mem hw0_mem
    intro i _
    rw [Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact dvd_mul_right 2 _
  have h2v : ∀ j : Fin k, (M.P *ᵥ (2 • w1)) j = 2 * (M.P *ᵥ w1) j := fun j => by
    rw [Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨⟨w0 + 2 • w1, hw_mem⟩, ?_⟩
  ext idx
  simp only [cyclePhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Matrix.mulVec_add]
  simp only [Pi.add_apply]
  by_cases hlt : idx.val < k - C_cur
  · simp only [hlt, ↓reduceDIte, h2v]
    have h2 : ((2 * (M.P *ᵥ w1) ⟨idx.val, by omega⟩ : ℤ) : ZMod 2) = 0 :=
      int_dvd_two_iff_zmod2.mp (dvd_mul_right 2 _)
    rw [Int.cast_add, h2, add_zero, hw0]
    simp [u0, hlt]
  · simp only [hlt, ↓reduceDIte, h2v]
    set j : Fin k := ⟨k - C_prev + (idx.val - (k - C_cur)), by omega⟩
    have hj_ge : k - C_prev ≤ j.val := by dsimp [j]; omega
    have hdiv : ((M.P *ᵥ w0) j + 2 * (M.P *ᵥ w1) j) / 2 =
        (M.P *ᵥ w0) j / 2 + (M.P *ᵥ w1) j := by
      have h2w0 : (2 : ℤ) ∣ (M.P *ᵥ w0) j := hw0_mem j (by omega)
      obtain ⟨q0, hq0⟩ := h2w0
      rw [hq0, ← mul_add, Int.mul_ediv_cancel_left _ (by omega),
        Int.mul_ediv_cancel_left _ (by omega)]
    rw [hdiv, Int.cast_add, hw1 j]
    simp only [u1, hj_ge, ↓reduceDIte]
    have hidx_eq : (⟨(k - C_cur) + (j.val - (k - C_prev)), by omega⟩ : Fin ((k - C_cur) + C_prev)) = idx := by
      ext; dsimp [j]; omega
    rw [hidx_eq]
    ring

/-- Bit-sliced `mod 4` accumulator (`#115`/`#117`) matches exact `u = P *ᵥ v mod 4` bit-for-bit. -/
def bitSliceMod4Step (col : Nat) (vi : ℤ) (acc0 acc1 : Nat) : Nat × Nat :=
  let b0 := if vi % 2 = 1 then col else 0
  let b1 := if (vi / 2) % 2 = 1 then col else 0
  (acc0 ^^^ b0, acc1 ^^^ b1 ^^^ (acc0 &&& b0))

private lemma int_mod4_shift (q c : ℤ) :
    (4 * q + c) % 2 = c % 2 ∧ ((4 * q + c) / 2) % 2 = (c / 2) % 2 := by
  have hd : (4 * q + c) / 2 = 2 * q + c / 2 := by omega
  exact ⟨by omega, by rw [hd]; omega⟩

theorem bitSliceMod4Step_spec (col : Nat) (vi : ℤ) (acc0 acc1 i : Nat) (u : ℤ)
    (hu0 : (u % 2 = 1) ↔ acc0.testBit i = true)
    (hu1 : ((u / 2) % 2 = 1) ↔ acc1.testBit i = true) :
    let u' := u + (if col.testBit i then 1 else 0) * vi
    let (acc0', acc1') := bitSliceMod4Step col vi acc0 acc1
    ((u' % 2 = 1) ↔ acc0'.testBit i = true) ∧
    (((u' / 2) % 2 = 1) ↔ acc1'.testBit i = true) := by
  dsimp only [bitSliceMod4Step]
  cases hci : col.testBit i
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    have hb0 : (if vi % 2 = 1 then col else 0).testBit i = false := by
      split <;> simp [hci]
    have hb1 : (if (vi / 2) % 2 = 1 then col else 0).testBit i = false := by
      split <;> simp [hci]
    simp [Nat.testBit_xor, Nat.testBit_and, hb0, hb1, hu0, hu1]
  · simp only [↓reduceIte, one_mul, Nat.testBit_xor, Nat.testBit_and]
    set qu := u / 2 / 2
    set qv := vi / 2 / 2
    have hu_decomp : u = 4 * qu + 2 * ((u / 2) % 2) + u % 2 := by
      have h1 : 2 * (u / 2) + u % 2 = u := Int.mul_ediv_add_emod u 2
      have h2 : 2 * qu + (u / 2) % 2 = u / 2 := Int.mul_ediv_add_emod (u / 2) 2
      omega
    have hv_decomp : vi = 4 * qv + 2 * ((vi / 2) % 2) + vi % 2 := by
      have h1 : 2 * (vi / 2) + vi % 2 = vi := Int.mul_ediv_add_emod vi 2
      have h2 : 2 * qv + (vi / 2) % 2 = vi / 2 := Int.mul_ediv_add_emod (vi / 2) 2
      omega
    have hmod2 : vi % 2 = 0 ∨ vi % 2 = 1 := by omega
    have hmod4 : (vi / 2) % 2 = 0 ∨ (vi / 2) % 2 = 1 := by omega
    have hu_mod2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hu_mod4 : (u / 2) % 2 = 0 ∨ (u / 2) % 2 = 1 := by omega
    have hba0 : acc0.testBit i = decide (u % 2 = 1) := by
      cases h : acc0.testBit i
      · simp [h] at hu0; simp [hu0]
      · simp [h] at hu0; simp [hu0]
    have hba1 : acc1.testBit i = decide ((u / 2) % 2 = 1) := by
      cases h : acc1.testBit i
      · simp [h] at hu1; simp [hu1]
      · simp [h] at hu1; simp [hu1]
    have hsum_eq : u + vi = 4 * (qu + qv) + (2 * (u / 2 % 2) + u % 2 + 2 * (vi / 2 % 2) + vi % 2) := by
      omega
    rw [hsum_eq, (int_mod4_shift _ _).1, (int_mod4_shift _ _).2, hba0, hba1]
    rcases hmod2 with hv0 | hv0 <;> rcases hmod4 with hv1 | hv1 <;>
      rcases hu_mod2 with ha0 | ha0 <;> rcases hu_mod4 with ha1 | ha1
    all_goals
      simp [hv0, hv1, ha0, ha1, hci]

/-! ### Multi-Cycle Flag Tower (`M_0 ⊃ ... ⊃ 2 M_0 ⊃ ... ⊃ 2^C M_0`) -/

/-- Specification of a multi-cycle nested `F_2^k` flag sublattice tower of `numCycles` cycles. -/
structure FlagTower (k : Nat) where
  numCycles : Nat
  cycleLen : Fin numCycles → Nat
  hLenPos : ∀ c, 1 ≤ cycleLen c
  mats : Fin numCycles → InvMod2Matrix k
  /-- Cumulative codimensions within cycle `c`: `0 = C_0 ≤ C_1 ≤ ... ≤ C_{L_c} = k`. -/
  cumC : (c : Fin numCycles) → Nat → Nat
  hC0 : ∀ c, cumC c 0 = 0
  hCmono : ∀ c j, j < cycleLen c → cumC c j ≤ cumC c (j + 1)
  hCend : ∀ c, cumC c (cycleLen c) = k

theorem FlagTower.cumC_le_k {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) {j : Nat}
    (hj : j ≤ T.cycleLen c) : T.cumC c j ≤ k := by
  have hstep : ∀ d, j + d ≤ T.cycleLen c → T.cumC c j ≤ T.cumC c (j + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hle
      exact le_trans (ih (by omega)) (T.hCmono c (j + d) (by omega))
  calc T.cumC c j ≤ T.cumC c (j + (T.cycleLen c - j)) := hstep (T.cycleLen c - j) (by omega)
    _ = T.cumC c (T.cycleLen c) := by rw [Nat.add_sub_cancel' hj]
    _ = k := T.hCend c

/-- Sublattice at cycle `c` (`0 ≤ c < numCycles`) and local step `j` (`0 ≤ j ≤ cycleLen c`):
`M_{(c, j)} = 2^c · cycleSublattice (T.mats c) (T.cumC c j)`. -/
def FlagTower.sublattice {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat) :
    AddSubgroup (Fin k → ℤ) where
  carrier := { w | ∃ u ∈ cycleSublattice (T.mats c) (T.cumC c j), w = (2 ^ c.val : Nat) • u }
  add_mem' := by
    rintro _ _ ⟨u1, h1, rfl⟩ ⟨u2, h2, rfl⟩
    exact ⟨u1 + u2, (cycleSublattice _ _).add_mem h1 h2, (smul_add _ _ _).symm⟩
  zero_mem' := ⟨0, (cycleSublattice _ _).zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨-u, (cycleSublattice _ _).neg_mem hu, (smul_neg _ _).symm⟩

/-- Cycle-boundary continuity: end of cycle `c` (`j = cycleLen c`) equals start of cycle `c + 1`
(`j = 0`), namely `2^{c + 1} ℤ^k`! -/
theorem FlagTower.cycle_boundary_eq {k : Nat} (T : FlagTower k)
    (c : Fin T.numCycles) (cNext : Fin T.numCycles) (hnext : cNext.val = c.val + 1) :
    T.sublattice c (T.cycleLen c) = T.sublattice cNext 0 := by
  ext w
  simp only [FlagTower.sublattice, AddSubgroup.mem_mk, T.hCend c, T.hC0 cNext,
    cycleSublattice_zero, AddSubgroup.mem_top, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, rfl⟩ := (cycleSublattice_full (T.mats c) u).mp hu
    refine ⟨v, ?_⟩
    rw [hnext, Nat.pow_succ, mul_smul]
  · rintro ⟨v, rfl⟩
    refine ⟨2 • v, (cycleSublattice_full (T.mats c) (2 • v)).mpr ⟨v, rfl⟩, ?_⟩
    rw [hnext, Nat.pow_succ, mul_smul]

/-- Helper: divide a vector in `T.sublattice c j` by `2^c` into `cycleSublattice`. -/
def FlagTower.divPow2 {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat)
    (w : T.sublattice c j) : cycleSublattice (T.mats c) (T.cumC c j) :=
  ⟨fun i => w.1 i / (2 ^ c.val : ℤ), by
    obtain ⟨u0, hu0, hw⟩ := w.2
    have heq : (fun i => w.1 i / (2 ^ c.val : ℤ)) = u0 := by
      funext i
      rw [hw, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact Int.mul_ediv_cancel_left _ (by positivity)
    rwa [heq]⟩

/-- Exact multi-cycle coset homomorphism `φ_{(c, j)} : M_{(c, j)} → F_2^{a_m}` for `1 ≤ j ≤ cycleLen c`. -/
def FlagTower.flagPhi {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat)
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.cycleLen c) :
    T.sublattice c j →+ (Fin ((k - T.cumC c j) + T.cumC c (j - 1)) → ZMod 2) :=
  let hC : T.cumC c (j - 1) ≤ T.cumC c j := by
    have := T.hCmono c (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  let hCk : T.cumC c j ≤ k := T.cumC_le_k c hj2
  { toFun := fun w => cyclePhi (T.mats c) (T.cumC c (j - 1)) (T.cumC c j) hC hCk (T.divPow2 c j w)
    map_zero' := by
      have hz : T.divPow2 c j 0 = 0 := by
        apply Subtype.ext; funext i; simp [FlagTower.divPow2]
      rw [hz, map_zero]
    map_add' := fun w1 w2 => by
      obtain ⟨u1, hu1, hw1⟩ := w1.2
      obtain ⟨u2, hu2, hw2⟩ := w2.2
      have hd1 : T.divPow2 c j w1 = ⟨u1, hu1⟩ := by
        apply Subtype.ext; funext i
        dsimp only [FlagTower.divPow2]
        rw [hw1, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      have hd2 : T.divPow2 c j w2 = ⟨u2, hu2⟩ := by
        apply Subtype.ext; funext i
        dsimp only [FlagTower.divPow2]
        rw [hw2, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      have hd12 : T.divPow2 c j (w1 + w2) = ⟨u1, hu1⟩ + ⟨u2, hu2⟩ := by
        apply Subtype.ext; funext i
        dsimp only [FlagTower.divPow2]
        change (w1.1 i + w2.1 i) / (2 ^ c.val : ℤ) = u1 i + u2 i
        rw [hw1, hw2, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, ← mul_add, Int.mul_ediv_cancel_left _ (by positivity)]
      rw [hd12, hd1, hd2, map_add] }

/-- **Main Flag Homomorphism Kernel Theorem (`flag_hom_ker_eq`):**
For every cycle `c` and local level `1 ≤ j ≤ cycleLen c`, `ker φ_m = 2 M_{m-1}`! -/
theorem flag_hom_ker_eq {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat)
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.cycleLen c) (w : T.sublattice c j) :
    T.flagPhi c j hj1 hj2 w = 0 ↔ ∃ v ∈ T.sublattice c (j - 1), w.1 = 2 • v := by
  obtain ⟨u, hu, hw⟩ := w.2
  have hdiv : T.divPow2 c j w = ⟨u, hu⟩ := by
    apply Subtype.ext; funext i
    dsimp only [FlagTower.divPow2]
    rw [hw, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  have hC : T.cumC c (j - 1) ≤ T.cumC c j := by
    have := T.hCmono c (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  have hCk : T.cumC c j ≤ k := T.cumC_le_k c hj2
  have hphi : T.flagPhi c j hj1 hj2 w =
      cyclePhi (T.mats c) (T.cumC c (j - 1)) (T.cumC c j) hC hCk ⟨u, hu⟩ := by
    dsimp only [FlagTower.flagPhi]
    exact congrArg (cyclePhi (T.mats c) (T.cumC c (j - 1)) (T.cumC c j) hC hCk) hdiv
  rw [hphi, cyclePhi_ker_eq]
  constructor
  · rintro ⟨v0, hv0, hu2⟩
    refine ⟨(2 ^ c.val : Nat) • v0, ⟨v0, hv0, rfl⟩, ?_⟩
    change u = 2 • v0 at hu2
    rw [hw, hu2, smul_comm]
  · rintro ⟨v, ⟨v0, hv0, rfl⟩, hw2⟩
    refine ⟨v0, hv0, ?_⟩
    rw [hw, smul_comm] at hw2
    funext i
    have hi := congrFun hw2 i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hi
    have hpos : (2 : ℤ) ^ c.val ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (by simpa [Pi.smul_apply, nsmul_eq_mul] using hi)

/-- **Coset Collision Criterion (`flag_hom_eq_iff_half_sum_mem`):**
For `w₁, w₂ ∈ M_m`, `φ_m(w₁) = φ_m(w₂) ↔ (w₁ + w₂)/2 ∈ M_{m-1}` (i.e. `∃ v ∈ M_{m-1}, w₁ + w₂ = 2 • v`). -/
theorem flag_hom_eq_iff_half_sum_mem {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat)
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.cycleLen c) (w1 w2 : T.sublattice c j) :
    T.flagPhi c j hj1 hj2 w1 = T.flagPhi c j hj1 hj2 w2 ↔
      ∃ v ∈ T.sublattice c (j - 1), w1.1 + w2.1 = 2 • v := by
  have heq : T.flagPhi c j hj1 hj2 w1 = T.flagPhi c j hj1 hj2 w2 ↔
      T.flagPhi c j hj1 hj2 (w1 + w2) = 0 := by
    rw [map_add]
    constructor
    · intro h; rw [h]; ext i; simp only [Pi.add_apply, Pi.zero_apply]
      have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h0 _
    · intro h; ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have heq2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact heq2 _ _ hi
  rw [heq, flag_hom_ker_eq]
  rfl

/-- Surjectivity of the multi-cycle flag homomorphism `φ_m : M_m ↠ F_2^{a_m}`. -/
theorem flagPhi_surjective {k : Nat} (T : FlagTower k) (c : Fin T.numCycles) (j : Nat)
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.cycleLen c) :
    Function.Surjective (T.flagPhi c j hj1 hj2) := by
  intro y
  have hC : T.cumC c (j - 1) ≤ T.cumC c j := by
    have := T.hCmono c (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  have hCk : T.cumC c j ≤ k := T.cumC_le_k c hj2
  obtain ⟨u, hu⟩ := cyclePhi_surjective (T.mats c) (T.cumC c (j - 1)) (T.cumC c j) hC hCk y
  refine ⟨⟨(2 ^ c.val : Nat) • u.1, ⟨u.1, u.2, rfl⟩⟩, ?_⟩
  have hdiv : T.divPow2 c j ⟨(2 ^ c.val : Nat) • u.1, ⟨u.1, u.2, rfl⟩⟩ = u := by
    apply Subtype.ext; funext i
    dsimp only [FlagTower.divPow2]
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  change cyclePhi (T.mats c) (T.cumC c (j - 1)) (T.cumC c j) hC hCk
      (T.divPow2 c j ⟨(2 ^ c.val : Nat) • u.1, ⟨u.1, u.2, rfl⟩⟩) = y
  rw [hdiv]
  exact hu

/-! ## Section 5: Deterministic Dual-Gaussian Monotonicity (`B7`) & `5 · δ_m` Single-Markov Bound -/

/-- Squared Euclidean norm `∑_i v_i^2` (matching `GaussianTheta.vecSqNorm`). -/
noncomputable def vecSqNorm {k : Nat} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (v i) ^ 2

theorem vecSqNorm_nonneg {k : Nat} (v : Fin k → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Elementary `ℓ^1 ↪ ℓ^p` inequality for nonnegative summable families (`p ≥ 1`):
`∑' i, (f i)^p ≤ (∑' i, f i)^p`. -/
theorem tsum_rpow_le_rpow_tsum {α : Type*} {f : α → ℝ} {p : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : Summable f) (hp : 1 ≤ p) :
    Summable (fun i => (f i) ^ p) ∧ (∑' i, (f i) ^ p) ≤ (∑' i, f i) ^ p := by
  set T := ∑' i, f i
  have hT_nn : 0 ≤ T := tsum_nonneg hf
  by_cases hT0 : T = 0
  · have hf0 : ∀ i, f i = 0 := by
      intro i
      have hle : f i ≤ T := hsum.le_tsum i (fun j _ => hf j)
      linarith [hf i]
    have hfp0 : (fun i => (f i) ^ p) = fun _ => (0 : ℝ) := by
      funext i; rw [hf0 i, Real.zero_rpow (by linarith)]
    rw [hfp0]
    exact ⟨summable_zero, by rw [tsum_zero, hT0, Real.zero_rpow (by linarith)]⟩
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    have hpt : ∀ i, (f i) ^ p ≤ T ^ (p - 1) * f i := by
      intro i
      have hle : f i ≤ T := hsum.le_tsum i (fun j _ => hf j)
      have hdiv_le : f i / T ≤ 1 := (div_le_one hT_pos).mpr hle
      have hdiv_nn : 0 ≤ f i / T := div_nonneg (hf i) hT_pos.le
      have hrp : (f i / T) ^ p ≤ f i / T :=
        Real.rpow_le_self_of_le_one hdiv_nn hdiv_le hp
      rw [Real.div_rpow (hf i) hT_pos.le] at hrp
      have hmul := mul_le_mul_of_nonneg_right hrp (Real.rpow_pos_of_pos hT_pos p).le
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT_pos p).ne'] at hmul
      have hTpow : (f i / T) * T ^ p = T ^ (p - 1) * f i := by
        have hT1 : T ^ p * T⁻¹ = T ^ (p - 1) := by
          rw [← Real.rpow_neg_one T, ← Real.rpow_add hT_pos, sub_eq_add_neg]
        calc (f i / T) * T ^ p = (T ^ p * T⁻¹) * f i := by ring
          _ = T ^ (p - 1) * f i := by rw [hT1]
      linarith
    have hsum_p : Summable (fun i => (f i) ^ p) :=
      Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hf i) p) hpt (hsum.mul_left _)
    refine ⟨hsum_p, ?_⟩
    calc (∑' i, (f i) ^ p)
        ≤ ∑' i, (T ^ (p - 1) * f i) := hsum_p.tsum_le_tsum hpt (hsum.mul_left _)
      _ = T ^ (p - 1) * T := tsum_mul_left
      _ = T ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hT_pos, Real.rpow_one]

/-- Nonzero dual Gaussian mass `ρ_{1/r}(S \ {0})` for a subset `S ⊆ ℤ^k` under dual basis `D`. -/
noncomputable def dualRhoNonzero {k : Nat} (D : Matrix (Fin k) (Fin k) ℝ)
    (S : Set (Fin k → ℤ)) (r : ℝ) : ℝ :=
  open scoped Classical in
  ∑' w : Fin k → ℤ,
    if w ∈ S ∧ w ≠ 0 then
      Real.exp (-Real.pi * r ^ 2 * vecSqNorm (D *ᵥ fun j => (w j : ℝ)))
    else 0

/-- **1-Line Deterministic Monotonicity (`B7` general exponent):**
For `0 < r₀ ≤ r`, `ρ_{1/r}(S \ {0}) ≤ (ρ_{1/r₀}(S \ {0}))^{(r / r₀)^2}`. -/
theorem rho_dual_mono_rpow {k : Nat} (D : Matrix (Fin k) (Fin k) ℝ)
    (S : Set (Fin k → ℤ)) {r0 r : ℝ} (hr0 : 0 < r0) (hle : r0 ≤ r)
    (hsum : open scoped Classical in Summable (fun w : Fin k → ℤ =>
      if w ∈ S ∧ w ≠ 0 then Real.exp (-Real.pi * r0 ^ 2 * vecSqNorm (D *ᵥ fun j => (w j : ℝ))) else 0)) :
    dualRhoNonzero D S r ≤ (dualRhoNonzero D S r0) ^ ((r / r0) ^ 2) := by
  classical
  set p := (r / r0) ^ 2
  have hp : 1 ≤ p := by
    have h1 : 1 ≤ r / r0 := (one_le_div hr0).mpr hle
    nlinarith
  have hterm : ∀ w : Fin k → ℤ,
      (if w ∈ S ∧ w ≠ 0 then Real.exp (-Real.pi * r ^ 2 * vecSqNorm (D *ᵥ fun j => (w j : ℝ))) else 0) =
      (if w ∈ S ∧ w ≠ 0 then Real.exp (-Real.pi * r0 ^ 2 * vecSqNorm (D *ᵥ fun j => (w j : ℝ))) else 0) ^ p := by
    intro w
    split_ifs
    · rw [← Real.exp_mul]
      congr 1
      dsimp only [p]
      field_simp [hr0.ne']
    · rw [Real.zero_rpow (by linarith)]
  unfold dualRhoNonzero
  simp_rw [hterm]
  exact (tsum_rpow_le_rpow_tsum
    (fun w => by split_ifs <;> positivity) hsum hp).2

/-- **`B7` Headline Specialization (`√2` scale jump eliminating double-Markov on `m = 1, 3`):**
`ρ_{1/(√2 · r)}(M^* \ {0}) ≤ (ρ_{1/r}(M^* \ {0}))^2`. -/
theorem rho_dual_sqrt2_le_sq {k : Nat} (D : Matrix (Fin k) (Fin k) ℝ)
    (S : Set (Fin k → ℤ)) {r : ℝ} (hr : 0 < r)
    (hsum : open scoped Classical in Summable (fun w : Fin k → ℤ =>
      if w ∈ S ∧ w ≠ 0 then Real.exp (-Real.pi * r ^ 2 * vecSqNorm (D *ᵥ fun j => (w j : ℝ))) else 0)) :
    dualRhoNonzero D S (Real.sqrt 2 * r) ≤ (dualRhoNonzero D S r) ^ 2 := by
  have hsqrt_gt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hle : r ≤ Real.sqrt 2 * r := by nlinarith
  have h := rho_dual_mono_rpow D S hr hle hsum
  have hexp : (Real.sqrt 2 * r / r) ^ 2 = (2 : ℝ) := by
    rw [mul_div_cancel_right₀ _ hr.ne', Real.sq_sqrt (by norm_num)]
  rw [hexp, Real.rpow_two] at h
  exact h

/-- Dual lattice membership of `y ∈ (1/2) ℤ^k` relative to `cycleSublattice M C`:
`(1/2) y ∈ (cycleSublattice M C)^* ↔ (y mod 2) ∈ P^T (S_C)`. -/
theorem half_int_mem_dual_iff {k : Nat} (M : InvMod2Matrix k) (C : Nat) (y : Fin k → ℤ) :
    (∀ w ∈ cycleSublattice M C, (2 : ℤ) ∣ dotProduct y w) ↔
      ∃ u ∈ dualSubspace k C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) := by
  let y2 : Fin k → ZMod 2 := fun i => (y i : ZMod 2)
  let u0 : Fin k → ZMod 2 := M.Qᵀ *ᵥ y2
  have hPQ : (M.P.map Int.cast)ᵀ *ᵥ u0 = y2 := by
    dsimp only [u0]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, M.hQP, Matrix.transpose_one,
      Matrix.one_mulVec]
  constructor
  · intro hdual
    refine ⟨u0, ?_, hPQ⟩
    simp only [dualSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    -- Lift `e_i` through `M.Q` to get `w ∈ cycleSublattice M C` with `(P w) mod 2 = e_i`
    let QZ : Matrix (Fin k) (Fin k) ℤ := M.Q.map (fun x => (ZMod.val x : ℤ))
    let ei : Fin k → ℤ := Pi.single i 1
    let w : Fin k → ℤ := QZ *ᵥ ei
    have hw_mod : M.P.map Int.cast *ᵥ (fun j => (w j : ZMod 2)) = Pi.single i 1 := by
      have hw2 : (fun j => (w j : ZMod 2)) = M.Q *ᵥ Pi.single i (1 : ZMod 2) := by
        ext j
        rw [mulVec_map_intCast]
        have hQm : QZ.map Int.cast = M.Q := by ext r s; simp [QZ]
        have hem : (fun r => (ei r : ZMod 2)) = Pi.single i (1 : ZMod 2) := by
          ext r; simp only [ei, Pi.single_apply]; split <;> simp
        rw [hQm, hem]
      rw [hw2, Matrix.mulVec_mulVec, M.hPQ, Matrix.one_mulVec]
    have hw_mem : w ∈ cycleSublattice M C := by
      intro j hj
      apply int_dvd_two_iff_zmod2.mpr
      rw [mulVec_map_intCast, hw_mod, Pi.single_apply]
      have hne : j ≠ i := fun h => by subst h; omega
      simp [hne]
    have hdot0 : dotProduct y2 (fun j => (w j : ZMod 2)) = 0 := by
      have hd := int_dvd_two_iff_zmod2.mp (hdual w hw_mem)
      simpa [dotProduct, y2, Int.cast_sum, Int.cast_mul] using hd
    have hval : dotProduct y2 (fun j => (w j : ZMod 2)) = u0 i := by
      have hw2 : (fun j => (w j : ZMod 2)) = M.Q *ᵥ Pi.single i (1 : ZMod 2) := by
        ext j; rw [mulVec_map_intCast]
        have hQm : QZ.map Int.cast = M.Q := by ext r s; simp [QZ]
        have hem : (fun r => (ei r : ZMod 2)) = Pi.single i (1 : ZMod 2) := by
          ext r; simp only [ei, Pi.single_apply]; split <;> simp
        rw [hQm, hem]
      rw [hw2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [u0, dotProduct, Pi.single_apply]
    rw [← hval, hdot0]
  · rintro ⟨u, hu, hu_eq⟩ w hw
    apply int_dvd_two_iff_zmod2.mpr
    have hcast : ((dotProduct y w : ℤ) : ZMod 2) = dotProduct y2 (fun j => (w j : ZMod 2)) := by
      simp [dotProduct, y2, Int.cast_sum, Int.cast_mul]
    rw [hcast]
    dsimp only [y2]
    rw [← hu_eq]
    have htrans : dotProduct ((M.P.map Int.cast)ᵀ *ᵥ u) (fun j => (w j : ZMod 2)) =
        dotProduct u (M.P.map Int.cast *ᵥ fun j => (w j : ZMod 2)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [htrans]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < k - C
    · have hui := (Finset.mem_filter.mp hu).2 i hi
      simp [hui]
    · have hwi : (M.P.map Int.cast *ᵥ fun j => (w j : ZMod 2)) i = 0 := by
        rw [← mulVec_map_intCast]
        exact int_dvd_two_iff_zmod2.mp (hw i (by omega))
      simp [hwi]

/-- Expected extra dual mass `E_{α ≠ 0}[∑_{y ∈ ℤ^k \ 2ℤ^k} 1_{y mod 2 ∈ P_α^T(S_C)} f(y)]` under
uniform nonzero `α ∈ GF(2^k)^×` is `≤ 2^{C - k} · ∑_y f(y)`! -/
theorem s12_expected_extra_dual_mass {k low C : Nat}
    (hf : Irreducible (gf2Poly k low)) (hlow : low < 2 ^ k) (hC : C ≤ k)
    (f : (Fin k → ℤ) → ℝ) (hf_nn : ∀ y, 0 ≤ f y) (hf_sum : Summable f) :
    let nonZero := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun α => α.val ≠ 0)
    (1 / ((2 ^ k - 1 : Nat) : ℝ)) *
      ∑ α ∈ nonZero,
        (∑' y : Fin k → ℤ,
          if (fun i => (y i : ZMod 2)) ≠ 0 ∧
             (∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
          then f y else 0)
      ≤ ((2 : ℝ) ^ C / (2 : ℝ) ^ k) * (∑' y : Fin k → ℤ, f y) := by
  intro nonZero
  have hsum_each : ∀ α ∈ nonZero,
      Summable (fun y : Fin k → ℤ =>
        if (fun i => (y i : ZMod 2)) ≠ 0 ∧
           (∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
        then f y else 0) := fun α _ =>
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> linarith [hf_nn y])
      (fun y => by split_ifs <;> linarith [hf_nn y]) hf_sum
  rw [← Summable.tsum_finsetSum hsum_each, ← tsum_mul_left]
  have hle_pt : ∀ y : Fin k → ℤ,
      (1 / ((2 ^ k - 1 : Nat) : ℝ)) *
        (∑ α ∈ nonZero,
          if (fun i => (y i : ZMod 2)) ≠ 0 ∧
             (∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
          then f y else 0)
      ≤ ((2 : ℝ) ^ C / (2 : ℝ) ^ k) * f y := by
    intro y
    by_cases hy : (fun i => (y i : ZMod 2)) = 0
    · simp only [hy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero,
        mul_zero]
      exact mul_nonneg (by positivity) (hf_nn y)
    · have hsum_y : (∑ α ∈ nonZero,
          if (fun i => (y i : ZMod 2)) ≠ 0 ∧
             (∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
          then f y else 0) = ((2 ^ C - 1 : Nat) : ℝ) * f y := by
        rw [← Finset.sum_filter]
        have hfilt : nonZero.filter (fun α =>
            (fun i => (y i : ZMod 2)) ≠ 0 ∧
            ∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2)) =
            (Finset.univ : Finset (Fin (2 ^ k))).filter
              (fun α => α.val ≠ 0 ∧ ∃ u ∈ dualSubspace k C,
                (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2)) := by
          ext α; simp [nonZero, hy]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, s12_dual_universality_card hf hlow hC _ hy]
      rw [hsum_y, ← mul_assoc, one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right (s12_dual_universality_prob hC) (hf_nn y)
  have hsum_lhs : Summable (fun y : Fin k → ℤ =>
      (1 / ((2 ^ k - 1 : Nat) : ℝ)) *
        (∑ α ∈ nonZero,
          if (fun i => (y i : ZMod 2)) ≠ 0 ∧
             (∃ u ∈ dualSubspace k C, (s12MatrixF2 k low α.val)ᵀ *ᵥ u = fun i => (y i : ZMod 2))
          then f y else 0)) :=
    (summable_sum hsum_each).mul_left _
  calc (∑' y : Fin k → ℤ, _)
      ≤ ∑' y : Fin k → ℤ, (((2 : ℝ) ^ C / (2 : ℝ) ^ k) * f y) :=
        hsum_lhs.tsum_le_tsum hle_pt (hf_sum.mul_left _)
    _ = ((2 : ℝ) ^ C / (2 : ℝ) ^ k) * (∑' y : Fin k → ℤ, f y) := tsum_mul_left

/-- Finite Markov inequality over any nonempty finite index set `S`:
if `X : α → ℝ` is nonnegative with average `μ = (1/|S|) ∑_{a ∈ S} X a`, then for any `δ > 0`
and `E ≥ μ`, the fraction of `a ∈ S` with `X a > E / δ` is strictly `≤ δ`! -/
theorem finite_markov_bound {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (X : α → ℝ) (hX : ∀ a ∈ S, 0 ≤ X a) {E δ : ℝ} (hδ : 0 < δ)
    (havg : (∑ a ∈ S, X a) / (S.card : ℝ) ≤ E) :
    ((S.filter (fun a => E / δ < X a)).card : ℝ) / (S.card : ℝ) ≤ δ := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hE_nn : 0 ≤ E := le_trans (div_nonneg (Finset.sum_nonneg hX) hcard_pos.le) havg
  by_cases hE0 : E = 0
  · subst hE0
    have hX0 : ∀ a ∈ S, X a = 0 := by
      have hsum0 : ∑ a ∈ S, X a ≤ 0 := by
        have := (div_le_iff₀ hcard_pos).mp havg; linarith
      have hsum_eq : ∑ a ∈ S, X a = 0 := le_antisymm hsum0 (Finset.sum_nonneg hX)
      exact (Finset.sum_eq_zero_iff_of_nonneg hX).mp hsum_eq
    have hfilt : S.filter (fun a => (0 : ℝ) / δ < X a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha; simp [hX0 a ha]
    rw [hfilt]; simp [hδ.le]
  · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    set B := S.filter (fun a => E / δ < X a)
    have hsum_ge : (B.card : ℝ) * (E / δ) ≤ ∑ a ∈ S, X a := by
      calc (B.card : ℝ) * (E / δ)
          = ∑ _a ∈ B, (E / δ) := by simp
        _ ≤ ∑ a ∈ B, X a := Finset.sum_le_sum fun a ha => le_of_lt (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a ∈ S, X a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a ha _ => hX a ha)
    have h1 : (B.card : ℝ) * (E / δ) ≤ E * (S.card : ℝ) :=
      le_trans hsum_ge ((div_le_iff₀ hcard_pos).mp havg)
    have h2 : (B.card : ℝ) / (S.card : ℝ) * (E / δ) ≤ E := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcard_pos]; linarith
    have h3 : (B.card : ℝ) / (S.card : ℝ) ≤ E / (E / δ) :=
      (le_div_iff₀ (div_pos hE_pos hδ)).mpr h2
    have h4 : E / (E / δ) = δ := by field_simp [hE_pos.ne', hδ.ne']
    rwa [h4] at h3

/-- **5-Subspace Single-Markov Union Bound (`B7`):**
With `5` random subspaces (Light `[4, 1]` or Heavy `[3, 1, 1]`), each failing its single primary-scale
Markov event with probability `≤ δ_m = 5 × 10^{-4}`, the union bound is strictly `≤ 5 · δ_m = 1 / 400`.
Secondary scales on `m = 1, 3` incur ZERO additional Markov failure probability via `rho_dual_sqrt2_le_sq`. -/
theorem five_subspace_markov_union_bound {p1 p2 p3 p4 p5 δ_m : ℝ}
    (h1 : p1 ≤ δ_m) (h2 : p2 ≤ δ_m) (h3 : p3 ≤ δ_m) (h4 : p4 ≤ δ_m) (h5 : p5 ≤ δ_m) :
    p1 + p2 + p3 + p4 + p5 ≤ 5 * δ_m := by
  linarith

theorem five_subspace_delta_val : (5 : ℝ) * (5 / 10000 : ℝ) = 25 / 10000 := by
  norm_num

/-- **Expected Dual Mass Bound (Both Branches of `eps_M_single_markov`):**
- Branch 1 (`rc ≤ 2`, using Poisson rescaling `ρ_{2/rc}(M_0^*) ≤ (2/rc)^k (1 + e_0)`):
  `2^{C - k} · (2/rc)^k (1 + e_0) = 2^C · rc^{-k} · (1 + e_0)`.
- Branch 2 (`rc ≥ 2`, using `ρ_{2/rc}(M_0^*) ≤ 1 + e_0^{(rc/2)^2}`):
  `2^{C - k} · (1 + e_0^{(rc/2)^2})`. -/
theorem s12_markov_branch1_alg {k C : Nat} {rc e0 : ℝ} (hrc : 0 < rc) :
    ((2 : ℝ) ^ C / (2 : ℝ) ^ k) * (((2 : ℝ) / rc) ^ k * (1 + e0)) =
      (2 : ℝ) ^ C * rc ^ (-(k : ℤ)) * (1 + e0) := by
  rw [div_pow, zpow_neg, zpow_natCast]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hrck : rc ^ k ≠ 0 := by positivity
  field_simp [h2k, hrck]

end Submission.Math.FlagHom
