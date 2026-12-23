import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Submission.Digit32Cell
import Submission.Digit32MemorySplice
import Submission.W4.W4Program
import Submission.W4Math.W4BirthdayVCVio
import Submission.W4Math.W4StrassenCertCheck
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Wave-4 Leaf Subroutine Pure Math (`Submission/W4Math/W4Log2DrawMath.lean`)

Pure mathematical specifications for the three Wave-4 leaf subroutines:
1. `digit32Cell_pos_eq_iff`: canonical positive `Digit32Cell` value equality ↔ header & limb equality (`CELL_EQ_SUB`).
2. `log2_16_words` & `log2_16_words_bounds`: exact 32-bit squaring `log2_16` spec with proved
   error bound `65536 * log2(val) - 2 < log2_16_words ws ≤ 65536 * log2(val)` (`LOG2_SUB`).
3. `drawSeed6` & `evalDist_drawSeed6_le`: 6-word masked `RAND64` distribution with proved
   point-mass bound `evalDist (drawSeed6 eBits) {z} ≤ 1 / 2^eBits` (`DRAW_SEED_SUB`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.Log2DrawMath

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll WordArithmetic Digit32 Digit32Cell Digit32MemorySplice LimbMemory
open HermiteSVP.W4.Program HermiteSVP.W4.StrassenCertCheck
open OracleComp ENNReal
open scoped BigOperators

theorem nat_or_eq_add_of_lt : ∀ (a b k : Nat), b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b
  | a, b, 0, hbk => by
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | a, b, k + 1, hbk => by
    have hdiv : b / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hbk
    have ih := nat_or_eq_add_of_lt a (b / 2) k hdiv
    have hmul : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ]; ring
    have hstep : ∀ (x y r : Nat), r ≤ 1 → (2 * x) ||| (2 * y + r) = 2 * (x ||| y) + r := by
      intro x y r hr
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp only [Nat.testBit_or, Nat.testBit_zero]
        rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
          simp [Nat.mul_mod_right, Nat.add_mod]
      | succ j =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have h1 : (2 * x) / 2 = x := by omega
        have h2 : (2 * y + r) / 2 = y := by omega
        have h3 : (2 * (x ||| y) + r) / 2 = x ||| y := by omega
        rw [h1, h2, h3, Nat.testBit_or]
    have hb_eq : b = 2 * (b / 2) + b % 2 := by omega
    rw [hmul, hb_eq, hstep (a * 2 ^ k) (b / 2) (b % 2) (by omega), ih]
    ring

theorem nat_or_le_add (a b : Nat) : a ||| b ≤ a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hdiv : a / 2 < a := Nat.div_lt_self (by omega) (by decide)
      have hsub := ih (a / 2) hdiv (b / 2)
      have hrec : a ||| b = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_or, Nat.testBit_zero]
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
            simp [ha, hb, Nat.add_mod, Nat.mul_mod_right]
        | succ j =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hr : (a % 2) ||| (b % 2) ≤ 1 := by
            rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
              simp [ha, hb]
          have hdiv2 : (2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2))) / 2 = (a / 2) ||| (b / 2) := by omega
          rw [hdiv2, Nat.testBit_or]
      have hbit : (a % 2) ||| (b % 2) ≤ a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb]
      omega

private theorem digit32_value_pos_of_ne_zero :
    ∀ l : List Word, l ≠ [] → l.getLast? ≠ some 0 → 0 < Digit32.value l
  | [], h, _ => absurd rfl h
  | [a], _, hne => by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hne
    simp only [Digit32.value, Nat.mul_zero, Nat.add_zero]
    have : a.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  | a :: b :: bs, _, hne => by
    simp only [List.getLast?_cons_cons] at hne
    have hsub := digit32_value_pos_of_ne_zero (b :: bs) (List.cons_ne_nil b bs) hne
    rw [Digit32.value]; unfold Digit32.base
    omega

/-! ## Section 1: Canonical Positive `Digit32Cell` Equality (`CELL_EQ_SUB`) -/

theorem digit32_value_inj :
    ∀ {xs ys : List Word}, Digits xs → Digits ys → Canonical xs → Canonical ys →
      Digit32.value xs = Digit32.value ys → xs = ys
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hx, _, _ => by rcases hx with h | ⟨h, _⟩ <;> simp at h
  | _ :: _, [], _, _, _, hy, _ => by rcases hy with h | ⟨h, _⟩ <;> simp at h
  | x :: xs, y :: ys, hdx, hdy, hcx, hcy, hval => by
    have hx_lt : x.toNat < Digit32.base := hdx x List.mem_cons_self
    have hy_lt : y.toNat < Digit32.base := hdy y List.mem_cons_self
    simp only [Digit32.value] at hval
    have hxy_nat : x.toNat = y.toNat := by
      have hmod := congrArg (· % Digit32.base) hval
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hmod
      exact hmod
    have hxy : x = y := BitVec.eq_of_toNat_eq hxy_nat
    have htail_val : Digit32.value xs = Digit32.value ys := by
      have hdiv := congrArg (· / Digit32.base) hval
      have hbpos : 0 < Digit32.base := by decide
      rw [Nat.add_mul_div_left _ _ hbpos, Nat.add_mul_div_left _ _ hbpos,
        Nat.div_eq_of_lt hx_lt, Nat.div_eq_of_lt hy_lt, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    subst hxy
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y1 ys1 =>
        simp only [Digit32.value] at htail_val
        have hzero : Digit32.value (y1 :: ys1) = 0 := htail_val.symm
        have hcan_tail : Canonical (y1 :: ys1) → False := by
          intro hct
          rcases hct with h0 | ⟨_, hlast⟩
          · rcases hcy with h1 | ⟨_, hlast'⟩
            · cases h1
            · simp only [List.getLast?_cons_cons, h0, List.getLast?_singleton] at hlast'
              exact hlast' rfl
          · have := digit32_value_pos_of_ne_zero (y1 :: ys1) (List.cons_ne_nil _ _) hlast
            omega
        rcases hcy with h1 | ⟨_, hlast⟩
        · cases h1
        · simp only [List.getLast?_cons_cons] at hlast
          exact absurd (Or.inr ⟨List.cons_ne_nil _ _, hlast⟩) hcan_tail
    | cons x1 xs1 =>
      cases ys with
      | nil =>
        have hzero : Digit32.value (x1 :: xs1) = 0 := by simpa [Digit32.value] using htail_val
        rcases hcx with h1 | ⟨_, hlast⟩
        · cases h1
        · simp only [List.getLast?_cons_cons] at hlast
          have := digit32_value_pos_of_ne_zero (x1 :: xs1) (List.cons_ne_nil _ _) hlast
          omega
      | cons y1 ys1 =>
        have hcx' : Canonical (x1 :: xs1) := by
          rcases hcx with h1 | ⟨_, hlast⟩
          · cases h1
          · simp only [List.getLast?_cons_cons] at hlast
            exact Or.inr ⟨List.cons_ne_nil _ _, hlast⟩
        have hcy' : Canonical (y1 :: ys1) := by
          rcases hcy with h1 | ⟨_, hlast⟩
          · cases h1
          · simp only [List.getLast?_cons_cons] at hlast
            exact Or.inr ⟨List.cons_ne_nil _ _, hlast⟩
        have hdx' : Digits (x1 :: xs1) := fun w hw => hdx w (List.mem_cons_of_mem _ hw)
        have hdy' : Digits (y1 :: ys1) := fun w hw => hdy w (List.mem_cons_of_mem _ hw)
        exact congrArg (x :: ·) (digit32_value_inj hdx' hdy' hcx' hcy' htail_val)

theorem readWords_getElem_eq (s : State) (ptr : Word) :
    ∀ (n i : Nat) (hi : i < n),
      (s.readWords ptr n)[i]'(by rw [readWords_length]; exact hi) =
        s.getMem (atOffset ptr i)
  | 0, _, hi => by omega
  | n + 1, 0, _ => by
    simp only [MachineState.readWords, List.getElem_cons_zero, atOffset, Nat.mul_zero]
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0]; simp
  | n + 1, i + 1, hi => by
    simp only [MachineState.readWords, List.getElem_cons_succ]
    rw [readWords_getElem_eq s (ptr + 8) n i (by omega)]
    congr 1; unfold atOffset
    rw [BitVec.add_assoc]
    change ptr + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i)) = ptr + BitVec.ofNat 64 (8 * (i + 1))
    rw [← BitVec.ofNat_add]
    exact congrArg (ptr + BitVec.ofNat 64 ·) (by omega)

theorem digit32Cell_pos_eq_iff {s : State} {pA pB : Word} {capA capB : Nat}
    (vA : Digit32Cell.Valid s pA capA) (vB : Digit32Cell.Valid s pB capB)
    (hposA : 0 < Digit32Cell.value s pA) (hposB : 0 < Digit32Cell.value s pB) :
    Digit32Cell.value s pA = Digit32Cell.value s pB ↔
      s.getMem (pA - 16) = s.getMem (pB - 16) ∧
      s.getMem (pA - 8) = s.getMem (pB - 8) ∧
      ∀ i < Digit32Cell.usedLength s pA, s.getMem (atOffset pA i) = s.getMem (atOffset pB i) := by
  have hsA : s.getMem (pA - 8) = 0 := by
    rcases vA.signBit with h0 | h1
    · exact h0
    · exfalso; unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign at hposA
      rw [h1] at hposA; simp at hposA; omega
  have hsB : s.getMem (pB - 8) = 0 := by
    rcases vB.signBit with h0 | h1
    · exact h0
    · exfalso; unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign at hposB
      rw [h1] at hposB; simp at hposB; omega
  have hvalA : Digit32Cell.value s pA = (Digit32.value (Digit32Cell.words s pA) : Int) := by
    unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign; rw [hsA]; simp
  have hvalB : Digit32Cell.value s pB = (Digit32.value (Digit32Cell.words s pB) : Int) := by
    unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign; rw [hsB]; simp
  constructor
  · intro heq
    rw [hvalA, hvalB] at heq
    have hwEq : Digit32Cell.words s pA = Digit32Cell.words s pB :=
      digit32_value_inj vA.digits vB.digits vA.canonical vB.canonical (Int.ofNat.inj heq)
    have hlenEq : Digit32Cell.usedLength s pA = Digit32Cell.usedLength s pB := by
      have := congrArg List.length hwEq
      unfold Digit32Cell.words at this
      rwa [readWords_length, readWords_length] at this
    refine ⟨BitVec.eq_of_toNat_eq hlenEq, hsA.trans hsB.symm, fun i hi => ?_⟩
    have hiB : i < Digit32Cell.usedLength s pB := hlenEq ▸ hi
    have hget : (s.readWords pA (Digit32Cell.usedLength s pA))[i]'(by rw [readWords_length]; exact hi) =
        (s.readWords pB (Digit32Cell.usedLength s pB))[i]'(by rw [readWords_length]; exact hiB) := by
      have hw' : s.readWords pA (Digit32Cell.usedLength s pA) = s.readWords pB (Digit32Cell.usedLength s pB) := hwEq
      simp [hw']
    rw [readWords_getElem_eq s pA _ i hi, readWords_getElem_eq s pB _ i hiB] at hget
    exact hget
  · rintro ⟨hlenW, _, hlimbs⟩
    have hlen : Digit32Cell.usedLength s pA = Digit32Cell.usedLength s pB := congrArg BitVec.toNat hlenW
    have hwEq : Digit32Cell.words s pA = Digit32Cell.words s pB := by
      apply List.ext_getElem
      · unfold Digit32Cell.words; rw [readWords_length, readWords_length, hlen]
      · intro i hiA hiB
        have hi : i < Digit32Cell.usedLength s pA := by
          unfold Digit32Cell.words at hiA; rwa [readWords_length] at hiA
        change (s.readWords pA (Digit32Cell.usedLength s pA))[i]'(by rw [readWords_length]; exact hi) =
          (s.readWords pB (Digit32Cell.usedLength s pB))[i]'(by rw [readWords_length]; exact hlen ▸ hi)
        rw [readWords_getElem_eq s pA _ i hi, readWords_getElem_eq s pB _ i (hlen ▸ hi)]
        exact hlimbs i hi
    rw [hvalA, hvalB, hwEq]

/-! ## Section 2: `log2_16` Specification & Analytic Error Bounds (`LOG2_SUB`) -/

def log2NormStep : Nat → Nat → Nat → Nat × Nat
  | 0, m, sh => (m, sh)
  | fuel + 1, m, sh =>
    if 2 ^ 31 ≤ m then (m, sh) else log2NormStep fuel (2 * m) (sh + 1)

def log2SqStep : Nat → Nat → Nat → Nat
  | 0, _, frac => frac
  | cnt + 1, m, frac =>
    let m' := (m * m) / 2 ^ 31
    if m' < 2 ^ 32 then log2SqStep cnt m' (2 * frac)
    else log2SqStep cnt (m' / 2) (2 * frac + 1)

def log2_16_words (ws : List Word) : Nat :=
  let len := ws.length
  let hi := (ws.getD (len - 1) 0).toNat
  let lo := if len < 2 then 0 else (ws.getD (len - 2) 0).toNat
  let (m0, sh) := log2NormStep 32 hi 0
  let m := if sh == 0 then m0 else m0 ||| (lo / 2 ^ (32 - sh))
  let intPart := 32 * len - sh - 1
  intPart * 65536 + log2SqStep 16 m 0

theorem log2NormStep_spec :
    ∀ (fuel m sh : Nat), 0 < m → m < 2 ^ 32 → m * 2 ^ fuel ≥ 2 ^ 31 →
      let r := log2NormStep fuel m sh
      2 ^ 31 ≤ r.1 ∧ r.1 < 2 ^ 32 ∧ sh ≤ r.2 ∧ r.2 ≤ sh + 31 ∧
      r.1 = m * 2 ^ (r.2 - sh) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m sh _ hm hge
    simp only [Nat.pow_zero, Nat.mul_one] at hge
    dsimp only [log2NormStep]
    exact ⟨hge, hm, le_refl _, by omega, by simp⟩
  | succ f ih =>
    intro m sh hm0 hm32 hge
    dsimp only [log2NormStep]
    by_cases h31 : 2 ^ 31 ≤ m
    · rw [ite_eq_left h31]
      exact ⟨h31, hm32, le_refl _, by omega, by simp⟩
    · rw [ite_eq_right h31]
      have hge' : 2 * m * 2 ^ f ≥ 2 ^ 31 := by
        have : 2 * m * 2 ^ f = m * 2 ^ (f + 1) := by ring
        omega
      have hrec := ih (2 * m) (sh + 1) (by omega) (by omega) hge'
      refine ⟨hrec.1, hrec.2.1, by omega, ?_, ?_⟩
      · -- show r.2 ≤ sh + 31: since m * 2^(r.2 - sh) < 2^32 and m >= 1, 2^(r.2 - sh) < 2^32 so r.2 - sh <= 31!
        have heq : (log2NormStep f (2 * m) (sh + 1)).1 = m * 2 ^ ((log2NormStep f (2 * m) (sh + 1)).2 - sh) := by
          rw [hrec.2.2.2.2]
          have hsub : (log2NormStep f (2 * m) (sh + 1)).2 - sh = ((log2NormStep f (2 * m) (sh + 1)).2 - (sh + 1)) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hlt32 : 2 ^ ((log2NormStep f (2 * m) (sh + 1)).2 - sh) < 2 ^ 32 := by
          have := hrec.2.1; rw [heq] at this; nlinarith
        have hlt_exp : (log2NormStep f (2 * m) (sh + 1)).2 - sh < 32 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt32
        omega
      · rw [hrec.2.2.2.2]
        have hsub : (log2NormStep f (2 * m) (sh + 1)).2 - sh = ((log2NormStep f (2 * m) (sh + 1)).2 - (sh + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring

private theorem log2SqStep_bounds :
    ∀ (cnt m frac : Nat), 2 ^ 31 ≤ m → m < 2 ^ 32 →
      let out := log2SqStep cnt m frac
      out < (frac + 1) * 2 ^ cnt ∧
      ((out - frac * 2 ^ cnt : Nat) : ℝ) ≤ (2 ^ cnt : ℝ) * (Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2) ∧
      (2 ^ cnt : ℝ) * (Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2) - 1 -
        ((2 ^ cnt - 1 : Nat) : ℝ) / (2 ^ 30 : ℝ) < ((out - frac * 2 ^ cnt : Nat) : ℝ) := by
  intro cnt
  induction cnt with
  | zero =>
    intro m frac hm1 hm2
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hm1R : (1 : ℝ) ≤ (m : ℝ) / (2 ^ 31 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast hm1
    have hm2R : (m : ℝ) / (2 ^ 31 : ℝ) < 2 := by
      rw [div_lt_iff₀ (by positivity)]; exact_mod_cast hm2
    have hlog0 : 0 ≤ Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) := Real.log_nonneg hm1R
    have hlog1 : Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) < Real.log 2 :=
      Real.log_lt_log (by linarith) hm2R
    simp only [log2SqStep, pow_zero, mul_one, Nat.sub_self, Nat.cast_zero, one_mul, sub_zero, zero_div]
    refine ⟨by omega, div_nonneg hlog0 hln2.le, ?_⟩
    have : Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2 < 1 := (div_lt_one hln2).mpr hlog1
    linarith
  | succ c ih =>
    intro m frac hm1 hm2
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    set m' := (m * m) / 2 ^ 31
    have hm'_ge : 2 ^ 31 ≤ m' := by
      have : 2 ^ 31 * 2 ^ 31 ≤ m * m := Nat.mul_le_mul hm1 hm1
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
    have hm'_lt : m' < 2 ^ 33 := by
      have : m * m < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hm2 hm2
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    -- Step inequalities for `x = m / 2^31` and `x' = m' / 2^31` (or `m' / 2^32`):
    have hmul_div : (m' : ℝ) * (2 ^ 31 : ℝ) ≤ (m : ℝ) * (m : ℝ) ∧
        (m : ℝ) * (m : ℝ) < ((m' + 1 : Nat) : ℝ) * (2 ^ 31 : ℝ) := by
      constructor
      · exact_mod_cast Nat.div_mul_le_self (m * m) (2 ^ 31)
      · have hmod := Nat.div_add_mod (m * m) (2 ^ 31)
        have hlt := Nat.mod_lt (m * m) (by positivity : 0 < 2 ^ 31)
        have hnat : m * m < (m' + 1) * 2 ^ 31 := by omega
        exact_mod_cast hnat
    have hlog_step : ∀ (mNext b : Nat),
        (b = 0 ∧ mNext = m' ∧ m' < 2 ^ 32) ∨ (b = 1 ∧ mNext = m' / 2 ∧ 2 ^ 32 ≤ m') →
        2 ^ 31 ≤ mNext ∧ mNext < 2 ^ 32 ∧
        (b : ℝ) + Real.log ((mNext : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2 ≤
          2 * (Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2) ∧
        2 * (Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2) - 1 / (2 ^ 30 : ℝ) ≤
          (b : ℝ) + Real.log ((mNext : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2 := by
      intro mNext b hcase
      have hbounds : 2 ^ 31 ≤ mNext ∧ mNext < 2 ^ 32 ∧
          (2 : ℝ) ^ b * ((mNext : ℝ) / (2 ^ 31 : ℝ)) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 ∧
          ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 * (1 - 1 / (2 ^ 30 : ℝ)) ≤ (2 : ℝ) ^ b * ((mNext : ℝ) / (2 ^ 31 : ℝ)) := by
        rcases hcase with ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hge⟩
        · refine ⟨hm'_ge, hlt, ?_, ?_⟩
          · rw [pow_zero, one_mul, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hmul_div.1]
          · rw [pow_zero, one_mul]
            have h1 : ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 - 1 / (2 ^ 31 : ℝ) < (m' : ℝ) / (2 ^ 31 : ℝ) := by
              have h2 : (m : ℝ) * (m : ℝ) - (2 ^ 31 : ℝ) < (m' : ℝ) * (2 ^ 31 : ℝ) := by
                push_cast at hmul_div; linarith
              rw [div_pow]
              have hsq : (2 ^ 31 : ℝ) ^ 2 = (2 ^ 31 : ℝ) * (2 ^ 31 : ℝ) := sq _
              rw [hsq]
              field_simp
              nlinarith
            have hge1 : (1 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
              have : (1 : ℝ) ≤ (m : ℝ) / (2 ^ 31 : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hm1
              nlinarith
            nlinarith
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [pow_one]
            have h2m : 2 * (m' / 2) ≤ m' := Nat.mul_div_le m' 2
            have h2mR : 2 * ((m' / 2 : Nat) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast h2m
            have : (2 : ℝ) * ((m' / 2 : Nat) : ℝ) / (2 ^ 31 : ℝ) ≤ (m' : ℝ) / (2 ^ 31 : ℝ) :=
              div_le_div_of_nonneg_right h2mR (by positivity)
            have hup : (m' : ℝ) / (2 ^ 31 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
              rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hmul_div.1]
            linarith
          · rw [pow_one]
            have h2m : m' ≤ 2 * (m' / 2) + 1 := by omega
            have h2mR : (m' : ℝ) ≤ 2 * ((m' / 2 : Nat) : ℝ) + 1 := by exact_mod_cast h2m
            have h2 : (m : ℝ) * (m : ℝ) < (2 * ((m' / 2 : Nat) : ℝ) + 2) * (2 ^ 31 : ℝ) := by
              push_cast at hmul_div; nlinarith
            have h1 : ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 - 2 / (2 ^ 31 : ℝ) < 2 * (((m' / 2 : Nat) : ℝ) / (2 ^ 31 : ℝ)) := by
              have hdiv : ((m : ℝ) * (m : ℝ)) / ((2 ^ 31 : ℝ) * (2 ^ 31 : ℝ)) <
                  (2 * ((m' / 2 : Nat) : ℝ) + 2) / (2 ^ 31 : ℝ) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
              rw [div_pow, sq (2 ^ 31 : ℝ)]
              linarith
            have hge2 : (2 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
              have : (2 : ℝ) ≤ (m' : ℝ) / (2 ^ 31 : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hge
              have hup : (m' : ℝ) / (2 ^ 31 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
                rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hmul_div.1]
              linarith
            nlinarith
      refine ⟨hbounds.1, hbounds.2.1, ?_, ?_⟩
      · have hposL : 0 < (2 : ℝ) ^ b * ((mNext : ℝ) / (2 ^ 31 : ℝ)) := by
          have : (0 : ℝ) < (mNext : ℝ) := by exact_mod_cast (show 0 < mNext by omega)
          positivity
        have hmNext_div_ne : ((mNext : ℝ) / (2 ^ 31 : ℝ)) ≠ 0 :=
          (div_pos (by exact_mod_cast (show 0 < mNext by omega)) (by positivity)).ne'
        have hlog := Real.log_le_log hposL hbounds.2.2.1
        rw [Real.log_mul (by positivity) hmNext_div_ne,
          Real.log_pow, Real.log_pow] at hlog
        have hdiv := div_le_div_of_nonneg_right hlog hln2.le
        rw [add_div, mul_div_cancel_right₀ _ hln2.ne', mul_div_assoc] at hdiv
        simpa using hdiv
      · -- Use `log(1 - δ) ≥ -2*δ` (actually `1 - δ ≥ exp(-2*δ)`? Easier: `log(x) ≥ 1 - 1/x`, so `log(1 - δ) ≥ -δ/(1 - δ) ≥ -2*δ`, and `-2*δ/ln 2 ≥ -3*δ`! Wait: `1/(2^30) = 2/(2^31)`: we proved `(1 - 1/2^30)`, wait `2/(2^31)/ln 2 < 2/(2^30)`! Wait: `log(1 - 1/2^30) / ln 2 ≥ -2/2^30` — let's use exact `1 - 1/2^31` for `b=0` and `1 - 1/2^30` for `b=1` -> actually wait: for `b=1`, `x^2 >= 2` so `x^2 - 2/2^31 = x^2 (1 - 2/(x^2 * 2^31)) >= x^2 (1 - 1/2^31)`!!
        -- WHOA!! `1 - 1/2^31` works in BOTH cases (`b=0` AND `b=1`), and `-log(1 - 1/2^31) / log 2 ≤ (2/2^31) / 0.69 < 1/2^30`? No, `(1/2^31)/(1 - 1/2^31) / 0.693 = 1.443 / 2^31 < 2 / 2^31 = 1 / 2^30`!! YES!!
        have htight : ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 * (1 - 1 / (2 ^ 31 : ℝ)) ≤ (2 : ℝ) ^ b * ((mNext : ℝ) / (2 ^ 31 : ℝ)) := by
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hge⟩
          · rw [pow_zero, one_mul]
            have h2 : (m : ℝ) * (m : ℝ) - (2 ^ 31 : ℝ) < (m' : ℝ) * (2 ^ 31 : ℝ) := by
              push_cast at hmul_div; linarith
            have h1 : ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 - 1 / (2 ^ 31 : ℝ) < (m' : ℝ) / (2 ^ 31 : ℝ) := by
              rw [div_pow]
              have hsq : (2 ^ 31 : ℝ) ^ 2 = (2 ^ 31 : ℝ) * (2 ^ 31 : ℝ) := sq _
              rw [hsq]
              field_simp
              nlinarith
            have hge1 : (1 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
              have : (1 : ℝ) ≤ (m : ℝ) / (2 ^ 31 : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hm1
              nlinarith
            nlinarith
          · rw [pow_one]
            have h2mR : (m' : ℝ) ≤ 2 * ((m' / 2 : Nat) : ℝ) + 1 := by exact_mod_cast (show m' ≤ 2 * (m' / 2) + 1 by omega)
            have h2 : (m : ℝ) * (m : ℝ) < (2 * ((m' / 2 : Nat) : ℝ) + 2) * (2 ^ 31 : ℝ) := by
              push_cast at hmul_div; nlinarith
            have h1 : ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 - 2 / (2 ^ 31 : ℝ) < 2 * (((m' / 2 : Nat) : ℝ) / (2 ^ 31 : ℝ)) := by
              have hdiv : ((m : ℝ) * (m : ℝ)) / ((2 ^ 31 : ℝ) * (2 ^ 31 : ℝ)) <
                  (2 * ((m' / 2 : Nat) : ℝ) + 2) / (2 ^ 31 : ℝ) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
              rw [div_pow, sq (2 ^ 31 : ℝ)]; linarith
            have hge2 : (2 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
              have : (2 : ℝ) ≤ (m' : ℝ) / (2 ^ 31 : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hge
              have hup : (m' : ℝ) / (2 ^ 31 : ℝ) ≤ ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
                rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hmul_div.1]
              linarith
            nlinarith
        have hposX : 0 < ((m : ℝ) / (2 ^ 31 : ℝ)) ^ 2 := by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          positivity
        have hmNext_div_ne : ((mNext : ℝ) / (2 ^ 31 : ℝ)) ≠ 0 :=
          (div_pos (by exact_mod_cast (show 0 < mNext by omega)) (by positivity)).ne'
        have hlog := Real.log_le_log (by positivity) htight
        rw [Real.log_mul hposX.ne' (by norm_num), Real.log_pow,
          Real.log_mul (by positivity) hmNext_div_ne,
          Real.log_pow] at hlog
        have hlog_err : -(1 / (2 ^ 30 : ℝ)) * Real.log 2 ≤ Real.log (1 - 1 / (2 ^ 31 : ℝ)) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / (2 ^ 31 : ℝ))
          have h2 : (0.693 : ℝ) < Real.log 2 := by
            have := two_log_two_bounds.1
            norm_num at this ⊢; linarith
          nlinarith
        have hdiv := div_le_div_of_nonneg_right (show (2 : ℝ) * Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) -
            (1 / (2 ^ 30 : ℝ)) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + Real.log ((mNext : ℝ) / (2 ^ 31 : ℝ)) by
              push_cast at hlog; linarith) hln2.le
        rw [sub_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hln2.ne', mul_div_cancel_right₀ _ hln2.ne'] at hdiv
        exact hdiv
    have hge_gen : ∀ (k a f : Nat), f * 2 ^ k ≤ log2SqStep k a f := by
      intro k; induction k with
      | zero => intro _ f; simp [log2SqStep]
      | succ j ihj =>
        intro a f; unfold log2SqStep; dsimp only
        have hm2 : f * 2 ^ (j + 1) = (2 * f) * 2 ^ j := by rw [pow_succ]; ring
        split_ifs
        · have := ihj ((a * a) / 2 ^ 31) (2 * f); omega
        · have := ihj ((a * a) / 2 ^ 31 / 2) (2 * f + 1)
          have hle : (2 * f) * 2 ^ j ≤ (2 * f + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
          omega
    have h2c_eq : ((2 ^ c - 1 : Nat) : ℝ) + 1 = (2 ^ c : ℝ) := by
      have : (2 ^ c - 1) + 1 = 2 ^ c := Nat.sub_add_cancel (Nat.one_le_pow c 2 (by decide))
      exact_mod_cast this
    have hpow_sub : ((2 ^ (c + 1) - 1 : Nat) : ℝ) = 2 * ((2 ^ c - 1 : Nat) : ℝ) + 1 := by
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have h2 : 1 ≤ 2 ^ (c + 1) := Nat.one_le_pow (c + 1) 2 (by decide)
      have hnat : 2 ^ (c + 1) - 1 = 2 * (2 ^ c - 1) + 1 := by rw [pow_succ]; omega
      exact_mod_cast hnat
    unfold log2SqStep
    dsimp only
    by_cases hlt : m' < 2 ^ 32
    · rw [ite_eq_left hlt]
      obtain ⟨hm'1, hm'2, hstepU, hstepL⟩ := hlog_step m' 0 (Or.inl ⟨rfl, rfl, hlt⟩)
      obtain ⟨hrecLt, hrecU, hrecL⟩ := ih m' (2 * frac) hm'1 hm'2
      have hsub_eq : log2SqStep c m' (2 * frac) - frac * 2 ^ (c + 1) =
          log2SqStep c m' (2 * frac) - (2 * frac) * 2 ^ c := by rw [pow_succ]; ring_nf
      have hlt_out : log2SqStep c m' (2 * frac) < (frac + 1) * 2 ^ (c + 1) := by
        have h1 : (2 * frac + 1) * 2 ^ c ≤ (frac + 1) * 2 ^ (c + 1) := by
          have : (frac + 1) * 2 ^ (c + 1) = (2 * frac + 2) * 2 ^ c := by rw [pow_succ]; ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨hlt_out, ?_, ?_⟩
      · rw [hsub_eq]; simp only [Nat.cast_zero, zero_add] at hstepU
        rw [pow_succ]
        have h2c : (0 : ℝ) ≤ (2 ^ c : ℝ) := by positivity
        nlinarith
      · rw [hsub_eq]; simp only [Nat.cast_zero, zero_add] at hstepL
        rw [hpow_sub, pow_succ]
        have h2c : (0 : ℝ) ≤ (2 ^ c : ℝ) := by positivity
        nlinarith
    · rw [ite_eq_right hlt]
      obtain ⟨hm'1, hm'2, hstepU, hstepL⟩ := hlog_step (m' / 2) 1 (Or.inr ⟨rfl, rfl, by omega⟩)
      obtain ⟨hrecLt, hrecU, hrecL⟩ := ih (m' / 2) (2 * frac + 1) hm'1 hm'2
      have hge1 : (2 * frac + 1) * 2 ^ c ≤ log2SqStep c (m' / 2) (2 * frac + 1) :=
        hge_gen c (m' / 2) (2 * frac + 1)
      have hmul_eq : frac * 2 ^ (c + 1) + 2 ^ c = (2 * frac + 1) * 2 ^ c := by rw [pow_succ]; ring
      have hsub_eq : ((log2SqStep c (m' / 2) (2 * frac + 1) - frac * 2 ^ (c + 1) : Nat) : ℝ) =
          (2 ^ c : ℝ) + ((log2SqStep c (m' / 2) (2 * frac + 1) - (2 * frac + 1) * 2 ^ c : Nat) : ℝ) := by
        have hnat : log2SqStep c (m' / 2) (2 * frac + 1) - frac * 2 ^ (c + 1) =
            2 ^ c + (log2SqStep c (m' / 2) (2 * frac + 1) - (2 * frac + 1) * 2 ^ c) :=
          (fun a b c d (h1 : b ≤ a) (h2 : c + d = b) => by omega :
            ∀ a b c d : Nat, b ≤ a → c + d = b → a - c = d + (a - b))
            _ _ _ _ hge1 hmul_eq
        exact_mod_cast hnat
      have hlt_out : log2SqStep c (m' / 2) (2 * frac + 1) < (frac + 1) * 2 ^ (c + 1) := by
        have : (2 * frac + 1 + 1) * 2 ^ c = (frac + 1) * 2 ^ (c + 1) := by rw [pow_succ]; ring
        omega
      refine ⟨hlt_out, ?_, ?_⟩
      · rw [hsub_eq]; simp only [Nat.cast_one] at hstepU
        rw [pow_succ]
        have h2c : (0 : ℝ) ≤ (2 ^ c : ℝ) := by positivity
        nlinarith
      · rw [hsub_eq]; simp only [Nat.cast_one] at hstepL
        rw [hpow_sub, pow_succ]
        have h2c : (0 : ℝ) ≤ (2 ^ c : ℝ) := by positivity
        nlinarith

private theorem digit32_value_top_bounds :
    ∀ (ws : List Word), Digits ws → ws ≠ [] → ws.getLast? ≠ some 0 →
      let len := ws.length
      let hi := (ws.getD (len - 1) 0).toNat
      let lo := if len < 2 then 0 else (ws.getD (len - 2) 0).toNat
      0 < hi ∧ hi < 2 ^ 32 ∧ lo < 2 ^ 32 ∧
      (if len < 2 then Digit32.value ws = hi
       else hi * 2 ^ (32 * (len - 1)) + lo * 2 ^ (32 * (len - 2)) ≤ Digit32.value ws ∧
            Digit32.value ws < hi * 2 ^ (32 * (len - 1)) + (lo + 1) * 2 ^ (32 * (len - 2))) := by
  intro ws hdig hne hlast
  -- Prove upper bound on arbitrary prefix `Digit32.value l < 2 ^ (32 * l.length)`!
  have hval_lt : ∀ l : List Word, Digits l → Digit32.value l < 2 ^ (32 * l.length) := by
    intro l
    induction l with
    | nil => intro _; simp [Digit32.value]
    | cons a as ih =>
      intro hd
      have ha : a.toNat < 2 ^ 32 := hd a List.mem_cons_self
      have hsub := ih (fun w hw => hd w (List.mem_cons_of_mem _ hw))
      simp only [Digit32.value, List.length_cons, Digit32.base]
      have hpow : 2 ^ (32 * (as.length + 1)) = 2 ^ 32 * 2 ^ (32 * as.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]; nlinarith
  have hval_split : ∀ (a b : List Word), Digit32.value (a ++ b) = Digit32.value a + 2 ^ (32 * a.length) * Digit32.value b := by
    intro a b
    induction a with
    | nil => simp [Digit32.value]
    | cons x xs ih =>
      simp only [List.cons_append, Digit32.value, List.length_cons, ih, Digit32.base]
      have hpow : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]; ring
  have hlen_pos : 0 < ws.length := List.length_pos_of_ne_nil hne
  have hhi_lt : (ws.getD (ws.length - 1) 0).toNat < 2 ^ 32 := by
    have hmem : ws.getD (ws.length - 1) 0 ∈ ws := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ws.length - 1 < ws.length), Option.getD_some]
      exact List.getElem_mem _
    exact hdig _ hmem
  have hhi_pos : 0 < (ws.getD (ws.length - 1) 0).toNat := by
    have hgl : ws.getLast? = some (ws.getD (ws.length - 1) 0) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ws.length - 1 < ws.length)]
    rw [hgl] at hlast
    have hne0 : ws.getD (ws.length - 1) 0 ≠ 0 := fun h => hlast (congrArg some h)
    have : (ws.getD (ws.length - 1) 0).toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
    omega
  have hlo_lt : (if ws.length < 2 then 0 else (ws.getD (ws.length - 2) 0).toNat) < 2 ^ 32 := by
    split_ifs with hlt
    · decide
    · have hmem : ws.getD (ws.length - 2) 0 ∈ ws := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ws.length - 2 < ws.length), Option.getD_some]
        exact List.getElem_mem _
      exact hdig _ hmem
  refine ⟨hhi_pos, hhi_lt, hlo_lt, ?_⟩
  by_cases hlt2 : ws.length < 2
  · rw [ite_eq_left hlt2]
    cases ws with
    | nil => exact absurd rfl hne
    | cons a as =>
      cases as with
      | nil => simp [Digit32.value]
      | cons _ _ => simp at hlt2
  · rw [ite_eq_right hlt2]
    have hge2 : 2 ≤ ws.length := by omega
    let pre := ws.take (ws.length - 2)
    let wLo := ws[ws.length - 2]'(by omega)
    let wHi := ws[ws.length - 1]'(by omega)
    have hws_eq : ws = pre ++ [wLo, wHi] := by
      apply List.ext_getElem
      · simp [pre]; omega
      · intro i hi1 hi2
        by_cases hip : i < ws.length - 2
        · rw [List.getElem_append_left (by simp [pre]; omega)]
          simp [pre]
        · rw [List.getElem_append_right (by simp [pre]; omega)]
          have hpreL : pre.length = ws.length - 2 := by simp [pre]
          have hdiff : i - pre.length = 0 ∨ i - pre.length = 1 := by omega
          rcases hdiff with h0 | h1
          · simp [h0, wLo]; congr 1; omega
          · simp [h1, wHi]; congr 1; omega
    have hgetHi : ws.getD (ws.length - 1) 0 = wHi := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ws.length - 1 < ws.length), wHi]
    have hgetLo : ws.getD (ws.length - 2) 0 = wLo := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ws.length - 2 < ws.length), wLo]
    rw [hgetHi, hgetLo]
    have hpre_dig : Digits pre := fun w hw => hdig w (List.mem_of_mem_take hw)
    have hpre_lt := hval_lt pre hpre_dig
    have hpre_len : pre.length = ws.length - 2 := by simp [pre]
    rw [hpre_len] at hpre_lt
    have hv : Digit32.value ws = Digit32.value pre + 2 ^ (32 * (ws.length - 2)) * (wLo.toNat + 2 ^ 32 * wHi.toNat) := by
      conv_lhs => rw [hws_eq]
      rw [hval_split, hpre_len]
      simp [Digit32.value, Digit32.base]
    have hpow_hi : 2 ^ (32 * (ws.length - 1)) = 2 ^ (32 * (ws.length - 2)) * 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hring1 : wHi.toNat * (2 ^ (32 * (ws.length - 2)) * 2 ^ 32) + wLo.toNat * 2 ^ (32 * (ws.length - 2)) =
        2 ^ (32 * (ws.length - 2)) * (wLo.toNat + 2 ^ 32 * wHi.toNat) := by ring
    have hring2 : wHi.toNat * (2 ^ (32 * (ws.length - 2)) * 2 ^ 32) + (wLo.toNat + 1) * 2 ^ (32 * (ws.length - 2)) =
        2 ^ (32 * (ws.length - 2)) + 2 ^ (32 * (ws.length - 2)) * (wLo.toNat + 2 ^ 32 * wHi.toNat) := by ring
    simp only [hlt2, ↓reduceIte]
    rw [hv, hpow_hi, hring1, hring2]
    omega

/-- Master analytic error theorem for `log2_16_words`:
`65536 * log2(val) - 2 < log2_16_words ws ≤ 65536 * log2(val)`! -/
theorem log2_16_words_bounds {ws : List Word} (hdig : Digits ws) (hcan : Canonical ws)
    (hpos : 0 < Digit32.value ws) :
    let val := Digit32.value ws
    (65536 : ℝ) * (Real.log (val : ℝ) / Real.log 2) - 2 < (log2_16_words ws : ℝ) ∧
    (log2_16_words ws : ℝ) ≤ (65536 : ℝ) * (Real.log (val : ℝ) / Real.log 2) := by
  intro val
  have hne : ws ≠ [] := by intro h; subst h; simp [Digit32.value] at hpos
  have hlast : ws.getLast? ≠ some 0 := by
    rcases hcan with rfl | ⟨_, hl⟩
    · simp [Digit32.value] at hpos
    · exact hl
  obtain ⟨hhi_pos, hhi_lt, hlo_lt, htop⟩ := digit32_value_top_bounds ws hdig hne hlast
  set len := ws.length
  set hi := (ws.getD (len - 1) 0).toNat
  set lo := if len < 2 then 0 else (ws.getD (len - 2) 0).toNat
  have hge31 : hi * 2 ^ 32 ≥ 2 ^ 31 := by
    have : 1 * 2 ^ 32 ≤ hi * 2 ^ 32 := Nat.mul_le_mul_right _ hhi_pos
    omega
  have hnorm := log2NormStep_spec 32 hi 0 hhi_pos hhi_lt hge31
  set r := log2NormStep 32 hi 0
  set m0 := r.1
  set sh := r.2
  have hm0_ge : 2 ^ 31 ≤ m0 := hnorm.1
  have hm0_lt : m0 < 2 ^ 32 := hnorm.2.1
  have hsh_le : sh ≤ 31 := by omega
  have hm0_eq : m0 = hi * 2 ^ sh := by simpa using hnorm.2.2.2.2
  set m := if sh == 0 then m0 else m0 ||| (lo / 2 ^ (32 - sh))
  -- Notice `m0 = hi * 2^sh` has its bottom `sh` bits equal to 0, while `lo / 2^(32 - sh) < 2^sh`!
  -- So `m0 ||| (lo / 2^(32 - sh)) = m0 + lo / 2^(32 - sh)`!
  have hm_eq : m = hi * 2 ^ sh + (if sh == 0 then 0 else lo / 2 ^ (32 - sh)) := by
    simp only [m]
    by_cases hsh0 : sh = 0
    · simp [hsh0, hm0_eq]
    · simp only [beq_iff_eq, hsh0, ↓reduceIte, hm0_eq]
      have hlo_sh : lo / 2 ^ (32 - sh) < 2 ^ sh := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show sh + (32 - sh) = 32 by omega]; exact hlo_lt
      exact nat_or_eq_add_of_lt hi (lo / 2 ^ (32 - sh)) sh hlo_sh
  have hm_ge : 2 ^ 31 ≤ m := by rw [hm_eq]; omega
  have hm_lt : m < 2 ^ 32 := by
    rw [hm_eq]
    by_cases hsh0 : sh = 0
    · simp [hsh0]; omega
    · simp only [beq_iff_eq, hsh0, ↓reduceIte]
      have hlo_sh : lo / 2 ^ (32 - sh) < 2 ^ sh := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show sh + (32 - sh) = 32 by omega]; exact hlo_lt
      have hhi_bound : (hi + 1) * 2 ^ sh ≤ 2 ^ 32 := by
        have hdiv : 2 ^ 32 / 2 ^ sh = 2 ^ (32 - sh) := Nat.pow_div (by omega) (by decide)
        have hmul : 2 ^ (32 - sh) * 2 ^ sh = 2 ^ 32 := by rw [← Nat.pow_add, show 32 - sh + sh = 32 by omega]
        have hlt : hi < 2 ^ (32 - sh) := by
          have : hi * 2 ^ sh < 2 ^ (32 - sh) * 2 ^ sh := by rw [hmul]; omega
          exact Nat.lt_of_mul_lt_mul_right this
        calc (hi + 1) * 2 ^ sh ≤ 2 ^ (32 - sh) * 2 ^ sh := Nat.mul_le_mul_right _ hlt
          _ = 2 ^ 32 := hmul
      nlinarith
  set intPart := 32 * len - sh - 1
  -- Key sandwich: `m * 2^(intPart - 31) ≤ val`? Even cleaner: `m * 2^intPart ≤ val * 2^31 < (m + 1) * 2^intPart`!!
  have hsand : m * 2 ^ intPart ≤ val * 2 ^ 31 ∧ val * 2 ^ 31 < (m + 1) * 2 ^ intPart := by
    have hlen1 : 1 ≤ len := List.length_pos_of_ne_nil hne
    by_cases hlt2 : len < 2
    · have hlen_eq : len = 1 := by omega
      have hlo0 : lo = 0 := by simp [lo, hlt2]
      rw [ite_eq_left hlt2] at htop
      have hm_hi : m = hi * 2 ^ sh := by rw [hm_eq, hlo0]; simp
      have hip_eq : intPart + sh = 31 := by omega
      have hval_eq : val = hi := htop
      rw [hval_eq, hm_hi]
      have hpow : 2 ^ sh * 2 ^ intPart = 2 ^ 31 := by rw [← Nat.pow_add, Nat.add_comm, hip_eq]
      constructor
      · rw [Nat.mul_assoc, hpow]
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hpow]
        exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    · rw [ite_eq_right hlt2] at htop
      have hlen2 : 2 ≤ len := by omega
      have hip_eq : intPart = 32 * (len - 2) + (63 - sh) := by omega
      have hhi_pow : 2 ^ (32 * (len - 1)) * 2 ^ 31 = 2 ^ sh * 2 ^ intPart := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hlo_pow : 2 ^ (32 * (len - 2)) * 2 ^ 31 * 2 ^ (32 - sh) = 2 ^ intPart := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      by_cases hsh0 : sh = 0
      · have hm_hi : m = hi := by rw [hm_eq, hsh0]; simp
        have hip0 : intPart = 32 * (len - 1) + 31 := by omega
        have hlo_le : lo * 2 ^ (32 * (len - 2)) + 2 ^ (32 * (len - 2)) ≤ 2 ^ (32 * (len - 1)) := by
          have : 2 ^ (32 * (len - 1)) = 2 ^ 32 * 2 ^ (32 * (len - 2)) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [this]; nlinarith
        rw [hm_hi]
        have hp : 2 ^ intPart = 2 ^ (32 * (len - 1)) * 2 ^ 31 := by rw [hip0, Nat.pow_add]
        rw [hp]
        constructor
        · nlinarith [htop.1]
        · nlinarith [htop.2]
      · have hm_pos : m = hi * 2 ^ sh + lo / 2 ^ (32 - sh) := by simp [hm_eq, hsh0]
        set q := lo / 2 ^ (32 - sh)
        have hq_lo : q * 2 ^ (32 - sh) ≤ lo := Nat.div_mul_le_self lo _
        have hq_hi : lo + 1 ≤ (q + 1) * 2 ^ (32 - sh) := by
          have hdm : 2 ^ (32 - sh) * q + lo % 2 ^ (32 - sh) = lo := Nat.div_add_mod lo (2 ^ (32 - sh))
          have hml := Nat.mod_lt lo (by positivity : 0 < 2 ^ (32 - sh))
          have hring : (q + 1) * 2 ^ (32 - sh) = 2 ^ (32 - sh) * q + 2 ^ (32 - sh) := by ring
          omega
        rw [hm_pos]
        constructor
        · calc (hi * 2 ^ sh + q) * 2 ^ intPart
              = hi * (2 ^ sh * 2 ^ intPart) + q * 2 ^ intPart := by ring
            _ = hi * (2 ^ (32 * (len - 1)) * 2 ^ 31) + q * (2 ^ (32 * (len - 2)) * 2 ^ 31 * 2 ^ (32 - sh)) := by
                rw [hhi_pow, hlo_pow]
            _ = (hi * 2 ^ (32 * (len - 1)) + (q * 2 ^ (32 - sh)) * 2 ^ (32 * (len - 2))) * 2 ^ 31 := by ring
            _ ≤ (hi * 2 ^ (32 * (len - 1)) + lo * 2 ^ (32 * (len - 2))) * 2 ^ 31 := by
                gcongr
            _ ≤ val * 2 ^ 31 := Nat.mul_le_mul_right _ htop.1
        · calc val * 2 ^ 31
              < (hi * 2 ^ (32 * (len - 1)) + (lo + 1) * 2 ^ (32 * (len - 2))) * 2 ^ 31 :=
                Nat.mul_lt_mul_of_pos_right htop.2 (by positivity)
            _ ≤ (hi * 2 ^ (32 * (len - 1)) + ((q + 1) * 2 ^ (32 - sh)) * 2 ^ (32 * (len - 2))) * 2 ^ 31 := by
                gcongr
            _ = hi * (2 ^ (32 * (len - 1)) * 2 ^ 31) + (q + 1) * (2 ^ (32 * (len - 2)) * 2 ^ 31 * 2 ^ (32 - sh)) := by ring
            _ = (hi * 2 ^ sh + q + 1) * 2 ^ intPart := by rw [hhi_pow, hlo_pow]; ring
  -- Now take logs of `hsand` and plug in `log2SqStep_bounds 16 m 0`!
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsq := log2SqStep_bounds 16 m 0 hm_ge hm_lt
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_add, one_mul] at hsq
  have hval_posR : (0 : ℝ) < (val : ℝ) := by exact_mod_cast hpos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_val_ge : (intPart : ℝ) + Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2 ≤
      Real.log (val : ℝ) / Real.log 2 := by
    have h1 : (m : ℝ) / (2 ^ 31 : ℝ) * (2 : ℝ) ^ intPart ≤ (val : ℝ) := by
      have hR : (m : ℝ) * (2 ^ intPart : ℝ) ≤ (val : ℝ) * (2 ^ 31 : ℝ) := by exact_mod_cast hsand.1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact hR
    have hl := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    have hd := div_le_div_of_nonneg_right hl hln2.le
    rw [add_div, mul_div_cancel_right₀ _ hln2.ne'] at hd
    linarith
  have hlog_val_lt : Real.log (val : ℝ) / Real.log 2 <
      (intPart : ℝ) + Real.log ((m : ℝ) / (2 ^ 31 : ℝ)) / Real.log 2 + 1 / (2 ^ 30 : ℝ) := by
    have h1 : (val : ℝ) < ((m : ℝ) / (2 ^ 31 : ℝ)) * (1 + 1 / (2 ^ 31 : ℝ)) * (2 : ℝ) ^ intPart := by
      have hR : (val : ℝ) * (2 ^ 31 : ℝ) < ((m + 1 : Nat) : ℝ) * (2 ^ intPart : ℝ) := by exact_mod_cast hsand.2
      have hm1R : ((m + 1 : Nat) : ℝ) ≤ (m : ℝ) * (1 + 1 / (2 ^ 31 : ℝ)) := by
        have : (2 ^ 31 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        push_cast; nlinarith
      have hR' : (val : ℝ) * (2 ^ 31 : ℝ) < (m : ℝ) * (1 + 1 / (2 ^ 31 : ℝ)) * (2 ^ intPart : ℝ) :=
        lt_of_lt_of_le hR (mul_le_mul_of_nonneg_right hm1R (by positivity))
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; exact hR'
    have hl := Real.log_lt_log hval_posR h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow] at hl
    have hlog_1p : Real.log (1 + 1 / (2 ^ 31 : ℝ)) ≤ 1 / (2 ^ 31 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / (2 ^ 31 : ℝ))
      linarith
    have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by
      have := two_log_two_bounds.1
      norm_num at this ⊢; linarith
    have hratio : (1 / (2 ^ 31 : ℝ)) / Real.log 2 < 1 / (2 ^ 30 : ℝ) := by
      rw [div_lt_iff₀ hln2]; nlinarith
    have hd := div_lt_div_of_pos_right hl hln2
    rw [add_div, add_div, mul_div_cancel_right₀ _ hln2.ne'] at hd
    have hdiv_1p : Real.log (1 + 1 / (2 ^ 31 : ℝ)) / Real.log 2 ≤ (1 / (2 ^ 31 : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_1p hln2.le
    linarith
  have hdef : (log2_16_words ws : ℝ) = (intPart : ℝ) * 65536 + (log2SqStep 16 m 0 : ℝ) := by
    unfold log2_16_words
    simp only [len, hi, lo, r, m0, sh, m, intPart]
    push_cast; rfl
  rw [hdef]
  constructor
  · have hlo := hsq.2.2
    norm_num at hlo
    nlinarith
  · have hhi := hsq.2.1
    norm_num at hhi
    nlinarith

/-! ## Section 3: 6-Word Masked `RAND64` Distribution (`DRAW_SEED_SUB`) -/

/-- Exact distribution sampled by `DRAW_SEED_SUB`: 6 independent `RAND64` words masked to `eBits`. -/
def drawSeed6 (eBits : Nat) : ProbComp (Fin 6 → BitVec 64) := do
  let w0 ← ($ᵗ BitVec 64)
  let w1 ← ($ᵗ BitVec 64)
  let w2 ← ($ᵗ BitVec 64)
  let w3 ← ($ᵗ BitVec 64)
  let w4 ← ($ᵗ BitVec 64)
  let w5 ← ($ᵗ BitVec 64)
  pure (fun i =>
    match i with
    | ⟨0, _⟩ => w0 &&& BitVec.ofNat 64 (seedWordMask eBits 0)
    | ⟨1, _⟩ => w1 &&& BitVec.ofNat 64 (seedWordMask eBits 1)
    | ⟨2, _⟩ => w2 &&& BitVec.ofNat 64 (seedWordMask eBits 2)
    | ⟨3, _⟩ => w3 &&& BitVec.ofNat 64 (seedWordMask eBits 3)
    | ⟨4, _⟩ => w4 &&& BitVec.ofNat 64 (seedWordMask eBits 4)
    | ⟨5, _⟩ => w5 &&& BitVec.ofNat 64 (seedWordMask eBits 5))

private def wordBits (eBits w : Nat) : Nat := min 64 (eBits - 64 * w)

private theorem sum_wordBits (eBits : Nat) (he : eBits ≤ 384) :
    wordBits eBits 0 + wordBits eBits 1 + wordBits eBits 2 +
    wordBits eBits 3 + wordBits eBits 4 + wordBits eBits 5 = eBits := by
  unfold wordBits; omega

private theorem prEvent_mask_eq_le (eBits w : Nat) (target : BitVec 64) :
    Pr{let x ← ($ᵗ BitVec 64)}[x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target] ≤
      (1 : ℝ≥0∞) / (2 ^ (wordBits eBits w) : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : Fintype.card (BitVec 64) = 2 ^ 64 := by simp
  rw [hcard]
  set r := wordBits eBits w
  have hr64 : r ≤ 64 := Nat.min_le_left _ _
  -- Show `(univ.filter (fun x => x &&& mask = target)).card ≤ 2 ^ (64 - r)`!
  -- Every such `x` has `x.toNat % 2^r = target.toNat % 2^r`, and `x.toNat / 2^r < 2^(64 - r)`!
  have hmask_toNat : ∀ x : BitVec 64,
      (x &&& BitVec.ofNat 64 (seedWordMask eBits w)).toNat = x.toNat % 2 ^ r := by
    intro x
    have hsm : seedWordMask eBits w = 2 ^ r - 1 := by
      unfold seedWordMask
      dsimp only [r, wordBits]
      by_cases h0 : eBits - 64 * w = 0
      · simp [h0]
      · by_cases h64 : 64 ≤ eBits - 64 * w
        · simp [h0, h64, Nat.min_eq_left h64]
        · simp [h0, h64, Nat.min_eq_right (show eBits - 64 * w ≤ 64 by omega)]
    rw [hsm, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hlt : 2 ^ r - 1 < 2 ^ 64 := by
      have : 2 ^ r ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hr64
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      omega
    rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]
  have hfilt_le : (Finset.univ.filter fun x : BitVec 64 =>
      x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target).card ≤ 2 ^ (64 - r) := by
    have hinj : Set.InjOn (fun x : BitVec 64 => x.toNat / 2 ^ r)
        (Finset.univ.filter fun x : BitVec 64 => x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      apply BitVec.eq_of_toNat_eq
      have hmx : x.toNat % 2 ^ r = target.toNat := by rw [← hmask_toNat x, hx]
      have hmy : y.toNat % 2 ^ r = target.toNat := by rw [← hmask_toNat y, hy]
      have hdx := Nat.div_add_mod x.toNat (2 ^ r)
      have hdy := Nat.div_add_mod y.toNat (2 ^ r)
      rw [hdiv] at hdx
      omega
    have hmaps : Finset.image (fun x : BitVec 64 => x.toNat / 2 ^ r)
        (Finset.univ.filter fun x : BitVec 64 => x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target) ⊆
        Finset.range (2 ^ (64 - r)) := by
      intro q hq
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨x, _, rfl⟩
      simp only [Finset.mem_range]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 64 - r + r = 64 by omega]
      exact x.isLt
    calc (Finset.univ.filter fun x : BitVec 64 => x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target).card
        = (Finset.image (fun x : BitVec 64 => x.toNat / 2 ^ r)
            (Finset.univ.filter fun x : BitVec 64 => x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ (64 - r))).card := Finset.card_le_card hmaps
      _ = 2 ^ (64 - r) := Finset.card_range _
  have hsplit : ((2 ^ 64 : Nat) : ℝ≥0∞) = ((2 ^ (64 - r) : Nat) : ℝ≥0∞) * ((2 ^ r : Nat) : ℝ≥0∞) := by
    have : (2 ^ 64 : Nat) = 2 ^ (64 - r) * 2 ^ r := by rw [← Nat.pow_add, show 64 - r + r = 64 by omega]
    exact_mod_cast this
  calc ((Finset.univ.filter fun x : BitVec 64 =>
          x &&& BitVec.ofNat 64 (seedWordMask eBits w) = target).card : ℝ≥0∞) / ((2 ^ 64 : Nat) : ℝ≥0∞)
      ≤ ((2 ^ (64 - r) : Nat) : ℝ≥0∞) / ((2 ^ 64 : Nat) : ℝ≥0∞) := by
        gcongr
    _ = (1 : ℝ≥0∞) / (2 ^ r : ℝ≥0∞) := by
        have hpos1 : ((2 ^ (64 - r) : Nat) : ℝ≥0∞) ≠ 0 := by positivity
        have hne1 : ((2 ^ (64 - r) : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hpos2 : ((2 ^ r : Nat) : ℝ≥0∞) ≠ 0 := by positivity
        have hne2 : ((2 ^ r : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [hsplit, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hpos1) (Or.inl hne1),
          mul_comm ((2 ^ (64 - r) : Nat) : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hpos1 hne1,
          mul_one, ENNReal.div_eq_inv_mul, mul_one]
        push_cast; rfl

/-- Master point-mass bound for `drawSeed6`: `evalDist (drawSeed6 eBits) {z} ≤ 1 / 2^eBits`! -/
theorem evalDist_drawSeed6_le (eBits : Nat) (he : eBits ≤ 384) (z : Fin 6 → BitVec 64) :
    Pr{let s ← drawSeed6 eBits}[s = z] ≤ (1 : ℝ≥0∞) / (2 ^ eBits : ℝ≥0∞) := by
  let _ : MeasurableSpace (BitVec 64) := ⊤
  let _ : MeasurableSpace (Fin 6 → BitVec 64) := ⊤
  have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace (Fin 6 → BitVec 64) := ⟨fun _ => trivial⟩
  -- Peel one independent masked word at a time using `prEvent_bind_eq_lintegral_of_discrete`!
  have hstep : ∀ (w : Nat) (hw : w < 6) (K : BitVec 64 → ProbComp (Fin 6 → BitVec 64)) (B : ℝ≥0∞),
      (∀ x, (x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩ → Pr{let s ← K x}[s = z] ≤ B) ∧
            (x &&& BitVec.ofNat 64 (seedWordMask eBits w) ≠ z ⟨w, hw⟩ → Pr{let s ← K x}[s = z] = 0)) →
      Pr{let s ← (($ᵗ BitVec 64) >>= K)}[s = z] ≤ ((1 : ℝ≥0∞) / (2 ^ wordBits eBits w : ℝ≥0∞)) * B := by
    intro w hw K B hK
    rw [prEvent_bind_eq_lintegral_of_discrete]
    calc ∫⁻ x, Pr{let s ← K x}[s = z] ∂(evalDist ($ᵗ BitVec 64))
        ≤ ∫⁻ x, Set.indicator {x | x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩} (fun _ => B) x
            ∂(evalDist ($ᵗ BitVec 64)) := by
          refine MeasureTheory.lintegral_mono fun x => ?_
          by_cases hm : x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩
          · rw [Set.indicator_of_mem (show x ∈ {x | x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩} from hm)]
            exact (hK x).1 hm
          · rw [Set.indicator_of_notMem (show x ∉ {x | x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩} from hm)]
            exact le_of_eq ((hK x).2 hm)
      _ = B * evalDist ($ᵗ BitVec 64) {x | x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩} := by
          rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete]
      _ = Pr{let x ← ($ᵗ BitVec 64)}[x &&& BitVec.ofNat 64 (seedWordMask eBits w) = z ⟨w, hw⟩] * B := by
          rw [mul_comm, ← prEvent_eq_evalDist_of_discrete]
      _ ≤ ((1 : ℝ≥0∞) / (2 ^ wordBits eBits w : ℝ≥0∞)) * B := by
          gcongr; exact prEvent_mask_eq_le eBits w (z ⟨w, hw⟩)
  -- Helper: if `f w ≠ z w` then `Pr{let s ← ...}[s = z] = 0`!
  have hzero_ne : ∀ (a b : Fin 6 → BitVec 64), (∃ i, a i ≠ b i) → Pr{let s ← (pure a : ProbComp _)}[s = b] = 0 := by
    intro a b ⟨i, hi⟩
    have hne : a ≠ b := fun h => hi (congrFun h i)
    simp [hne]
  have hzero_bind : ∀ (mx : ProbComp (BitVec 64)) (f : BitVec 64 → ProbComp (Fin 6 → BitVec 64)),
      (∀ x, Pr{let s ← f x}[s = z] = 0) → Pr{let s ← (mx >>= f)}[s = z] = 0 := by
    intro mx f hf
    rw [prEvent_bind_eq_lintegral_of_discrete]
    simp [hf]
  unfold drawSeed6
  have h0 : Pr{let s ← ($ᵗ BitVec 64 >>= fun w0 => $ᵗ BitVec 64 >>= fun w1 => $ᵗ BitVec 64 >>= fun w2 =>
      $ᵗ BitVec 64 >>= fun w3 => $ᵗ BitVec 64 >>= fun w4 => $ᵗ BitVec 64 >>= fun w5 =>
      pure (fun i : Fin 6 => match i with
        | ⟨0, _⟩ => w0 &&& BitVec.ofNat 64 (seedWordMask eBits 0)
        | ⟨1, _⟩ => w1 &&& BitVec.ofNat 64 (seedWordMask eBits 1)
        | ⟨2, _⟩ => w2 &&& BitVec.ofNat 64 (seedWordMask eBits 2)
        | ⟨3, _⟩ => w3 &&& BitVec.ofNat 64 (seedWordMask eBits 3)
        | ⟨4, _⟩ => w4 &&& BitVec.ofNat 64 (seedWordMask eBits 4)
        | ⟨5, _⟩ => w5 &&& BitVec.ofNat 64 (seedWordMask eBits 5)))}[s = z] ≤
      ((1 : ℝ≥0∞) / (2 ^ wordBits eBits 0 : ℝ≥0∞)) *
      (((1 : ℝ≥0∞) / (2 ^ wordBits eBits 1 : ℝ≥0∞)) *
      (((1 : ℝ≥0∞) / (2 ^ wordBits eBits 2 : ℝ≥0∞)) *
      (((1 : ℝ≥0∞) / (2 ^ wordBits eBits 3 : ℝ≥0∞)) *
      (((1 : ℝ≥0∞) / (2 ^ wordBits eBits 4 : ℝ≥0∞)) *
      (((1 : ℝ≥0∞) / (2 ^ wordBits eBits 5 : ℝ≥0∞)) * 1))))) := by
    refine hstep 0 (by decide) _ _ (fun w0 => ⟨fun _ => ?_, fun hne0 => ?_⟩)
    · refine hstep 1 (by decide) _ _ (fun w1 => ⟨fun _ => ?_, fun hne1 => ?_⟩)
      · refine hstep 2 (by decide) _ _ (fun w2 => ⟨fun _ => ?_, fun hne2 => ?_⟩)
        · refine hstep 3 (by decide) _ _ (fun w3 => ⟨fun _ => ?_, fun hne3 => ?_⟩)
          · refine hstep 4 (by decide) _ _ (fun w4 => ⟨fun _ => ?_, fun hne4 => ?_⟩)
            · refine hstep 5 (by decide) _ 1 (fun w5 => ⟨fun _ => ?_, fun hne5 => ?_⟩)
              · rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
              · exact hzero_ne _ _ ⟨⟨5, by decide⟩, hne5⟩
            · exact hzero_bind _ _ fun w5 => hzero_ne _ _ ⟨⟨4, by decide⟩, hne4⟩
          · exact hzero_bind _ _ fun w4 => hzero_bind _ _ fun w5 => hzero_ne _ _ ⟨⟨3, by decide⟩, hne3⟩
        · exact hzero_bind _ _ fun w3 => hzero_bind _ _ fun w4 => hzero_bind _ _ fun w5 => hzero_ne _ _ ⟨⟨2, by decide⟩, hne2⟩
      · exact hzero_bind _ _ fun w2 => hzero_bind _ _ fun w3 => hzero_bind _ _ fun w4 => hzero_bind _ _ fun w5 => hzero_ne _ _ ⟨⟨1, by decide⟩, hne1⟩
    · exact hzero_bind _ _ fun w1 => hzero_bind _ _ fun w2 => hzero_bind _ _ fun w3 => hzero_bind _ _ fun w4 => hzero_bind _ _ fun w5 => hzero_ne _ _ ⟨⟨0, by decide⟩, hne0⟩
  refine h0.trans (le_of_eq ?_)
  have hsum := sum_wordBits eBits he
  simp only [ENNReal.div_eq_inv_mul, mul_one]
  have hpne0 : ∀ n : Nat, (2 : ℝ≥0∞) ^ n ≠ 0 := fun _ => by positivity
  have hpnet : ∀ n : Nat, (2 : ℝ≥0∞) ^ n ≠ ⊤ := fun n => ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.mul_inv (Or.inl (hpne0 _)) (Or.inl (hpnet _)),
      ← ENNReal.mul_inv (Or.inl (hpne0 _)) (Or.inl (hpnet _)),
      ← ENNReal.mul_inv (Or.inl (hpne0 _)) (Or.inl (hpnet _)),
      ← ENNReal.mul_inv (Or.inl (hpne0 _)) (Or.inl (hpnet _)),
      ← ENNReal.mul_inv (Or.inl (hpne0 _)) (Or.inl (hpnet _))]
  have hprod : (2 : ℝ≥0∞) ^ wordBits eBits 0 * ((2 : ℝ≥0∞) ^ wordBits eBits 1 *
      ((2 : ℝ≥0∞) ^ wordBits eBits 2 * ((2 : ℝ≥0∞) ^ wordBits eBits 3 *
      ((2 : ℝ≥0∞) ^ wordBits eBits 4 * (2 : ℝ≥0∞) ^ wordBits eBits 5)))) = (2 : ℝ≥0∞) ^ eBits := by
    simp only [← pow_add]
    exact congrArg ((2 : ℝ≥0∞) ^ ·) (by omega)
  rw [hprod]

end HermiteSVP.W4.Log2DrawMath

#print axioms HermiteSVP.W4.Log2DrawMath.digit32Cell_pos_eq_iff
#print axioms HermiteSVP.W4.Log2DrawMath.log2_16_words_bounds
#print axioms HermiteSVP.W4.Log2DrawMath.evalDist_drawSeed6_le
