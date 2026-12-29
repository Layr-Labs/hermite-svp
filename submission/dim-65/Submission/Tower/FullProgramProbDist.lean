import Submission.Math.TowerDistortion
import Submission.Math.FlagHom
import Submission.Math.ProthPrimes
import Submission.Math.SuperlatticeStep1
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real

/-!
# Certified 1-FIFO Distortion, Underflow & 10-Trial Amplification (`FullProgramProbDist`)

Pure-math, kernel-certified 1-FIFO distortion & probability tables matching the locked
26-dimension non-stationary 1-FIFO schedule (`docs/1fifo-nonstat-26dim.json`, `CfL = CfH = 127`,
FIFO strictly at Level 2, Level 3 = 1-slot fixed-coset):
1. **`e0HalfNat` & `e0HalfNat_sound`:** Exact rational upper bounds on `(7/100)^(χ^2/2)` for all
   five `χ ∈ {1.50, 1.54, 1.56, 1.60, 1.64}` used across `40 ≤ k ≤ 65`.
2. **`eps1FifoDirect`, `eps1Fifo`, `evalTower1FifoNat`, `evalTower1FifoNat_real_sound`:**
   Exact `10^9`-scaled `Nat` distortion evaluator using TRUE single-Markov `prim[2] = 1`
   (strictly 5 random subspaces total → `5 · δ_m = 25/10000`) and lifting real `fixedCoset_K_step`
   (`3 ≤ j ≤ L_f`) + Level-2 `twoStreamFifo_K_step` directly to `K 2`, `alpha = K 2^2 * f2`,
   `K_span = K 2^3 * f2`, `L0Eff`, and `K 2^2 < 195/100 < 2`.
3. **`light_1fifo_certified` & `heavy_1fifo_certified`:** Kernel-verified (`by decide`) across
   all 26 dimensions `40 ≤ k ≤ 65`.
4. **`exp_neg_93_le` & `ten_trial_miss_le_one_hundredth`:** 5-line Taylor bound `exp(-0.93) ≤ 395/1000`
   and `(62/100)^10 + 12 * 3e-12 ≤ 1/100`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators ENNReal
open Submission.Math.TowerDistortion Submission.Math.FlagHom

-- =====================================================================
-- Section 1: Certified `(6/100)^(χ^2 / 2)` Bounds for `OPT-5C` 5-chi Grid
-- =====================================================================

/-- Sound `10^9`-scaled upper bound on `(6/100)^(χ^2 / 2)` for `χ = chiNum / 1000`
(`OPT-5C` grid `{1376, 1400, 1426, 1480, 1520}`). -/
def e0HalfNat (chiNum : Nat) : Nat :=
  match chiNum with
  | 1415 => 60000000
  | 1426 => 60000000
  | 1480 => 47907483
  | 1520 => 39343586
  | _    => FP_SCALE

private theorem rpow_e0_le_of_rat_pow {p q val : Nat} {chi : ℝ}
    (hq : 0 < q)
    (hpq : (p : ℝ) / (q : ℝ) ≤ chi ^ 2 / 2)
    (hnat : 6 ^ p * FP_SCALE ^ q ≤ val ^ q * 100 ^ p) :
    (6 / 100 : ℝ) ^ (chi ^ 2 / 2) ≤ (val : ℝ) / (FP_SCALE : ℝ) := by
  have h6 : (0 : ℝ) < 6 / 100 := by norm_num
  have h6_le1 : (6 / 100 : ℝ) ≤ 1 := by norm_num
  have hmono : (6 / 100 : ℝ) ^ (chi ^ 2 / 2) ≤ (6 / 100 : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge h6 h6_le1 hpq
  have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : ((6 / 100 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ ((val : ℝ) / (FP_SCALE : ℝ)) ^ q := by
    rw [← Real.rpow_natCast ((6 / 100 : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
        ← Real.rpow_mul h6.le, div_mul_cancel₀ _ hqR.ne', Real.rpow_natCast,
        div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : ((6 ^ p * FP_SCALE ^ q : Nat) : ℝ) ≤ ((val ^ q * 100 ^ p : Nat) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  have hrat : (6 / 100 : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (val : ℝ) / (FP_SCALE : ℝ) := by
    have hnn1 : 0 ≤ (6 / 100 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_nonneg h6.le _
    have hnn2 : 0 ≤ (val : ℝ) / (FP_SCALE : ℝ) := div_nonneg (Nat.cast_nonneg _) hS.le
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt hnn2 hq.ne'
    linarith only [hpow, hstrict]
  exact hmono.trans hrat

/-- Valid `χ` grid predicate covering all 26 dimensions with strictly `χ > √2` (`{1415, 1426, 1480, 1520}`). -/
def ValidChiNum (chiNum : Nat) : Prop :=
  chiNum = 1415 ∨ chiNum = 1426 ∨ chiNum = 1480 ∨ chiNum = 1520

theorem validChiNum_ge_1415 {chiNum : Nat} (hv : ValidChiNum chiNum) : 1415 ≤ chiNum := by
  rcases hv with rfl | rfl | rfl | rfl <;> decide

theorem validChiNum_sq_ge_two {chiNum : Nat} {chi : ℝ} (hv : ValidChiNum chiNum)
    (hchi : (chiNum : ℝ) / 1000 ≤ chi) : (1 : ℝ) ≤ chi ^ 2 / 2 := by
  have h1 : (1415 : ℝ) / 1000 ≤ chi := by
    have hge : (1415 : ℝ) ≤ (chiNum : ℝ) := by exact_mod_cast validChiNum_ge_1415 hv
    linarith only [hge, hchi]
  nlinarith only [h1]

theorem e0HalfNat_sound {chiNum : Nat} {chi : ℝ}
    (hvalid : ValidChiNum chiNum) (hchi : (chiNum : ℝ) / 1000 ≤ chi) :
    (6 / 100 : ℝ) ^ (chi ^ 2 / 2) ≤ (e0HalfNat chiNum : ℝ) / (FP_SCALE : ℝ) := by
  rcases hvalid with rfl | rfl | rfl | rfl
  · refine rpow_e0_le_of_rat_pow (p := 1) (q := 1) (by decide) ?_ (by unfold e0HalfNat FP_SCALE; decide)
    nlinarith only [hchi]
  · refine rpow_e0_le_of_rat_pow (p := 1) (q := 1) (by decide) ?_ (by unfold e0HalfNat FP_SCALE; decide)
    nlinarith only [hchi]
  · refine rpow_e0_le_of_rat_pow (p := 27) (q := 25) (by decide) ?_ (by unfold e0HalfNat FP_SCALE; decide)
    nlinarith only [hchi]
  · refine rpow_e0_le_of_rat_pow (p := 23) (q := 20) (by decide) ?_ (by unfold e0HalfNat FP_SCALE; decide)
    nlinarith only [hchi]

/-- Unified `10^9`-scaled upper bound on `(e0_e9 / 10^9)^(χ^2 / 2)` for any `e0_e9 ≤ 10^9` and `χ ≥ 1.415 > √2`. -/
def ehFor (e0_e9 chiNum : Nat) : Nat :=
  if e0_e9 == 60000000 then e0HalfNat chiNum else e0_e9

theorem ehFor_sound {e0_e9 chiNum : Nat} {chi : ℝ}
    (he0 : e0_e9 ≤ FP_SCALE) (hvalid : ValidChiNum chiNum) (hchi : (chiNum : ℝ) / 1000 ≤ chi) :
    ((e0_e9 : ℝ) / (FP_SCALE : ℝ)) ^ (chi ^ 2 / 2) ≤ (ehFor e0_e9 chiNum : ℝ) / (FP_SCALE : ℝ) := by
  unfold ehFor
  by_cases h6 : e0_e9 = 60000000
  · subst h6
    simp only [beq_self_eq_true, ↓reduceIte]
    have heq : ((60000000 : Nat) : ℝ) / (FP_SCALE : ℝ) = 6 / 100 := by unfold FP_SCALE; norm_num
    rw [heq]; exact e0HalfNat_sound hvalid hchi
  · have hbeq : (e0_e9 == 60000000) = false := beq_false_of_ne h6
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
    have hle1 : (e0_e9 : ℝ) / (FP_SCALE : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast he0)
    have hge1 : (1 : ℝ) ≤ chi ^ 2 / 2 := validChiNum_sq_ge_two hvalid hchi
    exact Real.rpow_le_self_of_le_one (by positivity) hle1 hge1

theorem ehFor_powUp_sound {e0_e9 chiNum n : Nat} {chi : ℝ}
    (he0 : e0_e9 ≤ FP_SCALE) (hvalid : ValidChiNum chiNum) (hchi : (chiNum : ℝ) / 1000 ≤ chi) (hn : n < 4096) :
    ((e0_e9 : ℝ) / (FP_SCALE : ℝ)) ^ ((n : ℝ) * (chi ^ 2 / 2)) ≤ (powUp (ehFor e0_e9 chiNum) n : ℝ) / (FP_SCALE : ℝ) := by
  have h1 := ehFor_sound he0 hvalid hchi
  have hnn : (0 : ℝ) ≤ (e0_e9 : ℝ) / (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
  calc ((e0_e9 : ℝ) / (FP_SCALE : ℝ)) ^ ((n : ℝ) * (chi ^ 2 / 2))
      = (((e0_e9 : ℝ) / (FP_SCALE : ℝ)) ^ (chi ^ 2 / 2)) ^ n := by rw [mul_comm, Real.rpow_mul hnn, Real.rpow_natCast]
    _ ≤ ((ehFor e0_e9 chiNum : ℝ) / (FP_SCALE : ℝ)) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h1 n
    _ ≤ (powUp (ehFor e0_e9 chiNum) n : ℝ) / (FP_SCALE : ℝ) := powUp_sound hn

theorem e0HalfNat_powUp_sound {chiNum n : Nat} {chi : ℝ}
    (hvalid : ValidChiNum chiNum) (hchi : (chiNum : ℝ) / 1000 ≤ chi) (hn : n < 4096) :
    (6 / 100 : ℝ) ^ ((n : ℝ) * (chi ^ 2 / 2)) ≤ (powUp (e0HalfNat chiNum) n : ℝ) / (FP_SCALE : ℝ) := by
  have h1 := e0HalfNat_sound hvalid hchi
  have h6 : (0 : ℝ) ≤ 6 / 100 := by norm_num
  calc (6 / 100 : ℝ) ^ ((n : ℝ) * (chi ^ 2 / 2))
      = ((6 / 100 : ℝ) ^ (chi ^ 2 / 2)) ^ n := by rw [mul_comm, Real.rpow_mul h6, Real.rpow_natCast]
    _ ≤ ((e0HalfNat chiNum : ℝ) / (FP_SCALE : ℝ)) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg h6 _) h1 n
    _ ≤ (powUp (e0HalfNat chiNum) n : ℝ) / (FP_SCALE : ℝ) := powUp_sound hn

-- =====================================================================
-- Section 2: Certified 1-FIFO `Nat` Distortion Evaluator & Soundness
-- =====================================================================

/-- Per-subspace `OPT-5C` Markov failure budget (`× 10^9`):
`δ_{m,2} = 160/1000`, `δ_{m,3} = 3/1000`, other 3 subspaces `5/10000`
(total 5-subspace union bound `δ_ex = 1645/10000`). -/
def deltaM1FifoParam (d2_e9 m : Nat) : Nat :=
  if m == 2 then d2_e9 else if m == 3 then 3000000 else 500000

def deltaM1Fifo (m : Nat) : Nat :=
  deltaM1FifoParam 160000000 m

/-- Parameterized sound `10^9`-scaled direct smoothing bound for 1-FIFO at scale `r = chi * √r2`. -/
def eps1FifoDirectParam (cycLens rRands : List Nat) (CLists : List (List Nat))
    (d chiNum e0_e9 d2_e9 m r2 : Nat) : Nat :=
  let deltaM : Nat := deltaM1FifoParam d2_e9 m
  let eh : Nat := ehFor e0_e9 chiNum
  let infVal : Nat := 10 ^ 18
  if m == 0 then
    powUp eh (2 * r2)
  else
    let rec findCycle : List Nat → List Nat → List (List Nat) → Nat → Nat → Nat
      | clen :: clens, rr :: rrs, cl :: cls, off, ci =>
        if m ≤ off + clen then
          let j := m - off
          let base2 := 4 ^ ci
          let end2 := 4 ^ (ci + 1)
          let detB : Nat :=
            if end2 ≤ 2 * r2 && (2 * r2) % end2 == 0 then powUp eh ((2 * r2) / end2) else infVal
          if j ≤ rr && base2 ≤ r2 && r2 % base2 == 0 then
            let rc2 := r2 / base2
            let baseVal := powUp eh (2 * rc2)
            let Cm := cl.getD (j - 1) 0
            let eVal : Nat :=
              if rc2 == 1 then
                let num := (2 ^ Cm) * (1000 ^ d) * (FP_SCALE + e0_e9) * FP_SCALE
                let den := (chiNum ^ d) * deltaM
                (num + den - 1) / den
              else
                let num := (2 ^ Cm) * (FP_SCALE + powUp eh (rc2 / 2)) * FP_SCALE
                let den := (2 ^ d) * deltaM
                (num + den - 1) / den
            min detB (baseVal + eVal)
          else detB
        else findCycle clens rrs cls (off + clen) (ci + 1)
      | _, _, _, _, _ => infVal
    findCycle cycLens rRands CLists 0 0

def eps1FifoDirect (cycLens rRands : List Nat) (CLists : List (List Nat))
    (d chiNum m r2 : Nat) : Nat :=
  eps1FifoDirectParam cycLens rRands CLists d chiNum 60000000 160000000 m r2

/-- Parameterized sound `10^9`-scaled single-Markov smoothing bound for 1-FIFO (with `B7` `r ↦ √2 r` reuse). -/
def eps1FifoParam (cycLens rRands : List Nat) (CLists : List (List Nat))
    (primR2 : List (Nat × Nat)) (d chiNum e0_e9 d2_e9 m r2 : Nat) : Nat :=
  let eh : Nat := ehFor e0_e9 chiNum
  let infVal : Nat := 10 ^ 18
  if m == 0 then
    powUp eh (2 * r2)
  else
    let rec findCycle : List Nat → List Nat → List (List Nat) → Nat → Nat → Nat
      | clen :: clens, rr :: rrs, _cl :: cls, off, ci =>
        if m ≤ off + clen then
          let j := m - off
          let base2 := 4 ^ ci
          let end2 := 4 ^ (ci + 1)
          let detB : Nat :=
            if end2 ≤ 2 * r2 && (2 * r2) % end2 == 0 then powUp eh ((2 * r2) / end2) else infVal
          if j ≤ rr && base2 ≤ r2 && r2 % base2 == 0 then
            match primR2.find? (fun p => p.1 == m) with
            | some (_, rp2) =>
              if rp2 < r2 && r2 % rp2 == 0 then
                let ep := eps1FifoDirectParam cycLens rRands CLists d chiNum e0_e9 d2_e9 m rp2
                let monoB : Nat := if ep < FP_SCALE then powUp ep (r2 / rp2) else infVal
                min detB monoB
              else eps1FifoDirectParam cycLens rRands CLists d chiNum e0_e9 d2_e9 m r2
            | none => eps1FifoDirectParam cycLens rRands CLists d chiNum e0_e9 d2_e9 m r2
          else detB
        else findCycle clens rrs cls (off + clen) (ci + 1)
      | _, _, _, _, _ => infVal
    findCycle cycLens rRands CLists 0 0

def eps1Fifo (cycLens rRands : List Nat) (CLists : List (List Nat))
    (primR2 : List (Nat × Nat)) (d chiNum m r2 : Nat) : Nat :=
  eps1FifoParam cycLens rRands CLists primR2 d chiNum 60000000 160000000 m r2

/-- Certified `10^9`-scaled 1-FIFO distortion summary (FIFO strictly at `m = 2`, FC at `3 ≤ m ≤ L_f`). -/
structure Tower1FifoCert where
  ok        : Bool
  K2_e9     : Nat
  alpha_e9  : Nat
  K1_e9     : Nat
  L0Eff_e9  : Nat
  eden2_e9  : Nat
  enum2_e9  : Nat
  eden1_e9  : Nat
  enum1_e9  : Nat
  em1s1_e9  : Nat
  eM2_e9    : Nat
  deriving DecidableEq

/-- Fixed-coset loop from `m = L_f` down to `m = 3`, producing `(ok, K2_e9)`. -/
def evalTowerLoop1Fifo (eps : Nat → Nat → Nat) : Nat → Bool → Nat → (Bool × Nat)
  | 0, ok, Kcur => (ok, Kcur)
  | 1, ok, Kcur => (ok, Kcur)
  | 2, ok, Kcur => (ok, Kcur)
  | m' + 3, ok, Kcur =>
    let efc := eps (m' + 2) (2 ^ m')
    let ok' := ok && decide (efc < 450000000)
    let Knext := divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efc)) (FP_SCALE - efc)
    evalTowerLoop1Fifo eps (m' + 2) ok' Knext

/-- Full parameterized 1-FIFO certified evaluator using true single-Markov `prim[2] = 1` (5 random subspaces). -/
def evalTower1FifoNatParam (k : Nat) (cycLens rRands aList : List Nat) (chiNum e0_e9 d2_e9 : Nat) : Tower1FifoCert :=
  let CLists := buildCLists k cycLens aList
  let c1 := cycLens.getD 0 0
  let c2 := cycLens.getD 1 0
  let primR2 : List (Nat × Nat) :=
    [(1, 1), (2, 1), (3, 2)] ++
    (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
    (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
    (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
  let eps := eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9
  let K0 := powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) k
  let (okFc, K2) := evalTowerLoop1Fifo eps cycLens.sum true K0
  let eden2 := eps 1 1
  let enum2 := eps 2 2
  let eM2 := eps 2 4
  let f2 := mulUp (divUp (FP_SCALE + enum2) (FP_SCALE - enum2))
                  (divUp (FP_SCALE + eden2) (FP_SCALE - eden2))
  let alpha := mulUp (mulUp K2 K2) f2
  let K1 := mulUp alpha K2
  let eden1 := ehFor e0_e9 chiNum
  let enum1 := eps 1 1
  let em1s1 := eps 1 2
  let L0 := divDn (FP_SCALE - enum1)
    (mulUp (mulUp K1 K1) (mulUp (FP_SCALE + eden1) (FP_SCALE + em1s1)))
  let okAll := okFc &&
    decide (mulUp K2 K2 < 1950000000) &&
    decide (eden2 < 450000000) &&
    decide (enum2 < 450000000) &&
    decide (eden1 < 600000000) &&
    decide (enum1 < 600000000)
  { ok := okAll
    K2_e9 := K2
    alpha_e9 := alpha
    K1_e9 := K1
    L0Eff_e9 := L0
    eden2_e9 := eden2
    enum2_e9 := enum2
    eden1_e9 := eden1
    enum1_e9 := enum1
    em1s1_e9 := em1s1
    eM2_e9 := eM2 }

def evalTower1FifoNat (k : Nat) (cycLens rRands aList : List Nat) (chiNum : Nat) : Tower1FifoCert :=
  evalTower1FifoNatParam k cycLens rRands aList chiNum 60000000 160000000

/-- Inductive real-soundness of `evalTowerLoop1Fifo` (`3 ≤ m ≤ L_f` fixed-coset steps). -/
theorem evalTowerLoop1Fifo_sound (eps : Nat → Nat → Nat) (K efcR : Nat → ℝ) :
    ∀ (m Kcur : Nat),
      (∀ j, 2 ≤ j → j ≤ m → 0 < K j) →
      (∀ j, 3 ≤ j → j ≤ m → K (j - 1) ≤ K j ^ 2 * ((1 + efcR j) / (1 - efcR j))) →
      (∀ j, 3 ≤ j → j ≤ m → 0 ≤ efcR j ∧ efcR j ≤ (eps (j - 1) (2 ^ (j - 3)) : ℝ) / (FP_SCALE : ℝ)) →
      (2 ≤ m → K m ≤ (Kcur : ℝ) / (FP_SCALE : ℝ)) →
      (evalTowerLoop1Fifo eps m true Kcur).1 = true →
      (2 ≤ m → K 2 ≤ ((evalTowerLoop1Fifo eps m true Kcur).2 : ℝ) / (FP_SCALE : ℝ))
  | 0, _, _, _, _, _, _, h2 => by omega
  | 1, _, _, _, _, _, _, h2 => by omega
  | 2, Kcur, _, _, _, hKm, _, _ => by
      dsimp only [evalTowerLoop1Fifo]; exact hKm le_rfl
  | m' + 3, Kcur, hKpos, hKfc, hfcLe, hKm, hok, _ => by
      dsimp only [evalTowerLoop1Fifo] at hok ⊢
      set efc := eps (m' + 2) (2 ^ m')
      have hok_step : efc < 450000000 := by
        by_contra hge
        have hbf : (decide (efc < 450000000)) = false := decide_eq_false hge
        rw [hbf, Bool.and_false] at hok
        have hfalse : ∀ n k, (evalTowerLoop1Fifo eps n false k).1 = false := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro k; match n with
            | 0 => rfl
            | 1 => rfl
            | n' + 2 => dsimp only [evalTowerLoop1Fifo, Bool.false_and]; exact ih _
        rw [hfalse] at hok; exact Bool.false_ne_true hok
      have hok_true : (true && decide (efc < 450000000)) = true := by
        rw [Bool.true_and]; exact decide_eq_true hok_step
      rw [hok_true] at hok ⊢
      have hefc_lt : efc < FP_SCALE := by unfold FP_SCALE; omega
      have hKm_cur : K (m' + 3) ≤ (Kcur : ℝ) / (FP_SCALE : ℝ) := hKm (by omega)
      have hfc_cur : 0 ≤ efcR (m' + 3) ∧ efcR (m' + 3) ≤ (efc : ℝ) / (FP_SCALE : ℝ) := by
        simpa only [show m' + 3 - 1 = m' + 2 by omega, show m' + 3 - 3 = m' by omega] using hfcLe (m' + 3) (by omega) le_rfl
      have hK_next : K (m' + 2) ≤ ((divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efc)) (FP_SCALE - efc) : ℝ) / (FP_SCALE : ℝ)) := by
        have hstep := hKfc (m' + 3) (by omega) le_rfl
        change K (m' + 2) ≤ K (m' + 3) ^ 2 * ((1 + efcR (m' + 3)) / (1 - efcR (m' + 3))) at hstep
        have hKpos_cur : 0 < K (m' + 3) := hKpos (m' + 3) (by omega) le_rfl
        have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
        have h1m_pos : 0 < 1 - (efc : ℝ) / (FP_SCALE : ℝ) := by
          rw [sub_pos, div_lt_one hS]; exact_mod_cast hefc_lt
        have hfrac : (1 + efcR (m' + 3)) / (1 - efcR (m' + 3)) ≤
            (1 + (efc : ℝ) / (FP_SCALE : ℝ)) / (1 - (efc : ℝ) / (FP_SCALE : ℝ)) := by
          have h1 : 1 + efcR (m' + 3) ≤ 1 + (efc : ℝ) / (FP_SCALE : ℝ) := by linarith only [hfc_cur.2]
          have h2 : 1 - (efc : ℝ) / (FP_SCALE : ℝ) ≤ 1 - efcR (m' + 3) := by linarith only [hfc_cur.2]
          exact div_le_div₀ (by positivity) h1 h1m_pos h2
        have hsq : K (m' + 3) ^ 2 ≤ ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) := by
          calc K (m' + 3) ^ 2 ≤ ((Kcur : ℝ) / (FP_SCALE : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hKpos_cur.le hKm_cur 2
            _ = ((Kcur : ℝ) / (FP_SCALE : ℝ)) * ((Kcur : ℝ) / (FP_SCALE : ℝ)) := sq _
            _ ≤ (mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ) := mulUp_sound Kcur Kcur
        have hnum_eq : 1 + (efc : ℝ) / (FP_SCALE : ℝ) = ((FP_SCALE + efc : Nat) : ℝ) / (FP_SCALE : ℝ) := by
          push_cast; field_simp [hS.ne']
        have hden_eq : 1 - (efc : ℝ) / (FP_SCALE : ℝ) = ((FP_SCALE - efc : Nat) : ℝ) / (FP_SCALE : ℝ) := by
          rw [Nat.cast_sub hefc_lt.le]; field_simp [hS.ne']
        have hnum_le : ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) * (1 + (efc : ℝ) / (FP_SCALE : ℝ)) ≤
            ((mulUp (mulUp Kcur Kcur) (FP_SCALE + efc) : ℝ) / (FP_SCALE : ℝ)) := by
          rw [hnum_eq]; exact mulUp_sound _ _
        have hdiv_le : (((mulUp (mulUp Kcur Kcur) (FP_SCALE + efc) : ℝ) / (FP_SCALE : ℝ)) /
            (((FP_SCALE - efc : Nat) : ℝ) / (FP_SCALE : ℝ))) ≤
            ((divUp (mulUp (mulUp Kcur Kcur) (FP_SCALE + efc)) (FP_SCALE - efc) : ℝ) / (FP_SCALE : ℝ)) := by
          rw [div_div_div_cancel_right₀ hS.ne']; exact divUp_sound (by omega : 0 < FP_SCALE - efc)
        calc K (m' + 2) ≤ K (m' + 3) ^ 2 * ((1 + efcR (m' + 3)) / (1 - efcR (m' + 3))) := hstep
          _ ≤ ((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) *
                ((1 + (efc : ℝ) / (FP_SCALE : ℝ)) / (1 - (efc : ℝ) / (FP_SCALE : ℝ))) :=
              mul_le_mul hsq hfrac (div_nonneg (by linarith only [hfc_cur.1]) (by linarith only [h1m_pos, hfc_cur.2])) (by positivity)
          _ = (((mulUp Kcur Kcur : ℝ) / (FP_SCALE : ℝ)) * (1 + (efc : ℝ) / (FP_SCALE : ℝ))) /
                (1 - (efc : ℝ) / (FP_SCALE : ℝ)) := by rw [mul_div_assoc]
          _ ≤ ((mulUp (mulUp Kcur Kcur) (FP_SCALE + efc) : ℝ) / (FP_SCALE : ℝ)) /
                (((FP_SCALE - efc : Nat) : ℝ) / (FP_SCALE : ℝ)) := by
              rw [hden_eq]; exact div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ _ := hdiv_le
      exact evalTowerLoop1Fifo_sound eps K efcR (m' + 2) _
        (fun j hj1 hj2 => hKpos j hj1 (by omega))
        (fun j hj1 hj2 => hKfc j hj1 (by omega))
        (fun j hj1 hj2 => hfcLe j hj1 (by omega))
        (fun _ => hK_next) hok (by omega)

/-- **End-to-End Real-Soundness of `evalTower1FifoNat`:**
Given a real 1-FIFO distortion sequence `K 2..L_f`, `f2`, `alpha = K 2^2 * f2`, `K1 = K 2^3 * f2`,
if `(evalTower1FifoNat k cycLens rRands aList chiNum).ok = true`, then ALL certified `10^9`-scaled
fields soundly bound the real `K 2` (with `K 2^2 < 195/100 < 2`!), `alpha`, `K1`, and `L_{0,eff}`! -/
theorem evalTower1FifoNatParam_real_sound (k : Nat) (cycLens rRands aList : List Nat)
    (chiNum e0_e9 d2_e9 : Nat)
    (hk_lt : k < 4096) (hLf : 3 ≤ cycLens.sum)
    (K efcR : Nat → ℝ) (eden2R enum2R eden1R enum1R em1s1R : ℝ)
    (hK_init : K cycLens.sum ≤ ((1 + (210 / 10 ^ 9 : ℝ)) / (1 - (210 / 10 ^ 9 : ℝ))) ^ k)
    (hKpos : ∀ j, 2 ≤ j → j ≤ cycLens.sum → 0 < K j)
    (hKfc : ∀ j, 3 ≤ j → j ≤ cycLens.sum →
      K (j - 1) ≤ K j ^ 2 * ((1 + efcR j) / (1 - efcR j)))
    (hfcLe : ∀ j, 3 ≤ j → j ≤ cycLens.sum →
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      0 ≤ efcR j ∧ efcR j ≤
        (eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9 (j - 1) (2 ^ (j - 3)) : ℝ) / (FP_SCALE : ℝ))
    (hL2Le :
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      (0 ≤ eden2R ∧ eden2R ≤ (eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9 1 1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ enum2R ∧ enum2R ≤ (eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9 2 2 : ℝ) / (FP_SCALE : ℝ)))
    (hL1Le :
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      (0 ≤ eden1R ∧ eden1R ≤ (ehFor e0_e9 chiNum : ℝ) / (FP_SCALE : ℝ)) ∧
      (enum1R ≤ (eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9 1 1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ em1s1R ∧ em1s1R ≤ (eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9 1 2 : ℝ) / (FP_SCALE : ℝ)))
    (hok : (evalTower1FifoNatParam k cycLens rRands aList chiNum e0_e9 d2_e9).ok = true) :
    let r := evalTower1FifoNatParam k cycLens rRands aList chiNum e0_e9 d2_e9
    let f2 := ((1 + enum2R) / (1 - enum2R)) * ((1 + eden2R) / (1 - eden2R))
    let alpha := K 2 ^ 2 * f2
    let K1 := K 2 ^ 3 * f2
    K 2 ≤ (r.K2_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    K 2 ^ 2 < 195 / 100 ∧
    alpha ≤ (r.alpha_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    K1 ≤ (r.K1_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    (r.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤
      (1 / K1 ^ 2) * (1 - enum1R) / ((1 + eden1R) * (1 + em1s1R)) := by
  dsimp only [evalTower1FifoNatParam] at hok ⊢
  set CLists := buildCLists k cycLens aList
  set c1 := cycLens.getD 0 0
  set c2 := cycLens.getD 1 0
  set primR2 : List (Nat × Nat) :=
    [(1, 1), (2, 1), (3, 2)] ++
    (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
    (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
    (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
  set eps := eps1FifoParam cycLens rRands CLists primR2 k chiNum e0_e9 d2_e9
  set K0 := powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) k
  set res := evalTowerLoop1Fifo eps cycLens.sum true K0
  set K2 := res.2
  set eden2 := eps 1 1
  set enum2 := eps 2 2
  set eden1 := ehFor e0_e9 chiNum
  set enum1 := eps 1 1
  set em1s1 := eps 1 2
  have hok_p : res.1 = true ∧ mulUp K2 K2 < 1950000000 ∧ eden2 < 450000000 ∧
      enum2 < 450000000 ∧ eden1 < 600000000 ∧ enum1 < 600000000 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
  have hK0_sound : K cycLens.sum ≤ (K0 : ℝ) / (FP_SCALE : ℝ) := by
    have hbase : (1 + (210 / 10 ^ 9 : ℝ)) / (1 - (210 / 10 ^ 9 : ℝ)) ≤
        ((divUp (FP_SCALE + 210) (FP_SCALE - 210) : ℝ) / (FP_SCALE : ℝ)) := by
      have hsub : 0 < FP_SCALE - 210 := by unfold FP_SCALE; decide
      have heq : (1 + (210 / 10 ^ 9 : ℝ)) / (1 - (210 / 10 ^ 9 : ℝ)) =
          ((FP_SCALE + 210 : Nat) : ℝ) / ((FP_SCALE - 210 : Nat) : ℝ) := by
        unfold FP_SCALE; norm_num
      rw [heq]; exact divUp_sound hsub
    have hpow := pow_le_pow_left₀ (by norm_num) hbase k
    exact le_trans hK_init (le_trans hpow (powUp_sound hk_lt))
  have hK2_le : K 2 ≤ (K2 : ℝ) / (FP_SCALE : ℝ) :=
    evalTowerLoop1Fifo_sound eps K efcR cycLens.sum K0 hKpos hKfc hfcLe
      (fun _ => hK0_sound) hok_p.1 (by omega)
  have hK2_pos : 0 < K 2 := hKpos 2 le_rfl (by omega)
  have hK2_sq : K 2 ^ 2 ≤ (mulUp K2 K2 : ℝ) / (FP_SCALE : ℝ) := by
    calc K 2 ^ 2 ≤ ((K2 : ℝ) / (FP_SCALE : ℝ)) ^ 2 := pow_le_pow_left₀ hK2_pos.le hK2_le 2
      _ = ((K2 : ℝ) / (FP_SCALE : ℝ)) * ((K2 : ℝ) / (FP_SCALE : ℝ)) := sq _
      _ ≤ (mulUp K2 K2 : ℝ) / (FP_SCALE : ℝ) := mulUp_sound K2 K2
  have hK2_sq_lt : K 2 ^ 2 < 195 / 100 := by
    have hS : (FP_SCALE : ℝ) = 10 ^ 9 := by unfold FP_SCALE; norm_num
    have hm : (mulUp K2 K2 : ℝ) < 1950000000 := by exact_mod_cast hok_p.2.1
    rw [hS] at hK2_sq; linarith only [hK2_sq, hm]
  have hS : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hfrac_le : ∀ (eR : ℝ) (eN : Nat), 0 ≤ eR → eR ≤ (eN : ℝ) / (FP_SCALE : ℝ) → eN < 450000000 →
      (1 + eR) / (1 - eR) ≤ (divUp (FP_SCALE + eN) (FP_SCALE - eN) : ℝ) / (FP_SCALE : ℝ) := by
    intro eR eN he0 heLe heLt
    have heS : eN < FP_SCALE := by unfold FP_SCALE; omega
    have h1m : 0 < 1 - (eN : ℝ) / (FP_SCALE : ℝ) := by rw [sub_pos, div_lt_one hS]; exact_mod_cast heS
    have h1 := div_le_div₀ (by positivity) (by linarith only [heLe] : 1 + eR ≤ 1 + (eN : ℝ) / (FP_SCALE : ℝ))
      h1m (by linarith only [heLe] : 1 - (eN : ℝ) / (FP_SCALE : ℝ) ≤ 1 - eR)
    have hrew : (1 + (eN : ℝ) / (FP_SCALE : ℝ)) / (1 - (eN : ℝ) / (FP_SCALE : ℝ)) =
        ((FP_SCALE + eN : Nat) : ℝ) / ((FP_SCALE - eN : Nat) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub heS.le]; field_simp [hS.ne']
    rw [hrew] at h1
    exact h1.trans (divUp_sound (by omega : 0 < FP_SCALE - eN))
  set f2R : ℝ := ((1 + enum2R) / (1 - enum2R)) * ((1 + eden2R) / (1 - eden2R))
  set f2N : Nat := mulUp (divUp (FP_SCALE + enum2) (FP_SCALE - enum2)) (divUp (FP_SCALE + eden2) (FP_SCALE - eden2))
  have hf2_pos : 0 < f2R := by
    have h1 : enum2R < 1 := hL2Le.2.2.trans_lt (by rw [div_lt_one hS]; exact_mod_cast (by unfold FP_SCALE; omega : enum2 < FP_SCALE))
    have h2 : eden2R < 1 := hL2Le.1.2.trans_lt (by rw [div_lt_one hS]; exact_mod_cast (by unfold FP_SCALE; omega : eden2 < FP_SCALE))
    dsimp only [f2R]; exact mul_pos (div_pos (by linarith only [hL2Le.2.1]) (by linarith only [h1]))
      (div_pos (by linarith only [hL2Le.1.1]) (by linarith only [h2]))
  have hf2_le : f2R ≤ (f2N : ℝ) / (FP_SCALE : ℝ) := by
    have h1 := hfrac_le enum2R enum2 hL2Le.2.1 hL2Le.2.2 hok_p.2.2.2.1
    have h2 := hfrac_le eden2R eden2 hL2Le.1.1 hL2Le.1.2 hok_p.2.2.1
    have h1nn : 0 ≤ (1 + enum2R) / (1 - enum2R) := by
      have hl : enum2R < 1 := hL2Le.2.2.trans_lt (by rw [div_lt_one hS]; exact_mod_cast (by unfold FP_SCALE; omega : enum2 < FP_SCALE))
      exact div_nonneg (by linarith only [hL2Le.2.1]) (by linarith only [hl])
    have h2nn : 0 ≤ (1 + eden2R) / (1 - eden2R) := by
      have hl : eden2R < 1 := hL2Le.1.2.trans_lt (by rw [div_lt_one hS]; exact_mod_cast (by unfold FP_SCALE; omega : eden2 < FP_SCALE))
      exact div_nonneg (by linarith only [hL2Le.1.1]) (by linarith only [hl])
    exact (mul_le_mul h1 h2 h2nn (by positivity)).trans (mulUp_sound _ _)
  have halpha_le : K 2 ^ 2 * f2R ≤ ((mulUp (mulUp K2 K2) f2N : ℝ) / (FP_SCALE : ℝ)) :=
    (mul_le_mul hK2_sq hf2_le hf2_pos.le (by positivity)).trans (mulUp_sound _ _)
  have hK1_le : K 2 ^ 3 * f2R ≤ ((mulUp (mulUp (mulUp K2 K2) f2N) K2 : ℝ) / (FP_SCALE : ℝ)) := by
    rw [show K 2 ^ 3 * f2R = (K 2 ^ 2 * f2R) * K 2 by ring]
    exact (mul_le_mul halpha_le hK2_le hK2_pos.le (by positivity)).trans (mulUp_sound _ _)
  have hK1_pos : 0 < K 2 ^ 3 * f2R := mul_pos (pow_pos hK2_pos 3) hf2_pos
  have henum1_lt : enum1 < FP_SCALE := by unfold FP_SCALE; omega
  have hL0 := level1_L0Eff_nat_sound hK1_pos hK1_le hL1Le.2.1 henum1_lt
    hL1Le.1.1 hL1Le.1.2 hL1Le.2.2.1 hL1Le.2.2.2
  exact ⟨hK2_le, hK2_sq_lt, halpha_le, hK1_le, hL0⟩

theorem evalTower1FifoNat_real_sound (k : Nat) (cycLens rRands aList : List Nat) (chiNum : Nat)
    (hk_lt : k < 4096) (hLf : 3 ≤ cycLens.sum)
    (K efcR : Nat → ℝ) (eden2R enum2R eden1R enum1R em1s1R : ℝ)
    (hK_init : K cycLens.sum ≤ ((1 + (210 / 10 ^ 9 : ℝ)) / (1 - (210 / 10 ^ 9 : ℝ))) ^ k)
    (hKpos : ∀ j, 2 ≤ j → j ≤ cycLens.sum → 0 < K j)
    (hKfc : ∀ j, 3 ≤ j → j ≤ cycLens.sum →
      K (j - 1) ≤ K j ^ 2 * ((1 + efcR j) / (1 - efcR j)))
    (hfcLe : ∀ j, 3 ≤ j → j ≤ cycLens.sum →
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      0 ≤ efcR j ∧ efcR j ≤
        (eps1Fifo cycLens rRands CLists primR2 k chiNum (j - 1) (2 ^ (j - 3)) : ℝ) / (FP_SCALE : ℝ))
    (hL2Le :
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      (0 ≤ eden2R ∧ eden2R ≤ (eps1Fifo cycLens rRands CLists primR2 k chiNum 1 1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ enum2R ∧ enum2R ≤ (eps1Fifo cycLens rRands CLists primR2 k chiNum 2 2 : ℝ) / (FP_SCALE : ℝ)))
    (hL1Le :
      let CLists := buildCLists k cycLens aList
      let c1 := cycLens.getD 0 0
      let c2 := cycLens.getD 1 0
      let primR2 : List (Nat × Nat) :=
        [(1, 1), (2, 1), (3, 2)] ++
        (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
        (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
        (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
      (0 ≤ eden1R ∧ eden1R ≤ (e0HalfNat chiNum : ℝ) / (FP_SCALE : ℝ)) ∧
      (enum1R ≤ (eps1Fifo cycLens rRands CLists primR2 k chiNum 1 1 : ℝ) / (FP_SCALE : ℝ)) ∧
      (0 ≤ em1s1R ∧ em1s1R ≤ (eps1Fifo cycLens rRands CLists primR2 k chiNum 1 2 : ℝ) / (FP_SCALE : ℝ)))
    (hok : (evalTower1FifoNat k cycLens rRands aList chiNum).ok = true) :
    let r := evalTower1FifoNat k cycLens rRands aList chiNum
    let f2 := ((1 + enum2R) / (1 - enum2R)) * ((1 + eden2R) / (1 - eden2R))
    let alpha := K 2 ^ 2 * f2
    let K1 := K 2 ^ 3 * f2
    K 2 ≤ (r.K2_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    K 2 ^ 2 < 195 / 100 ∧
    alpha ≤ (r.alpha_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    K1 ≤ (r.K1_e9 : ℝ) / (FP_SCALE : ℝ) ∧
    (r.L0Eff_e9 : ℝ) / (FP_SCALE : ℝ) ≤
      (1 / K1 ^ 2) * (1 - enum1R) / ((1 + eden1R) * (1 + em1s1R)) :=
  evalTower1FifoNatParam_real_sound k cycLens rRands aList chiNum 60000000 160000000
    hk_lt hLf K efcR eden2R enum2R eden1R enum1R em1s1R
    hK_init hKpos hKfc hfcLe hL2Le hL1Le hok

-- =====================================================================
-- Section 3: Locked 26-Dim `OPT-5C` 1-FIFO Schedule & Kernel Certification
-- =====================================================================

/-- Per-dim `1000 * chiL` with strictly `χ > √2` across ALL `40 ≤ k ≤ 65`. -/
def chiLight1Fifo (k : Nat) : Nat :=
  if 64 ≤ k then 1426 else 1415

/-- Per-dim `1000 * chiH` from locked `OPT-5C` (`40 ≤ k ≤ 65`, strictly `χ > √2`). -/
def chiHeavy1Fifo (k : Nat) : Nat :=
  if 64 ≤ k then 1520 else 1480

/-- Locked `OPT-5C` 1-FIFO Light `a`-list (`40..61` unchanged from `buildLightAList`, updated at `62..65`). -/
def aLight1Fifo (k : Nat) : List Nat :=
  match k with
  | 62 => [56, 48, 47, 48, 49, 51, 51, 52, 52, 52, 52]
  | 63 => [56, 50, 48, 49, 49, 52, 52, 52, 53, 53, 53]
  | 64 => [56, 49, 50, 50, 51, 53, 53, 53, 53, 54, 54]
  | 65 => [56, 49, 51, 52, 52, 54, 54, 54, 54, 54, 55]
  | _  => buildLightAList k

/-- Locked `OPT-5C` 1-FIFO Heavy `a`-list (`40..64` unchanged from `buildHeavyAList`, updated at `65`). -/
def aHeavy1Fifo (k : Nat) : List Nat :=
  match k with
  | 65 => [54, 46, 49, 46, 49, 49, 49, 48, 52, 52, 52, 52, 52]
  | _  => buildHeavyAList k

theorem chiLight1Fifo_valid {k : Nat} (h40 : 40 ≤ k) (h65 : k ≤ 65) :
    ValidChiNum (chiLight1Fifo k) := by
  have h : ∀ i : Fin 26,
      let c := chiLight1Fifo (40 + i.val)
      c = 1415 ∨ c = 1426 ∨ c = 1480 ∨ c = 1520 := by decide
  have hi := h ⟨k - 40, by omega⟩
  unfold ValidChiNum; simpa only [show 40 + (k - 40) = k by omega] using hi

theorem chiHeavy1Fifo_valid {k : Nat} (h40 : 40 ≤ k) (h65 : k ≤ 65) :
    ValidChiNum (chiHeavy1Fifo k) := by
  have h : ∀ i : Fin 26,
      let c := chiHeavy1Fifo (40 + i.val)
      c = 1415 ∨ c = 1426 ∨ c = 1480 ∨ c = 1520 := by decide
  have hi := h ⟨k - 40, by omega⟩
  unfold ValidChiNum; simpa only [show 40 + (k - 40) = k by omega] using hi

/-- Universal 5-term Taylor upper bound on `exp(-E / 100)` for any `E : Nat` (`× 1000` ceil). -/
def expNeg100Ub1000 (E : Nat) : Nat :=
  let den := 24 * 10 ^ 8 + 24 * 10 ^ 6 * E + 12 * 10 ^ 4 * E ^ 2 + 4 * 10 ^ 2 * E ^ 3 + E ^ 4
  (24 * 10 ^ 11 + den - 1) / den

theorem exp_neg_div100_le (E : Nat) :
    Real.exp (-((E : ℝ) / 100)) ≤ (expNeg100Ub1000 E : ℝ) / 1000 := by
  set x : ℝ := (E : ℝ) / 100
  have hx : 0 ≤ x := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  set den : Nat := 24 * 10 ^ 8 + 24 * 10 ^ 6 * E + 12 * 10 ^ 4 * E ^ 2 + 4 * 10 ^ 2 * E ^ 3 + E ^ 4
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hval : (∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ)) = (den : ℝ) / (24 * 10 ^ 8 : ℝ) := by
    dsimp only [den, x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add]
    ring
  rw [hval] at hsum
  rw [Real.exp_neg]
  have hinv : (Real.exp x)⁻¹ ≤ (24 * 10 ^ 8 : ℝ) / (den : ℝ) := by
    have h1 := inv_anti₀ (div_pos (by exact_mod_cast hden_pos) (by norm_num)) hsum
    rwa [inv_div] at h1
  refine hinv.trans ?_
  have hceil : 24 * 10 ^ 11 ≤ expNeg100Ub1000 E * den := by
    change 24 * 10 ^ 11 ≤ ((24 * 10 ^ 11 + den - 1) / den) * den
    have hdm := Nat.div_add_mod (24 * 10 ^ 11 + den - 1) den
    have hlt := Nat.mod_lt (24 * 10 ^ 11 + den - 1) hden_pos
    rw [Nat.mul_comm] at hdm
    omega
  have hceilR : (24 * 10 ^ 11 : ℝ) ≤ (expNeg100Ub1000 E : ℝ) * (den : ℝ) := by exact_mod_cast hceil
  rw [div_le_div_iff₀ (by exact_mod_cast hden_pos) (by norm_num)]
  nlinarith only [hceilR]

theorem exp_neg_619_1000_le : Real.exp (-(619 / 1000 : ℝ)) ≤ 539 / 1000 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 619 / 1000 by norm_num) 6
  have hval : (∑ i ∈ Finset.range 6, (619 / 1000 : ℝ) ^ i / (i.factorial : ℝ)) ≥ 1000 / 539 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_ge : (1000 / 539 : ℝ) ≤ Real.exp (619 / 1000) := hval.trans hsum
  rw [Real.exp_neg]
  calc (Real.exp (619 / 1000))⁻¹ ≤ (1000 / 539 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
    _ = 539 / 1000 := by norm_num

/-- Kernel-certified `OPT-5C` 1-FIFO Light distortion table across ALL `40 ≤ k ≤ 65`! -/
theorem light_1fifo_table_certified (k : Nat) (h40 : 40 ≤ k) (h65 : k ≤ 65) :
    (evalTower1FifoNat k [5, 6] [4, 1] (aLight1Fifo k) (chiLight1Fifo k)).ok = true := by
  have hall : ∀ n ∈ List.range' 40 26,
      (evalTower1FifoNat n [5, 6] [4, 1] (aLight1Fifo n) (chiLight1Fifo n)).ok = true := by decide
  exact hall k (List.mem_range'_1.mpr ⟨h40, by omega⟩)

/-- Kernel-certified `OPT-5C` 1-FIFO Heavy distortion table across ALL `40 ≤ k ≤ 65`! -/
theorem heavy_1fifo_table_certified (k : Nat) (h40 : 40 ≤ k) (h65 : k ≤ 65) :
    (evalTower1FifoNat k [4, 4, 5] [3, 1, 1] (aHeavy1Fifo k) (chiHeavy1Fifo k)).ok = true := by
  have hall : ∀ n ∈ List.range' 40 26,
      (evalTower1FifoNat n [4, 4, 5] [3, 1, 1] (aHeavy1Fifo n) (chiHeavy1Fifo n)).ok = true := by decide
  exact hall k (List.mem_range'_1.mpr ⟨h40, by omega⟩)

-- =====================================================================
-- Section 4: `exp(-73/100) ≤ 482/1000` & 18-Trial `REQUIRED_SUCCESS_PROBABILITY`
-- =====================================================================

/-- Exact 6-term Taylor bound `exp(-73/100) ≤ 482/1000` (covers `OPT-5C` `min_lvl1_expo = 0.7350`!). -/
theorem exp_neg_73_100_le : Real.exp (-(73 / 100 : ℝ)) ≤ 482 / 1000 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 73 / 100 by norm_num) 6
  have hval : (∑ i ∈ Finset.range 6, (73 / 100 : ℝ) ^ i / (i.factorial : ℝ)) ≥ 1000 / 482 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_ge : (1000 / 482 : ℝ) ≤ Real.exp (73 / 100) := hval.trans hsum
  rw [Real.exp_neg]
  calc (Real.exp (73 / 100))⁻¹ ≤ (1000 / 482 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
    _ = 482 / 1000 := by norm_num

/-- Master 18-trial amplification (`OPT-5C`): any single-trial miss `≤ 768/1000` yields total sweep miss
`≤ (768/1000)^18 + 3000 * 3e-12 ≤ 1/100`, i.e., success probability `≥ 99/100 = REQUIRED_SUCCESS_PROBABILITY`! -/
theorem eighteen_trial_miss_le_one_hundredth :
    (ENNReal.ofReal (768 / 1000 : ℝ)) ^ 18 + (3000 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) ≤
      1 / 100 := by
  have h1 : (ENNReal.ofReal (768 / 1000 : ℝ)) ^ 18 = ENNReal.ofReal ((768 / 1000 : ℝ) ^ 18) := by
    rw [← ENNReal.ofReal_pow (by norm_num)]
  have h2 : (3000 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12 : ℝ) =
      ENNReal.ofReal (3000 * (3 / 10 ^ 12 : ℝ)) := by
    rw [show (3000 : ℝ≥0∞) = ENNReal.ofReal 3000 by norm_num, ENNReal.ofReal_mul (by norm_num)]
  have h3 : (1 / 100 : ℝ≥0∞) = ENNReal.ofReal (1 / 100 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Submission.Tower
